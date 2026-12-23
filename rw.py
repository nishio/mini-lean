"""
Rw.lean を Python で書き写したもの（2026-12-24）。節の番号・名前・テストの順を Lean にそろえた。
実行: python3 rw.py
出力は Lean の #eval と同じになるはず。

step6（surface.py）のタクティク intro・exact・apply に、rw を足す。
カーネル・パーサ・穴・単一化・エラボレータは surface.py のものをそのまま使う。
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, auto

from surface import (
    App, BNone, BTactics, BTerm, Const, Decl, EMutant, Id, Intro, Exact, Apply, Lam, Pi, SDecl, Sort,
    St, Sym, Syn, Term, Tok, TypeCheckError, Var, addDecl, ap, applyLoop, arr, assign, correct, elabCheck,
    elabTerm, env_get, fuel, getMVar, hasMVar, implicitPrefix, infer, inst, instM, isMVar, mvTerm, newMVar,
    P0, parseAll, parseDecl as parseDecl6, parseTac as parseTac6, prelude, restore, runProgram, shift, snapshot,
    sortOf, span, spine, splitSemi, inferOnly, tokenize, unify, whnfE,
)

E = EMutant.correct  # step6 の部分は壊さない


# ## 1. 構文: rw [h1, ← h2, …]


@dataclass(frozen=True)
class Rw:
    rules: list[tuple[bool, Syn]]  # (← が付いているか, 等式)


def splitComma(ts: list[Tok]) -> list[list[Tok]]:
    match span(lambda t: t != Sym(","), ts):
        case (a, []):
            return [a]
        case (a, [_, *r]):
            return [a, *splitComma(r)]
    raise AssertionError(ts)


def parseRule(ts: list[Tok]) -> tuple[bool, Syn]:
    match ts:
        case [Sym("←"), *r]:
            return True, parseAll(r)
        case _:
            return False, parseAll(ts)


def parseTac(ts: list[Tok]):
    match ts:
        case [Id("rw"), Sym("["), *r] if r and r[-1] == Sym("]"):
            return Rw([parseRule(x) for x in splitComma(r[:-1])])
        case _:
            return parseTac6(ts)


def parseDecl(s: str) -> SDecl:
    """by の前までは step6 のパーサ。by の後だけ、rw を知っているパーサで読む"""
    match span(lambda t: t != Id("by"), tokenize(list(s))):
        case (_, []):
            return parseDecl6(s)
        case (_, [_, *r]):
            d = parseDecl6(s[:s.index(":= by")])
            return SDecl(d.kind, d.name, d.type, BTactics([parseTac(x) for x in splitSemi(r)]))
    raise AssertionError(s)


# ## 2. わざと壊す場所（変異）


class RwMutant(Enum):
    correct = auto()
    absNoShift = auto()     # 抜き出すとき、外の変数の番号を 1 つずらし忘れる
    ignoreBinder = auto()   # 束縛の中に入ったことを忘れて、番号をそのまま比べる
    headOnly = auto()       # 頭の名前と引数の数だけ見て、引数を比べない
    notFoundOk = auto()     # 書き換える所が無くても成功にする
    flipped = auto()        # 等しさの向きを取り違えて、項を組み立てる
    noMotiveCheck = auto()  # 抜き出した述語に型が付くかを確かめない
    rflNoCheck = auto()     # 書き換えた後、両辺を比べずに反射律で閉じる


R = RwMutant


# ## 3. 抜き出し: t の中の p を、新しい変数に置き換える


def hasLoose(k: int, c: int, t: Term) -> bool:
    """c 重の束縛の中から見て、番号が c 以上 c + k 未満の変数が出るか"""
    match t:
        case Var(i):
            return c <= i < c + k
        case Pi(a, b) | Lam(a, b):
            return hasLoose(k, c, a) or hasLoose(k, c + 1, b)
        case App(f, x):
            return hasLoose(k, c, f) or hasLoose(k, c, x)
        case _:
            return False


def matches(st: St, r: RwMutant, ctx: list[Term], p: Term, t: Term) -> bool:
    """頭の名前と引数の数が合うときだけ、単一化する。外れたら、埋めた穴を戻す"""
    p = instM(st, p)
    (hp, ps), (ht, ts) = spine(p), spine(t)
    if hp != ht or len(ps) != len(ts):
        return False
    if r == R.headOnly:
        return True
    saved = snapshot(st)
    if unify(st, E, ctx, p, t):
        return True
    restore(st, saved)
    return False


def kabs(st: St, r: RwMutant, ctx: list[Term], p: Term, k: int, t: Term) -> tuple[Term, bool]:
    """k は、いま入っている束縛の数。返すのは、抜き出した項と、1 つでも見つかったか"""
    if r == R.ignoreBinder:
        hit = matches(st, r, ctx, p, t)
    else:
        hit = not hasLoose(k, 0, t) and matches(st, r, ctx, p, shift(-k, 0, t))
    if hit:
        return Var(k), True
    match t:
        case Var(i):
            return Var(i if i < k or r == R.absNoShift else i + 1), False
        case Pi(a, b):
            a2, fa = kabs(st, r, ctx, p, k, a)
            b2, fb = kabs(st, r, ctx, p, k + 1, b)
            return Pi(a2, b2), fa or fb
        case Lam(a, b):
            a2, fa = kabs(st, r, ctx, p, k, a)
            b2, fb = kabs(st, r, ctx, p, k + 1, b)
            return Lam(a2, b2), fa or fb
        case App(f, x):
            f2, ff = kabs(st, r, ctx, p, k, f)
            x2, fx = kabs(st, r, ctx, p, k, x)
            return App(f2, x2), ff or fx
        case _:
            return t, False


# ## 4. rw の 1 歩


def openEq(st: St, ctx, e: Term, te: Term) -> tuple[Term, Term, Term, Term, list[int]]:
    """e : ∀ …, LEq A a b の ∀ を穴で開く。返すのは e の適用、A、a、b、作った穴"""
    te = instM(st, te)
    match spine(te):
        case (Const("LEq", _), [A, a, b]):
            return e, A, a, b, []
    match te:
        case Pi(x, b):
            k = newMVar(st, ctx, x)
            e2, A, l, r, ks = openEq(st, ctx, App(e, mvTerm(k)), inst(b, mvTerm(k)))
            return e2, A, l, r, [k, *ks]
        case _:
            raise TypeCheckError("等しさではない")


def rewrite(st: St, r: RwMutant, g: int, rev: bool, s: Syn) -> tuple[int, list[int]]:
    """ゴール g を 1 回書き換える。新しいゴールと、∀ の引数のうち決まらなかった穴を返す"""
    d = getMVar(st, g)
    ctx = [instM(st, ty) for _, ty in d.ctx]
    G = instM(st, d.type)
    if sortOf(st, inferOnly(correct, st.env, fuel, ctx, G)) != 0:
        raise TypeCheckError("ゴールが命題ではない")
    e, te = elabTerm(st, E, d.ctx, s, None)
    e, A, a, b, ks = openEq(st, d.ctx, e, te)
    old, new = (b, a) if rev else (a, b)
    if isMVar(spine(instM(st, old))[0]) is not None:
        raise TypeCheckError("左辺が穴なので、どこにでも合ってしまう")
    Gx, found = kabs(st, r, ctx, old, 0, G)
    if not found and r != R.notFoundOk:
        raise TypeCheckError("書き換える所が無い")
    e, A, new = instM(st, e), instM(st, A), instM(st, new)
    motive = Lam(A, Gx)
    if r != R.noMotiveCheck and not hasMVar(motive):
        try:
            infer(correct, st.env, fuel, ctx, motive)
        except TypeCheckError:
            raise TypeCheckError("抜き出した述語に型が付かない")
    g2 = newMVar(st, d.ctx, inst(Gx, new))
    if rev != (r == R.flipped):
        # e : P a → P b。P := λ x, G[x] で、G[a] から G[b] を作る
        assign(st, g, ap(e, [motive, mvTerm(g2)]))
    else:
        # P := λ x, (G[x] → G) で、G → G から G[b] → G を作る
        assign(st, g, ap(e, [Lam(A, Pi(Gx, shift(2, 0, G))), Lam(G, Var(0)), mvTerm(g2)]))
    return g2, ks


def closeRfl(st: St, r: RwMutant, g: int) -> bool:
    """ゴールが LEq A a a の形（字面が同じ）なら、反射律 λ P h, h で閉じる"""
    match spine(instM(st, getMVar(st, g).type)):
        case (Const("LEq", _), [A, a, b]) if a == b or r == R.rflNoCheck:
            assign(st, g, Lam(arr(A, P0), Lam(App(Var(0), shift(1, 0, a)), Var(0))))
            return True
        case _:
            return False


def runRw(st: St, r: RwMutant, g: int, rules: list[tuple[bool, Syn]]) -> list[int]:
    ks = []
    for rev, s in rules:
        g, k = rewrite(st, r, g, rev, s)
        ks = ks + k
    rest = [k for k in ks if getMVar(st, k).val is None]
    return rest if closeRfl(st, r, g) else [g, *rest]


# ## 5. タクティクと宣言（step6 に rw の場合を足したもの）


def runTacs(st: St, r: RwMutant, goals: list[int], tacs: list) -> None:
    if not tacs:
        if goals:
            raise TypeCheckError("ゴールが残っている")
        return
    if not goals:
        raise TypeCheckError("ゴールが無い")
    tac, rest, g, gs = tacs[0], tacs[1:], goals[0], goals[1:]
    d = getMVar(st, g)
    match tac:
        case Intro(x):
            match whnfE(st, d.type):
                case Pi(a, b):
                    g2 = newMVar(st, [(x, a), *d.ctx], b)
                    assign(st, g, Lam(a, mvTerm(g2)))
                    return runTacs(st, r, [g2, *gs], rest)
                case _:
                    raise TypeCheckError("intro できない")
        case Exact(s):
            assign(st, g, elabCheck(st, E, d.ctx, s, d.type))
            return runTacs(st, r, gs, rest)
        case Apply(s):
            f, tf = elabTerm(st, E, d.ctx, s, None)
            ks = applyLoop(st, E, g, d, f, tf, 10)
            return runTacs(st, r, [k for k in ks if getMVar(st, k).val is None] + gs, rest)
        case Rw(rules):
            return runTacs(st, r, runRw(st, r, g, rules) + gs, rest)
    raise AssertionError(tac)


def elabDecl(st: St, r: RwMutant, kernel: bool, d: SDecl) -> None:
    ty, tty = elabTerm(st, E, [], d.type, None)
    sortOf(st, tty)
    match d.body:
        case BNone():
            v = None
        case BTerm(s):
            v = elabCheck(st, E, [], s, ty)
        case BTactics(ts):
            g = newMVar(st, [], ty)
            runTacs(st, r, [g], ts)
            v = mvTerm(g)
    ty = instM(st, ty)
    v = instM(st, v) if v is not None else None
    if hasMVar(ty) or (v is not None and hasMVar(v)):
        raise TypeCheckError("穴が埋まらない")
    decl = Decl(d.name, d.kind, ty, v)
    st.env = addDecl(correct, st.env, decl) if kernel else [decl, *st.env]
    st.implicits = [(d.name, implicitPrefix(d.type)), *st.implicits]


def runSurface(r: RwMutant, kernel: bool, src: list[str]) -> St:
    st = St(runProgram(correct, prelude), [], [], 0)
    for line in src:
        elabDecl(st, r, kernel, parseDecl(line))
    return st


# ## 6. テスト

addSucc = "theorem add_succ : (m : Nat) → (n : Nat) → LEq Nat (add m (succ n)) (succ (add m n)) := fun (m : Nat) (n : Nat) (P : Nat → Prop) (h : P (add m (succ n))) => h"

positives: list[tuple[str, list[str]]] = [
    ("0 + n = n", [
        addSucc,
        "theorem base : LEq Nat (add zero zero) zero := fun (P : Nat → Prop) (h : P zero) => h",
        "theorem step : (k : Nat) → LEq Nat (add zero k) k → LEq Nat (add zero (succ k)) (succ k) := by intro k; intro ih; rw [add_succ, ih]",
        "theorem zero_add : (n : Nat) → LEq Nat (add zero n) n := by intro n; exact Nat.rec (fun (n : Nat) => LEq Nat (add zero n) n) base step n"]),
    ("推移律", ["theorem trans : (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat a b → LEq Nat b c → LEq Nat a c := by intro a; intro b; intro c; intro h1; intro h2; rw [h1]; exact h2"]),
    ("対称律", ["theorem symm : (a : Nat) → (b : Nat) → LEq Nat a b → LEq Nat b a := by intro a; intro b; intro h; rw [h]"]),
    ("逆向き", ["theorem symm2 : (a : Nat) → (b : Nat) → LEq Nat a b → LEq Nat b a := by intro a; intro b; intro h; rw [← h]"]),
    ("2 か所とも書き換える", ["theorem two : (f : Nat → Nat → Nat) → (a : Nat) → (b : Nat) → LEq Nat a b → LEq Nat (f a a) (f b b) := by intro f; intro a; intro b; intro h; rw [h]"]),
    ("∀ の引数は最初の所で決まる", ["theorem first : (f : Nat → Nat) → (a : Nat) → (b : Nat) → ((x : Nat) → LEq Nat (f x) x) → LEq Nat a b → LEq Nat (f a) (f b) := by intro f; intro a; intro b; intro h; intro h2; rw [h]; rw [h]; exact h2"]),
    ("束縛の中でも、束縛の変数を含まなければ", ["theorem under : (a : Nat) → (b : Nat) → LEq Nat a b → (x : Nat) → LEq Nat (add a x) (add b x) := by intro a; intro b; intro h; rw [h]; intro x; intro P; intro p; exact p"]),
    ("条件付きの等式", ["theorem cond : (Q : Prop) → (a : Nat) → (b : Nat) → (Q → LEq Nat a b) → Q → LEq Nat a b := by intro Q; intro a; intro b; intro h; intro q; rw [h]; exact q"]),
]

# 偽の主張。どれも受け付けてはいけない
negatives: list[tuple[str, list[str]]] = [
    ("a = b から a = c", ["theorem bad1 : (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat a b → LEq Nat a c := by intro a; intro b; intro c; intro h; rw [h]"]),
    ("a = b と b = d から a = c", ["theorem bad2 : (a : Nat) → (b : Nat) → (c : Nat) → (d : Nat) → LEq Nat a b → LEq Nat b d → LEq Nat a c := by intro a; intro b; intro c; intro d; intro h; intro h2; rw [h]; exact h2"]),
    ("e = d から、全ての x が d に等しい", ["theorem bad3 : (d : Nat) → (e : Nat) → LEq Nat e d → (x : Nat) → (y : Nat) → LEq Nat x d := by intro d; intro e; intro h; rw [h]; intro x; intro y; intro P; intro p; exact p"]),
    ("f a = c から f b = c", ["theorem bad4 : (f : Nat → Nat) → (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat (f a) c → LEq Nat (f b) c := by intro f; intro a; intro b; intro c; intro h; rw [h]"]),
]

# 偽ではないが、rw が失敗するはずのもの
fails: list[tuple[str, list[str]]] = [
    ("書き換える所が無い", ["theorem no1 : (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat a b → LEq Nat c c := by intro a; intro b; intro c; intro h; rw [h]"]),
    ("束縛の変数を含む所", ["theorem no2 : (f : Nat → Nat) → ((x : Nat) → LEq Nat (f x) x) → (y : Nat) → LEq Nat (f y) y := by intro f; intro h; rw [h]; intro y; intro P; intro p; exact p"]),
    ("述語に型が付かない", [
        "axiom T : Nat → Type",
        "axiom F : (n : Nat) → T n → Prop",
        "theorem no3 : (a : Nat) → (b : Nat) → (v : T a) → LEq Nat a b → F a v → F a v := by intro a; intro b; intro v; intro h; rw [h]; intro p; exact p"]),
]


wider = ["def two : Nat := succ (succ zero)",
         "theorem wider : (f : Nat → Nat) → (c : Nat) → LEq Nat (f (succ (succ zero))) c → LEq Nat (f two) c := by intro f; intro c; intro h; rw [h]"]


def accepted(r: RwMutant, kernel: bool, src: list[str]) -> bool:
    try:
        runSurface(r, kernel, src)
    except TypeCheckError:
        return False
    return True


def why(r: RwMutant, kernel: bool, src: list[str]) -> str:
    try:
        runSurface(r, kernel, src)
    except TypeCheckError as e:
        return str(e)
    return "通った"


def names(want: bool, r: RwMutant, kernel: bool, ts) -> str:
    l = [n for n, src in ts if accepted(r, kernel, src) == want]
    return "-" if not l else " / ".join(l)


# ## 7. 項を読める形で表示する


def fresh(used: list[str], base: str) -> str:
    n, k = base, 1
    while n in used:
        n, k = f"{base}{k}", k + 1
    return n


def show(ns: list[str], t: Term) -> str:
    match t:
        case Var(i):
            return ns[i] if i < len(ns) else f"#{i}"
        case Sort(u):
            return "Prop" if u == 0 else "Type"
        case Const(n, _):
            return n
        case Pi(a, b):
            if not hasLoose(1, 0, b):
                return f"({show(ns, a)} → {show(['_', *ns], b)})"
            x = fresh(ns, "x")
            return f"(({x} : {show(ns, a)}) → {show([x, *ns], b)})"
        case Lam(a, b):
            x = fresh(ns, "x")
            return f"(fun ({x} : {show(ns, a)}) => {show([x, *ns], b)})"
        case App(_, _):
            f, xs = spine(t)
            return "(" + " ".join(show(ns, y) for y in [f, *xs]) + ")"
    raise AssertionError(t)


def main() -> None:
    for r in RwMutant:
        print(r.name)
        print(f"  カーネルあり: 合格させるテストで落ちた: {names(False, r, True, positives)}")
        print(f"  カーネルなし: 合格させるテストで落ちた: {names(False, r, False, positives)}")
        print(f"  カーネルあり: 偽の主張で通った: {names(True, r, True, negatives)}")
        print(f"  カーネルなし: 偽の主張で通った: {names(True, r, False, negatives)}")
        print(f"  カーネルあり: rw が失敗するはずのもので通った: {names(True, r, True, fails)}")
        print(f"  カーネルなし: rw が失敗するはずのもので通った: {names(True, r, False, fails)}")
    print("拒まれ方（正しい版）")
    for n, src in negatives + fails:
        print(f"  {n}: {why(R.correct, True, src)}")
    # 本物の rw より広く合う所: 引数は、定義 two を開けば同じなら合う
    print("本物との違い: LEq Nat (f 2) c で、f two を書き換える")
    print("  " + why(R.correct, True, wider))
    # 通し例: step の証明の項
    st = runSurface(R.correct, True, positives[0][1])
    print("step の項")
    print("  " + show([], env_get(st.env, "step").value))


if __name__ == "__main__":
    main()
