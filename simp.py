"""
Simp.lean を Python で書き写したもの（2026-12-24）。節の番号・名前・テストの順を Lean にそろえた。
実行: python3 simp.py
出力は Lean の #eval と同じになるはず。

rw（rw.py）の抜き出しを使って、simp [h1, h2, …] を足す。渡した等式だけを使う（本物の simp only に当たる）。
合う所を探すのは、step6 の単一化ではなく、ここに書いた一方向の照合（pmatch）を使う。理由は 3 節。
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, auto

import rw
from rw import R, closeRfl, hasLoose, kabs, openEq, show, splitComma
from surface import (
    App, Apply, BNone, BTactics, BTerm, Const, Decl, Exact, Id, Intro, Lam, Pi, SDecl, Sort, St, Sym, Syn, Term,
    Tok, TypeCheckError, Var, addDecl, ap, applyLoop, assign, correct, elabCheck, elabTerm, env_get, fuel, getMVar,
    hasMVar, implicitPrefix, infer, inferOnly, inst, instM, isMVar, mvTerm, newMVar, parseAll,
    parseDecl as parseDecl6, prelude, restore, runProgram, shift, snapshot, sortOf, span, spine, splitSemi, tokenize,
    unify, whnfE,
)

E = rw.E


# ## 1. 構文: simp [h1, h2, …]


@dataclass(frozen=True)
class Simp:
    rules: list[Syn]


def parseTac(ts: list[Tok]):
    match ts:
        case [Id("simp"), Sym("["), *r] if r and r[-1] == Sym("]"):
            return Simp([parseAll(x) for x in splitComma(r[:-1])])
        case _:
            return rw.parseTac(ts)


def parseDecl(s: str) -> SDecl:
    match span(lambda t: t != Id("by"), tokenize(list(s))):
        case (_, []):
            return parseDecl6(s)
        case (_, [_, *r]):
            d = parseDecl6(s[:s.index(":= by")])
            return SDecl(d.kind, d.name, d.type, BTactics([parseTac(x) for x in splitSemi(r)]))
    raise AssertionError(s)


# ## 2. わざと壊す場所（変異）と設定


class SimpMutant(Enum):
    correct = auto()
    noHoleShift = auto()   # 束縛の中で見つけた項を、番号を直さずに穴に入れる（step6 の単一化と同じ誤り）
    nonLinear = auto()     # 同じ穴が 2 度目に出たとき、1 度目と比べない
    condSkip = auto()      # 条件を示さずに、条件付きの等式を当てる
    noOrder = auto()       # 並べ替えの等式を、小さくなるかを見ずに当てる
    backwards = auto()     # 右から左に当てる
    noProgressOk = auto()  # 何も進まなくても成功にする


@dataclass(frozen=True)
class Cfg:
    m: SimpMutant
    limit: int  # 歩数の上限


S = SimpMutant
CORRECT = Cfg(S.correct, 40)


# ## 3. 一方向の照合: 等式の左辺 p の穴だけを埋めて、t に合わせる


def instS(st: St, m: SimpMutant, k: int, t: Term) -> Term:
    """穴を中身に置き換える。k 重の束縛の中では、中身の番号を k だけずらす（step6 の instM はずらさない）"""
    match t:
        case Const(_, _):
            j = isMVar(t)
            v = getMVar(st, j).val if j is not None else None
            if v is None:
                return t
            v = instS(st, m, 0, v)
            return v if m == S.noHoleShift else shift(k, 0, v)
        case Pi(a, b):
            return Pi(instS(st, m, k, a), instS(st, m, k + 1, b))
        case Lam(a, b):
            return Lam(instS(st, m, k, a), instS(st, m, k + 1, b))
        case App(f, x):
            return App(instS(st, m, k, f), instS(st, m, k, x))
        case _:
            return t


def pmatch(st: St, m: SimpMutant, k: int, p: Term, t: Term) -> bool:
    """k は、左辺の中で入った束縛の数。穴に入れるのは、その束縛の変数を含まない項だけ"""
    j = isMVar(p)
    if j is not None:
        v = getMVar(st, j).val
        if v is not None:
            return m == S.nonLinear or instS(st, m, k, p) == t
        if m == S.noHoleShift:
            assign(st, j, t)
            return True
        if hasLoose(k, 0, t):
            return False
        assign(st, j, shift(-k, 0, t))
        return True
    match p, t:
        case (Pi(a, b), Pi(a2, b2)) | (Lam(a, b), Lam(a2, b2)):
            return pmatch(st, m, k, a, a2) and pmatch(st, m, k + 1, b, b2)
        case App(f, x), App(f2, x2):
            return pmatch(st, m, k, f, f2) and pmatch(st, m, k, x, x2)
        case _:
            return p == t


# ## 4. 並べ替えの等式と、項の順序


def isPerm(a: Term, b: Term) -> bool:
    """両辺が、穴の並びだけ違うか（a + b = b + a の形か）"""
    if isMVar(a) is not None and isMVar(b) is not None:
        return True
    match a, b:
        case (Pi(x, y), Pi(x2, y2)) | (Lam(x, y), Lam(x2, y2)) | (App(x, y), App(x2, y2)):
            return isPerm(x, x2) and isPerm(y, y2)
        case _:
            return a == b


def size(t: Term) -> int:
    match t:
        case Pi(a, b) | Lam(a, b) | App(a, b):
            return size(a) + size(b) + 1
        case _:
            return 1


def rank(t: Term) -> int:
    match t:
        case Var(_):
            return 0
        case Sort(_):
            return 1
        case Const(_, _):
            return 2
        case App(_, _):
            return 3
        case Lam(_, _):
            return 4
        case _:
            return 5


def lt(a: Term, b: Term) -> bool:
    """大きさ、形、中身の順に比べる"""
    if size(a) != size(b):
        return size(a) < size(b)
    if rank(a) != rank(b):
        return rank(a) < rank(b)
    match a, b:
        case Var(i), Var(j):
            return i > j  # 番号の大きい（先に置いた）変数を前にする
        case Sort(u), Sort(v):
            return u < v
        case Const(n, u), Const(n2, v):
            return n < n2 or (n == n2 and u < v)
        case (App(x, y), App(x2, y2)) | (Lam(x, y), Lam(x2, y2)) | (Pi(x, y), Pi(x2, y2)):
            return lt(x, x2) or (x == x2 and lt(y, y2))
    return False


# ## 5. simp の 1 歩と、繰り返し


def ctxOf(st: St, d) -> list[Term]:
    return [instM(st, ty) for _, ty in d.ctx]


def factProof(st: St, d, rules: list[Syn], ty: Term) -> Term | None:
    """渡されたものの中に、ty そのものの証明があるか"""
    for s in rules:
        e, te = elabTerm(st, E, d.ctx, s, None)
        if instM(st, te) == ty:
            return e
    return None


def holesOk(st: St, c: Cfg, depth: int, d, rules: list[Syn], ks: list[int]) -> bool:
    """決まった穴は型を確かめ、残った穴は、命題なら条件として示す"""
    ctx = ctxOf(st, d)
    for k in ks:
        h = getMVar(st, k)
        ty = instS(st, c.m, 0, h.type)
        if h.val is not None:
            if hasMVar(ty):
                return False
            if not unify(st, E, ctx, inferOnly(correct, st.env, fuel, ctx, instS(st, c.m, 0, h.val)), ty):
                return False
        elif hasMVar(ty) or sortOf(st, inferOnly(correct, st.env, fuel, ctx, ty)) != 0:
            return False
        elif c.m == S.condSkip:
            assign(st, k, Const("intro", 0))
        elif not discharge(st, c, depth, d, rules, k, ty):
            return False
    return True


def discharge(st: St, c: Cfg, depth: int, d, rules: list[Syn], k: int, ty: Term) -> bool:
    """条件 ty を simp 自身で示して、穴 k を埋める"""
    if depth == 0:
        return False
    g = newMVar(st, d.ctx, ty)
    try:
        if runSimp(st, c, depth - 1, g, rules):
            return False
    except TypeCheckError:
        return False
    assign(st, k, instM(st, mvTerm(g)))
    return True


def findAt(st: St, c: Cfg, depth: int, d, rules: list[Syn], q, k: int, t: Term) -> bool:
    """外側から順に、左辺に合って、順序と条件も通る所を探す。見つかれば穴が埋まる"""
    _, _, old, new, ks = q
    if not hasLoose(k, 0, t):
        saved = snapshot(st)
        if pmatch(st, c.m, 0, old, shift(-k, 0, t)):
            o, n = instS(st, c.m, 0, old), instS(st, c.m, 0, new)
            if o != n and (c.m == S.noOrder or not isPerm(old, new) or lt(n, o)) \
                    and holesOk(st, c, depth, d, rules, ks):
                return True
        restore(st, saved)
    match t:
        case App(f, x):
            return findAt(st, c, depth, d, rules, q, k, f) or findAt(st, c, depth, d, rules, q, k, x)
        case Pi(a, b) | Lam(a, b):
            return findAt(st, c, depth, d, rules, q, k, a) or findAt(st, c, depth, d, rules, q, k + 1, b)
    return False


def step(st: St, c: Cfg, depth: int, g: int, rules: list[Syn]) -> int | None:
    """等式を渡された順に試し、当たった 1 本で 1 回書き換える。新しいゴールを返す"""
    d = getMVar(st, g)
    ctx = ctxOf(st, d)
    G = instM(st, d.type)
    for s in rules:
        saved = snapshot(st)
        e, te = elabTerm(st, E, d.ctx, s, None)
        try:
            e, A, a, b, ks = openEq(st, d.ctx, e, te)
        except TypeCheckError:
            restore(st, saved)  # 等しさでないものは、条件を示すときだけ使う
            continue
        old, new = (b, a) if c.m == S.backwards else (a, b)
        if isMVar(spine(old)[0]) is None and findAt(st, c, depth, d, rules, (e, A, old, new, ks), 0, G):
            e, A, old, new = (instS(st, c.m, 0, x) for x in (e, A, old, new))
            Gx, _ = kabs(st, R.correct, ctx, old, 0, G)
            try:
                infer(correct, st.env, fuel, ctx, Lam(A, Gx))
            except TypeCheckError:
                restore(st, saved)
                continue
            g2 = newMVar(st, d.ctx, inst(Gx, new))
            if c.m == S.backwards:
                assign(st, g, ap(e, [Lam(A, Gx), mvTerm(g2)]))
            else:
                assign(st, g, ap(e, [Lam(A, Pi(Gx, shift(2, 0, G))), Lam(G, Var(0)), mvTerm(g2)]))
            return g2
        restore(st, saved)
    return None


def close(st: St, g: int, rules: list[Syn]) -> bool:
    """両辺が同じか、渡されたものがゴールそのものなら閉じる"""
    if closeRfl(st, R.correct, g):
        return True
    d = getMVar(st, g)
    p = factProof(st, d, rules, instM(st, d.type))
    if p is not None:
        assign(st, g, p)
        return True
    return False


def showGoal(st: St, g: int) -> str:
    d = getMVar(st, g)
    return show([x for x, _ in d.ctx], instM(st, d.type))


def runSimp(st: St, c: Cfg, depth: int, g: int, rules: list[Syn]) -> list[int]:
    """閉じたら []、進んで残ったら [新しいゴール]、何も進まなければ失敗"""
    n = 0
    while not close(st, g, rules):
        g2 = step(st, c, depth, g, rules)
        if g2 is None:
            if n > 0 or c.m == S.noProgressOk:
                return [g]
            raise TypeCheckError("simp が何も進めない")
        g, n = g2, n + 1
        if n > c.limit:
            raise TypeCheckError("歩数の上限: " + showGoal(st, g))
    return []


# ## 6. タクティクと宣言（rw に simp の場合を足したもの）


def runTacs(st: St, c: Cfg, goals: list[int], tacs: list) -> None:
    if not tacs:
        if goals:
            raise TypeCheckError("ゴールが残っている: " + showGoal(st, goals[0]))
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
                    return runTacs(st, c, [g2, *gs], rest)
                case _:
                    raise TypeCheckError("intro できない")
        case Exact(s):
            assign(st, g, elabCheck(st, E, d.ctx, s, d.type))
            return runTacs(st, c, gs, rest)
        case Apply(s):
            f, tf = elabTerm(st, E, d.ctx, s, None)
            ks = applyLoop(st, E, g, d, f, tf, 10)
            return runTacs(st, c, [k for k in ks if getMVar(st, k).val is None] + gs, rest)
        case rw.Rw(rules):
            return runTacs(st, c, rw.runRw(st, R.correct, g, rules) + gs, rest)
        case Simp(rules):
            return runTacs(st, c, runSimp(st, c, 2, g, rules) + gs, rest)
    raise AssertionError(tac)


def elabDecl(st: St, c: Cfg, kernel: bool, d: SDecl) -> None:
    ty, tty = elabTerm(st, E, [], d.type, None)
    sortOf(st, tty)
    match d.body:
        case BNone():
            v = None
        case BTerm(s):
            v = elabCheck(st, E, [], s, ty)
        case BTactics(ts):
            g = newMVar(st, [], ty)
            runTacs(st, c, [g], ts)
            v = mvTerm(g)
    ty = instM(st, ty)
    v = instM(st, v) if v is not None else None
    if hasMVar(ty) or (v is not None and hasMVar(v)):
        raise TypeCheckError("穴が埋まらない")
    decl = Decl(d.name, d.kind, ty, v)
    st.env = addDecl(correct, st.env, decl) if kernel else [decl, *st.env]
    st.implicits = [(d.name, implicitPrefix(d.type)), *st.implicits]


def runSurface(c: Cfg, kernel: bool, src: list[str]) -> St:
    st = St(runProgram(correct, prelude), [], [], 0)
    for line in src:
        elabDecl(st, c, kernel, parseDecl(line))
    return st


# ## 7. テスト

A3 = "(a : Nat) → (b : Nat) → (c : Nat) → "
COMM = "((m : Nat) → (n : Nat) → LEq Nat (add m n) (add n m))"
ASSOC = "((x : Nat) → (y : Nat) → (z : Nat) → LEq Nat (add (add x y) z) (add x (add y z)))"
LEFT = "((x : Nat) → (y : Nat) → (z : Nat) → LEq Nat (add x (add y z)) (add y (add x z)))"
ZERO = "((n : Nat) → LEq Nat (add zero n) n)"
G = "(g : (Nat → Nat) → Nat) → ((a : Nat) → LEq Nat (g (fun (x : Nat) => add a x)) a) → "

lib = [
    "theorem add_zero : (m : Nat) → LEq Nat (add m zero) m := fun (m : Nat) (P : Nat → Prop) (h : P m) => h",
    "theorem add_succ : (m : Nat) → (n : Nat) → LEq Nat (add m (succ n)) (succ (add m n)) := fun (m : Nat) (n : Nat) (P : Nat → Prop) (h : P (add m (succ n))) => h",
    "theorem zero_step : (k : Nat) → LEq Nat (add zero k) k → LEq Nat (add zero (succ k)) (succ k) := by intro k; intro ih; simp [add_succ, ih]",
    "theorem zero_add : (n : Nat) → LEq Nat (add zero n) n := by intro n; exact Nat.rec (fun (n : Nat) => LEq Nat (add zero n) n) (add_zero zero) zero_step n",
    "theorem succ_base : (m : Nat) → LEq Nat (add (succ m) zero) (succ (add m zero)) := by intro m; simp [add_zero]",
    "theorem succ_step : (m : Nat) → (k : Nat) → LEq Nat (add (succ m) k) (succ (add m k)) → LEq Nat (add (succ m) (succ k)) (succ (add m (succ k))) := by intro m; intro k; intro ih; simp [add_succ, ih]",
    "theorem succ_add : (m : Nat) → (n : Nat) → LEq Nat (add (succ m) n) (succ (add m n)) := by intro m; intro n; exact Nat.rec (fun (n : Nat) => LEq Nat (add (succ m) n) (succ (add m n))) (succ_base m) (succ_step m) n",
    "theorem comm_base : (m : Nat) → LEq Nat (add m zero) (add zero m) := by intro m; simp [add_zero, zero_add]",
    "theorem comm_step : (m : Nat) → (k : Nat) → LEq Nat (add m k) (add k m) → LEq Nat (add m (succ k)) (add (succ k) m) := by intro m; intro k; intro ih; simp [add_succ, succ_add, ih]",
    "theorem add_comm : (m : Nat) → (n : Nat) → LEq Nat (add m n) (add n m) := by intro m; intro n; exact Nat.rec (fun (n : Nat) => LEq Nat (add m n) (add n m)) (comm_base m) (comm_step m) n",
]

main_ex = "theorem ex1 : (a : Nat) → (b : Nat) → LEq Nat (add (add zero a) (add zero b)) (add b a) := by intro a; intro b; simp [zero_add, add_comm]"

positives: list[tuple[str, list[str]]] = [
    ("通し例と、足し算の交換律の証明", [*lib, main_ex]),
    ("足し算の並べ替え", [f"theorem ac : {ASSOC} → {COMM} → {LEFT} → {A3}LEq Nat (add c (add b a)) (add (add a b) c) := by intro assoc; intro comm; intro left; intro a; intro b; intro c; simp [assoc, comm, left]"]),
    ("進んだがゴールが残る", ["theorem rest : (f : Nat → Nat) → (a : Nat) → (b : Nat) → ((x : Nat) → LEq Nat (f x) x) → LEq Nat a b → LEq Nat (f a) (f b) := by intro f; intro a; intro b; intro h; intro h2; simp [h]; exact h2"]),
    ("条件を、渡した仮定で示す", ["theorem cond : (Q : Prop) → (a : Nat) → (b : Nat) → (Q → LEq Nat a b) → Q → LEq Nat a b := by intro Q; intro a; intro b; intro h; intro q; simp [h, q]"]),
    ("条件を、simp で示す", [f"theorem cond2 : (f : Nat → Nat) → (a : Nat) → (b : Nat) → {ZERO} → ((x : Nat) → LEq Nat (add zero x) x → LEq Nat (f x) b) → LEq Nat (f a) b := by intro f; intro a; intro b; intro z; intro h; simp [h, z]"]),
    ("穴が左辺の fun の中", [f"theorem lam : {G}(d : Nat) → (b : Nat) → LEq Nat (g (fun (x : Nat) => add b x)) b := by intro g; intro h; intro d; intro b; simp [h]"]),
    ("同じ穴が 2 度出る等式", ["theorem twice : (f : Nat → Nat → Nat) → (a : Nat) → (b : Nat) → ((x : Nat) → LEq Nat (f x x) x) → LEq Nat (f a (f b b)) (f a b) := by intro f; intro a; intro b; intro h; simp [h]"]),
    ("束縛の中は、funext を手で使う", [
        "axiom funext : (f : Nat → Nat) → (g : Nat → Nat) → ((x : Nat) → LEq Nat (f x) (g x)) → LEq (Nat → Nat) f g",
        "theorem under : (g : (Nat → Nat) → Nat) → (f : Nat → Nat) → ((x : Nat) → LEq Nat (f x) x) → LEq Nat (g (fun (x : Nat) => f x)) (g (fun (x : Nat) => x)) := by intro g; intro f; intro h; simp [funext (fun (x : Nat) => f x) (fun (x : Nat) => x) h]"]),
]

# 偽の主張。どれも受け付けてはいけない
negatives: list[tuple[str, list[str]]] = [
    ("条件の無い a = b", ["theorem bad1 : (Q : Prop) → (a : Nat) → (b : Nat) → (Q → LEq Nat a b) → LEq Nat a b := by intro Q; intro a; intro b; intro h; simp [h]"]),
    ("f x x = x から f a b = a", ["theorem bad2 : (f : Nat → Nat → Nat) → (a : Nat) → (b : Nat) → ((x : Nat) → LEq Nat (f x x) x) → LEq Nat (f a b) a := by intro f; intro a; intro b; intro h; simp [h]"]),
    ("fun の中の b を、隣の d と取り違える", [f"theorem bad3 : {G}(d : Nat) → (b : Nat) → LEq Nat (g (fun (x : Nat) => add b x)) d := by intro g; intro h; intro d; intro b; simp [h]"]),
    ("fun の変数 x が外に出る", [f"theorem bad4 : {G}(d : Nat) → LEq Nat (g (fun (x : Nat) => add x x)) d := by intro g; intro h; intro d; simp [h]"]),
    ("a = b から a = c", [f"theorem bad5 : {A3}LEq Nat a b → LEq Nat a c := by intro a; intro b; intro c; intro h; simp [h]"]),
]

# 偽ではないが、simp が失敗するはずのもの
fails: list[tuple[str, list[str]]] = [
    ("何も進まない", [f"theorem no1 : {A3}(d : Nat) → LEq Nat a b → LEq Nat c d → LEq Nat c d := by intro a; intro b; intro c; intro d; intro h; intro h2; simp [h]; exact h2"]),
    ("f x = f (f x) は止まらない", ["theorem no2 : (f : Nat → Nat) → (a : Nat) → (b : Nat) → ((x : Nat) → LEq Nat (f x) (f (f x))) → LEq Nat (f a) b → LEq Nat (f a) b := by intro f; intro a; intro b; intro h; intro h2; simp [h]; exact h2"]),
]

# 歩数の上限を小さくして、途中のゴールを見る
loopComm = [f"theorem loop : {COMM} → {A3}LEq Nat (add a b) c → LEq Nat (add a b) c := by intro comm; intro a; intro b; intro c; intro h; simp [comm]; exact h"]


def order(name: str, rules: str) -> list[str]:
    return [f"theorem {name} : (f : Nat → Nat) → (g : Nat → Nat) → {A3}LEq Nat (f a) b → ((x : Nat) → LEq Nat (g (f x)) c) → LEq Nat (g (f a)) c := by intro f; intro g; intro a; intro b; intro c; intro h1; intro h2; simp [{rules}]"]


def why(c: Cfg, kernel: bool, src: list[str]) -> str:
    try:
        runSurface(c, kernel, src)
    except TypeCheckError as e:
        return str(e)
    return "通った"


def names(want: bool, c: Cfg, kernel: bool, ts) -> str:
    l = [n for n, src in ts if (why(c, kernel, src) == "通った") == want]
    return "-" if not l else " / ".join(l)


def rwWhy(kernel: bool, src: list[str]) -> str:
    try:
        rw.runSurface(R.correct, kernel, [s.replace("simp [h]", "rw [h]") for s in src])
    except TypeCheckError as e:
        return str(e)
    return "通った"


def main() -> None:
    print("rw の穴: ∀ の引数が、左辺の fun の中に出る")
    for n, src in [positives[5], negatives[2], negatives[3]]:
        print(f"  {n}: カーネルあり: {rwWhy(True, src)} / カーネルなし: {rwWhy(False, src)}")
    for m in SimpMutant:
        c = Cfg(m, 40)
        print(m.name)
        print(f"  カーネルあり: 合格させるテストで落ちた: {names(False, c, True, positives)}")
        print(f"  カーネルなし: 合格させるテストで落ちた: {names(False, c, False, positives)}")
        print(f"  カーネルあり: 偽の主張で通った: {names(True, c, True, negatives)}")
        print(f"  カーネルなし: 偽の主張で通った: {names(True, c, False, negatives)}")
        print(f"  カーネルあり: simp が失敗するはずのもので通った: {names(True, c, True, fails)}")
        print(f"  カーネルなし: simp が失敗するはずのもので通った: {names(True, c, False, fails)}")
    print("拒まれ方（正しい版、歩数の上限 3）")
    for n, src in negatives + fails:
        print(f"  {n}: {why(Cfg(S.correct, 3), True, src)}")
    print("通し例の 1 歩ずつ（歩数の上限を 0, 1, 2, … にして止める）")
    for i in range(4):
        print(f"  {i + 1}: {why(Cfg(S.correct, i), False, [*axioms, main_ex])}")
    print("交換律だけを、順序を見ずに当てる")
    for i in range(3):
        print(f"  {i + 1}: {why(Cfg(S.noOrder, i), True, loopComm)}")
    print("交換律だけを、順序を見て当てる")
    print("  " + why(CORRECT, True, loopComm))
    print("当てる順: h1 : f a = b、h2 : ∀ x, g (f x) = c で、g (f a) = c を示す")
    print("  simp [h1, h2]: " + why(CORRECT, True, order("o1", "h1, h2")))
    print("  simp [h2, h1]: " + why(CORRECT, True, order("o2", "h2, h1")))
    print("ex1 の項")
    st = runSurface(CORRECT, True, positives[0][1])
    print("  " + show([], env_get(st.env, "ex1").value))


# 1 歩ずつ見るときは、lib の証明まで上限で止まらないように、使う 2 本を公理で置く
axioms = [f"axiom zero_add : {ZERO[1:-1]}", f"axiom add_comm : {COMM[1:-1]}"]


if __name__ == "__main__":
    main()
