"""
Induction.lean を Python で書き写したもの（2026-12-24）。節の番号・名前・テストの順を Lean にそろえた。
実行: python3 induction.py
出力は Lean の #eval と同じになるはず。

step6（surface.py）・rw（rw.py）・simp（simp.py）は変えずに読み込み、induction を足す。
  induction t
  induction t generalizing a b
  induction t with | leaf | node l v r ihl ihr
with の後ろは、場合ごとの名前だけを書く（本物の Lean のような => は無い）。場合ごとのゴールは、宣言の順に並ぶ。
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, auto
from typing import Callable

import rw
import simp
from rw import R, hasLoose, show
from simp import Simp, showGoal
from surface import (
    App, Apply, ArgKind, BNone, BTactics, BTerm, Const, Decl, Env, Exact, Id, Ind, Intro, Item, Lam, N, Pi, SDecl,
    SIdent, Sort, St, Sym, Syn, Term, Tok, TypeCheckError, Var, addDecl, ap, applyLoop, arr, assign, c, classify,
    correct, ctorType, ctorsOf, elabCheck, elabTerm, elimAllowed, env_get, findIdx, fuel, getMVar, hasMVar,
    implicitPrefix, inferOnly, inst, instM, lamAll, mkInd, mvTerm, newMVar, parseAll, parseDecl as parseDecl6, piAll,
    prelude, recType, runProgram, shift, sortOf, span, splitSemi, tokenize, unpi, whnf, whnfE,
)

E = rw.E


# ## 1. 構文: induction t generalizing a with | leaf | node l v r ihl ihr


@dataclass(frozen=True)
class Induction:
    target: Syn
    gens: list[str]
    alts: list[tuple[str, list[str]]] | None  # (構成子, 引数と仮定の名前)。with が無ければ None


def splitBar(ts: list[Tok]) -> list[list[Tok]]:
    match span(lambda t: t != Sym("|"), ts):
        case (a, []):
            return [a]
        case (a, [_, *r]):
            return [a, *splitBar(r)]
    raise AssertionError(ts)


def parseIds(ts: list[Tok]) -> list[str]:
    match ts:
        case []:
            return []
        case [Id(x), *r]:
            return [x, *parseIds(r)]
        case _:
            raise TypeCheckError("名前が要る")


def parseAlt(ts: list[Tok]) -> tuple[str, list[str]]:
    match parseIds(ts):
        case [con, *xs]:
            return con, xs
        case _:
            raise TypeCheckError("構成子の名前が要る")


def parseTac(ts: list[Tok]):
    match ts:
        case [Id("induction"), *r]:
            head, w = span(lambda t: t != Id("with"), r)
            tgt, g = span(lambda t: t != Id("generalizing"), head)
            alts = None if not w else [parseAlt(a) for a in splitBar(w[1:])[1:]]
            return Induction(parseAll(tgt), parseIds(g[1:]), alts)
        case _:
            return simp.parseTac(ts)


def parseDecl(s: str) -> SDecl:
    match span(lambda t: t != Id("by"), tokenize(list(s))):
        case (_, []):
            return parseDecl6(s)
        case (_, [_, *r]):
            d = parseDecl6(s[:s.index(":= by")])
            return SDecl(d.kind, d.name, d.type, BTactics([parseTac(x) for x in splitSemi(r)]))
    raise AssertionError(s)


# ## 2. わざと壊す場所（変異）


class IndMutant(Enum):
    correct = auto()
    noRevert = auto()     # 帰納法の変数に関係する仮定を、ゴールに戻さない
    hypChanged = auto()   # 戻さずに、仮定の型だけを新しい値の話に書き換える
    noShift = auto()      # motive の中で、外の変数の番号を 1 つずらし忘れる
    ihSelf = auto()       # 帰納法の仮定として、示したい結論そのものを渡す
    dropCase = auto()     # 最後の場合を、ゴールとして報告しない
    noElimCheck = auto()  # Prop の値からデータを作ってよいかを確かめない
    propRec = auto()      # 再帰子の宇宙を、いつも Prop にする


J = IndMutant


# ## 3. motive: 変数ごとの主張を作る


def ren(f: Callable[[int], int], k: int, t: Term) -> Term:
    """外の変数の番号を f で付け替える。k は、途中で入った束縛の数"""
    match t:
        case Var(i):
            return Var(i if i < k else f(i - k) + k)
        case Pi(a, b):
            return Pi(ren(f, k, a), ren(f, k + 1, b))
        case Lam(a, b):
            return Lam(ren(f, k, a), ren(f, k + 1, b))
        case App(g, x):
            return App(ren(f, k, g), ren(f, k, x))
        case _:
            return t


def typeAt(ctx: list[Term], j: int) -> Term:
    """j 番の変数の型を、文脈の全部が見える所から読める形にする"""
    return shift(j + 1, 0, ctx[j])


def toRevert(m: IndMutant, ctx: list[Term], i: int, gens: list[int]) -> list[int]:
    """ゴールに戻す変数。古い順（番号の大きい順）に見て、i か、もう選んだ変数に関係するものを選ぶ"""
    out: list[int] = []
    for j in reversed(range(len(ctx))):
        if j == i:
            continue
        dep = any(hasLoose(1, k, typeAt(ctx, j)) for k in [i, *out])
        if j in gens or (dep and m != J.noRevert):
            out = [*out, j]
    return out


def mkMotive(m: IndMutant, ctx: list[Term], I: str, i: int, rev: list[int], G: Term) -> Term:
    """fun (x : I) => (r1 : R1) → … → (rk : Rk) → G。r は rev を古い順に並べたもの"""

    def f(p: int, j: int) -> int:
        # x と、r を p 個置いた中から見た、元の j 番の変数の番号
        if j == i:
            return p
        if j in rev[:p]:
            return p - 1 - rev.index(j)
        return j + p if m == J.noShift else j + p + 1

    tys = [ren(lambda j, p=p: f(p, j), 0, typeAt(ctx, r)) for p, r in enumerate(rev)]
    return Lam(Const(I, 0), piAll(tys, ren(lambda j: f(len(rev), j), 0, G)))


# ## 4. 場合ごとのゴール


def beta(t: Term) -> Term:
    """motive に値を入れた所 (fun x => …) v を計算する"""
    match t:
        case App(f, x):
            f2, x2 = beta(f), beta(x)
            match f2:
                case Lam(_, b):
                    return beta(inst(b, x2))
                case _:
                    return App(f2, x2)
        case Pi(a, b):
            return Pi(beta(a), beta(b))
        case Lam(a, b):
            return Lam(beta(a), beta(b))
        case _:
            return t


def minorTypes(env: Env, I: str, u: int, motive: Term) -> list[Term]:
    """再帰子の型に motive を入れて、場合の型を順に取り出す"""
    t, out = recType(env, I, u), []
    match t:
        case Pi(_, b):
            t = inst(b, motive)
    for _ in ctorsOf(env, I):
        match t:
            case Pi(a, b):
                out = [*out, beta(a)]
                t = inst(b, Sort(0))  # 後ろの型には出てこないので、何を入れてもよい
    return out


def peel(n: int, t: Term) -> tuple[list[Term], Term]:
    """先頭の n 個の → を外す"""
    match t:
        case Pi(a, b) if n > 0:
            as_, r = peel(n - 1, b)
            return [a, *as_], r
        case _:
            return [], t


def numIH(env: Env, I: str, con: str) -> int:
    return len([a for a in unpi(ctorType(env, con))[0] if classify(I, a) in (ArgKind.direct, ArgKind.func)])


def altNames(alts, con: str, n: int) -> list[str]:
    """場合の引数と仮定の名前。書いていないものは、使えない名前 x✝ にする"""
    if alts is None:
        return ["x✝"] * n
    for k, xs in alts:
        if k == con:
            if len(xs) > n:
                raise TypeCheckError(f"{con} の名前が多すぎる")
            return xs + ["x✝"] * (n - len(xs))
    raise TypeCheckError(f"{con} の場合が無い")


def runInduction(st: St, m: IndMutant, g: int, t: Induction) -> list[int]:
    env = st.env
    d = getMVar(st, g)
    names = [x for x, _ in d.ctx]
    ctx = [instM(st, ty) for _, ty in d.ctx]
    G = instM(st, d.type)
    # 1. どの変数の、どの帰納型か
    i = findIdx(lambda x: SIdent(x) == t.target, names)
    if i is None:
        raise TypeCheckError("変数でないものには使えない")
    I = whnf(env, fuel, typeAt(ctx, i))
    d2 = env_get(env, I.n) if isinstance(I, Const) else None
    if d2 is None or not isinstance(d2.kind, Ind):
        raise TypeCheckError("帰納型の変数ではない")
    I = I.n
    # 2. ゴールに戻す変数を決めて、motive を作る
    gens = []
    for x in t.gens:
        j = findIdx(lambda y: y == x, names)
        if j is None or j == i:
            raise TypeCheckError(f"{x} は generalizing できない")
        gens.append(j)
    rev = toRevert(m, ctx, i, gens)
    if hasMVar(G) or any(hasMVar(ctx[j]) for j in rev):
        raise TypeCheckError("決まっていない穴が残っている")
    full = mkMotive(m, ctx, I, i, rev, G)
    motive = mkMotive(m, ctx, I, i, [], G) if m == J.hypChanged else full
    # 3. 再帰子の宇宙は、motive の返す型の宇宙
    body = motive.b
    u = sortOf(st, inferOnly(correct, env, fuel, [Const(I, 0), *ctx], body))
    if m != J.noElimCheck and not elimAllowed(correct, env, fuel, I, u):
        raise TypeCheckError(f"{I} は Prop なので、データは作れない")
    # 4. 場合ごとに、引数・帰納法の仮定・戻した変数を置いて、新しいゴールを作る
    for con, _ in t.alts or []:
        if con not in ctorsOf(env, I):
            raise TypeCheckError(f"{con} は {I} の構成子ではない")
    ctx2 = [(x + "✝" if j == i or j in rev else x, ty) for j, (x, ty) in enumerate(d.ctx)]
    minors, goals = [], []
    for con, tyF, tyM in zip(ctorsOf(env, I), minorTypes(env, I, u, full), minorTypes(env, I, u, motive)):
        k = len(unpi(ctorType(env, con))[0])
        r = numIH(env, I, con)
        fields, rest = peel(k, tyF)
        ihs = peel(r, peel(k, tyM)[1])[0]
        _, concl = peel(r, rest)
        if m == J.ihSelf:
            ihs = [shift(-(r - q), 0, concl) for q in range(r)]
        olds, newG = peel(len(rev), concl)
        ns = altNames(t.alts, con, k + r) + [names[j] for j in rev]
        tys = fields + ihs + olds
        gctx = ctx2
        for x, ty in zip(ns, tys):
            gctx = [(x, ty), *gctx]
        g2 = newMVar(st, gctx, newG)
        goals.append(g2)
        if m == J.hypChanged:
            inner = ap(lamAll(olds, mvTerm(g2)), [Var(j + k + r) for j in rev])
            minors.append(lamAll(fields + ihs, inner))
        else:
            minors.append(lamAll(tys, mvTerm(g2)))
    # 5. 再帰子に、motive・場合・変数を渡す。戻した変数は、最後に渡し直す
    rec = Const(I + ".rec", 0 if m == J.propRec else u)
    back = [] if m == J.hypChanged else [Var(j) for j in rev]
    assign(st, g, ap(rec, [motive, *minors, Var(i), *back]))
    return goals[:-1] if m == J.dropCase else goals


# ## 5. タクティクと宣言（simp に induction の場合を足したもの）


def step(st: St, m: IndMutant, goals: list[int], tac) -> list[int]:
    """タクティクを 1 つ動かして、残りのゴールを返す"""
    if not goals:
        raise TypeCheckError("ゴールが無い")
    g, gs = goals[0], goals[1:]
    d = getMVar(st, g)
    match tac:
        case Intro(x):
            match whnfE(st, d.type):
                case Pi(a, b):
                    g2 = newMVar(st, [(x, a), *d.ctx], b)
                    assign(st, g, Lam(a, mvTerm(g2)))
                    return [g2, *gs]
                case _:
                    raise TypeCheckError("intro できない")
        case Exact(s):
            assign(st, g, elabCheck(st, E, d.ctx, s, d.type))
            return gs
        case Apply(s):
            f, tf = elabTerm(st, E, d.ctx, s, None)
            ks = applyLoop(st, E, g, d, f, tf, 10)
            return [k for k in ks if getMVar(st, k).val is None] + gs
        case rw.Rw(rules):
            return rw.runRw(st, R.correct, g, rules) + gs
        case Simp(rules):
            return simp.runSimp(st, simp.CORRECT, 2, g, rules) + gs
        case Induction():
            return runInduction(st, m, g, tac) + gs
    raise AssertionError(tac)


def runTacs(st: St, m: IndMutant, goals: list[int], tacs: list) -> None:
    for tac in tacs:
        goals = step(st, m, goals, tac)
    if goals:
        raise TypeCheckError("ゴールが残っている: " + showGoal(st, goals[0]))


def elabDecl(st: St, m: IndMutant, kernel: bool, d: SDecl) -> None:
    ty, tty = elabTerm(st, E, [], d.type, None)
    sortOf(st, tty)
    match d.body:
        case BNone():
            v = None
        case BTerm(s):
            v = elabCheck(st, E, [], s, ty)
        case BTactics(ts):
            g = newMVar(st, [], ty)
            runTacs(st, m, [g], ts)
            v = mvTerm(g)
    ty = instM(st, ty)
    v = instM(st, v) if v is not None else None
    if hasMVar(ty) or (v is not None and hasMVar(v)):
        raise TypeCheckError("穴が埋まらない")
    decl = Decl(d.name, d.kind, ty, v)
    st.env = addDecl(correct, st.env, decl) if kernel else [decl, *st.env]
    st.implicits = [(d.name, implicitPrefix(d.type)), *st.implicits]


# 表面の言語には inductive が無いので、テストで使う帰納型はカーネルに直接渡す
types: list[Item] = [
    mkInd("Tree", 1, [("leaf", c("Tree")), ("node", arr(c("Tree"), arr(N, arr(c("Tree"), c("Tree")))))]),
    mkInd("Inf", 1, [("stop", c("Inf")), ("sup", arr(arr(N, c("Inf")), c("Inf")))]),  # 枝が自然数の数だけある木
    mkInd("TwoP", 0, [("lft", c("TwoP")), ("rgt", c("TwoP"))]),  # Prop に置いた 2 択
]


def startSt() -> St:
    env = runProgram(correct, prelude + types)
    assert env is not None
    return St(env, [], [], 0)


def runSurface(m: IndMutant, kernel: bool, src: list[str]) -> St:
    st = startSt()
    for line in src:
        elabDecl(st, m, kernel, parseDecl(line))
    return st


# ## 6. テスト

natLib = [
    "theorem add_zero : (m : Nat) → LEq Nat (add m zero) m := fun (m : Nat) (P : Nat → Prop) (h : P m) => h",
    "theorem add_succ : (m : Nat) → (n : Nat) → LEq Nat (add m (succ n)) (succ (add m n)) := fun (m : Nat) (n : Nat) (P : Nat → Prop) (h : P (add m (succ n))) => h",
    "theorem zero_add : (n : Nat) → LEq Nat (add zero n) n := by intro n; induction n with | zero | succ k ih; exact add_zero zero; rw [add_succ, ih]",
    "theorem succ_add : (m : Nat) → (n : Nat) → LEq Nat (add (succ m) n) (succ (add m n)) := by intro m; intro n; induction n with | zero | succ k ih; simp [add_zero]; simp [add_succ, ih]",
    "theorem add_assoc : (a : Nat) → (b : Nat) → (n : Nat) → LEq Nat (add (add a b) n) (add a (add b n)) := by intro a; intro b; intro n; induction n with | zero | succ k ih; simp [add_zero]; simp [add_succ, ih]",
]

mirrorLib = [
    "def mirror : Tree → Tree := by intro t; induction t with | leaf | node l v r a b; exact leaf; exact node b v a",
    "theorem mirror_node : (l : Tree) → (v : Nat) → (r : Tree) → LEq Tree (mirror (node l v r)) (node (mirror r) v (mirror l)) := fun (l : Tree) (v : Nat) (r : Tree) (P : Tree → Prop) (h : P (mirror (node l v r))) => h",
]

mirrorThm = "theorem mirror_mirror : (t : Tree) → LEq Tree (mirror (mirror t)) t := by intro t; induction t with | leaf | node l v r ihl ihr; intro P; intro h; exact h; simp [mirror_node, ihl, ihr]"

# 木の値が全部 0。節では「左も、値も、右も」を、C を使った形（かつ）で書く
allZLib = [
    "def AllZ : Tree → Prop := by intro t; induction t with | leaf | node l v r a b; exact TrueP; exact (C : Prop) → (a → LEq Nat v zero → b → C) → C",
]

allZThm = "theorem allZ_mirror : (t : Tree) → AllZ t → AllZ (mirror t) := by intro t; intro h; induction t with | leaf | node l v r ihl ihr; exact h; intro C; intro k; exact h C (fun (hl : AllZ l) (hv : LEq Nat v zero) (hr : AllZ r) => k (ihr hr) hv (ihl hl))"

sizeLib = [
    "def size : Tree → Nat := by intro t; induction t with | leaf | node l v r a b; exact zero; exact succ (add a b)",
    "def sizeAcc : Tree → Nat → Nat := by intro t; induction t with | leaf | node l v r a b; intro x; exact x; intro x; exact a (succ (b x))",
    "theorem size_leaf : LEq Nat (size leaf) zero := fun (P : Nat → Prop) (h : P zero) => h",
    "theorem size_node : (l : Tree) → (v : Nat) → (r : Tree) → LEq Nat (size (node l v r)) (succ (add (size l) (size r))) := fun (l : Tree) (v : Nat) (r : Tree) (P : Nat → Prop) (h : P (size (node l v r))) => h",
    "theorem acc_leaf : (x : Nat) → LEq Nat (sizeAcc leaf x) x := fun (x : Nat) (P : Nat → Prop) (h : P x) => h",
    "theorem acc_node : (l : Tree) → (v : Nat) → (r : Tree) → (x : Nat) → LEq Nat (sizeAcc (node l v r) x) (sizeAcc l (succ (sizeAcc r x))) := fun (l : Tree) (v : Nat) (r : Tree) (x : Nat) (P : Nat → Prop) (h : P (sizeAcc (node l v r) x)) => h",
]


def accThm(gen: str) -> str:
    return f"theorem acc_size : (t : Tree) → (x : Nat) → LEq Nat (sizeAcc t x) (add (size t) x) := by intro t; intro x; induction t {gen}with | leaf | node l v r ihl ihr; simp [acc_leaf, size_leaf, zero_add]; simp [acc_node, size_node, ihl, ihr, succ_add, add_succ, add_assoc]"


PQ = "(P : Nat → Prop) → (Q : Nat → Prop) → (P zero → Q zero) → "

positives: list[tuple[str, list[str]]] = [
    ("0 + n = n", natLib[:3]),
    ("足し算の結合律（外に a と b）", [*natLib[:2], natLib[4]]),
    ("変数が文脈の途中にある", [*natLib[:2], "theorem mid : (a : Nat) → (n : Nat) → (b : Nat) → LEq Nat b a → LEq Nat (add (add a zero) n) (add a n) := by intro a; intro n; intro b; intro h; induction n with | zero | succ k ih; simp [add_zero]; simp [add_succ, ih]"]),
    ("2 回ひっくり返すと元の木", [*mirrorLib, mirrorThm]),
    ("変数に関係する仮定（木の値が全部 0）", [*mirrorLib, *allZLib, allZThm]),
    ("仮定が芋づるで関係する", [
        "axiom T : Nat → Type",
        "axiom F : (n : Nat) → T n → Prop",
        "axiom H : (n : Nat) → T n → Prop",
        "theorem chain : ((v : T zero) → F zero v → H zero v) → ((k : Nat) → ((v : T k) → F k v → H k v) → (v : T (succ k)) → F (succ k) v → H (succ k) v) → (n : Nat) → (v : T n) → F n v → H n v := by intro h0; intro hs; intro n; intro v; intro h; induction n with | zero | succ k ih; exact h0 v h; exact hs k ih v h"]),
    ("generalizing（木の数え上げ）", [*natLib, *sizeLib, accThm("generalizing x ")]),
    ("枝が無限にある木", ["theorem inf : (P : Inf → Prop) → P stop → ((f : Nat → Inf) → ((n : Nat) → P (f n)) → P (sup f)) → (t : Inf) → P t := by intro P; intro h0; intro hs; intro t; induction t with | stop | sup f ih; exact h0; exact hs f ih"]),
    ("場合が 0 個の型", ["theorem ex_falso : (a : Nat) → (e : Empty) → LEq Nat a zero := by intro a; intro e; induction e"]),
    ("データを作る", ["def double : Nat → Nat := by intro n; induction n with | zero | succ k r; exact zero; exact succ (succ r)", "theorem four : LEq Nat (double (succ (succ zero))) (succ (succ (succ (succ zero)))) := fun (P : Nat → Prop) (h : P (double (succ (succ zero)))) => h"]),
]

# 偽の主張。どれも受け付けてはいけない
negatives: list[tuple[str, list[str]]] = [
    ("Q k を P k 抜きで使う", [f"theorem bad1 : {PQ}((k : Nat) → Q k → P (succ k) → Q (succ k)) → (n : Nat) → P n → Q n := by intro P; intro Q; intro h0; intro hs; intro n; intro h; induction n with | zero | succ k ih; exact h0 h; exact hs k ih h"]),
    ("b = 0 から a = 0", ["theorem bad2 : (a : Nat) → (b : Nat) → LEq Nat b zero → (n : Nat) → LEq Nat a zero := by intro a; intro b; intro hb; intro n; induction n with | zero | succ k ih; exact hb; exact hb"]),
    ("全ての n が 0", ["theorem bad3 : (n : Nat) → LEq Nat n zero := by intro n; induction n with | zero | succ k ih; intro P; intro h; exact h; exact ih"]),
    ("Prop の 2 択から 0 = 1", [
        "def pick : TwoP → Nat := by intro h; induction h with | lft | rgt; exact zero; exact succ zero",
        "theorem irrel : (a : TwoP) → (b : TwoP) → LEq Nat (pick a) (pick b) := fun (a : TwoP) (b : TwoP) (P : Nat → Prop) (h : P (pick a)) => h",
        "theorem bad4 : LEq Nat zero (succ zero) := irrel lft rgt"]),
    ("全ての木は leaf（節の場合を書かない）", ["theorem bad5 : (t : Tree) → LEq Tree t leaf := by intro t; induction t with | leaf | node l v r ihl ihr; intro P; intro h; exact h"]),
]

# 偽ではないが、失敗するはずのもの
fails: list[tuple[str, list[str]]] = [
    ("generalizing を忘れる", [*natLib, *sizeLib, accThm("")]),
    ("変数でないもの", [*natLib[:2], "theorem no2 : (a : Nat) → (b : Nat) → LEq Nat (add zero (add a b)) (add a b) := by intro a; intro b; induction (add a b) with | zero | succ k ih; exact add_zero zero; rw [add_succ, ih]"]),
    ("帰納型でない変数", ["theorem no3 : (f : Nat → Nat) → LEq (Nat → Nat) f f := by intro f; induction f"]),
    ("Prop の 2 択から数を作る", ["def no4 : TwoP → Nat := by intro h; induction h with | lft | rgt; exact zero; exact succ zero"]),
    ("ゴールに決まっていない穴がある", [
        "axiom trans : (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat a b → LEq Nat b c → LEq Nat a c",
        "theorem no5 : (n : Nat) → LEq Nat n n := by intro n; apply trans n _ n; induction n"]),
]


def why(m: IndMutant, kernel: bool, src: list[str]) -> str:
    try:
        runSurface(m, kernel, src)
    except TypeCheckError as e:
        return str(e)
    return "通った"


def names_(want: bool, m: IndMutant, kernel: bool, ts) -> str:
    l = [n for n, src in ts if (why(m, kernel, src) == "通った") == want]
    return "-" if not l else " / ".join(l)


def showDef(src: list[str], n: str) -> str:
    d = env_get(runSurface(J.correct, True, src).env, n)
    return show([], d.value) if d is not None and d.value is not None else "無い"


def main() -> None:
    for m in IndMutant:
        print(m.name)
        print(f"  カーネルあり: 合格させるテストで落ちた: {names_(False, m, True, positives)}")
        print(f"  カーネルなし: 合格させるテストで落ちた: {names_(False, m, False, positives)}")
        print(f"  カーネルあり: 偽の主張で通った: {names_(True, m, True, negatives)}")
        print(f"  カーネルなし: 偽の主張で通った: {names_(True, m, False, negatives)}")
        print(f"  カーネルあり: 失敗するはずのもので通った: {names_(True, m, True, fails)}")
        print(f"  カーネルなし: 失敗するはずのもので通った: {names_(True, m, False, fails)}")
    print("拒まれ方（正しい版）")
    for n, src in negatives + fails:
        print(f"  {n}: {why(J.correct, True, src)}")
    print("拒まれ方（壊した版で、カーネルなしなら通る偽の主張）")
    for m in IndMutant:
        for n, src in negatives:
            if why(m, False, src) == "通った":
                print(f"  {m.name}: {n}: {why(m, True, src)}")
    print("作られた項")
    print("  mirror: " + showDef(mirrorLib, "mirror"))
    print("  zero_add: " + showDef(natLib[:3], "zero_add"))
    print("  allZ_mirror: " + showDef([*mirrorLib, *allZLib, allZThm], "allZ_mirror"))


if __name__ == "__main__":
    main()
