"""
Props.lean を Python で書き写したもの（2026-12-07）。節の番号・名前・テストの順を Lean にそろえた。
実行: python3 props.py
出力は Lean の #eval と同じになるはず（`#print axioms` の行を除く）。
1 節と 3〜6 節は ind.py と同じ（6 節の ι 簡約から変異を除いた）。

Lean との違い
  - Except の代わりに例外（TypeCheckError）を投げる。runProgram は通れば環境を、拒まれれば None を返す。
    proofType と argsAllProp は、Lean で `.error _` を受ける所で TypeCheckError を受ける
  - 環境は list[Decl]（後から足した宣言が先頭）。Env.get? は env_get で、先頭から最初に合う宣言を返す。
    addInd が返す並び（再帰子、構成子を後ろから、帰納型、それまでの環境）も Lean と同じにした
  - Kind のうち中身の無いもの（defn・thm・ax）は Enum、中身のあるもの（ind・ctor・recur）は
    小さな dataclass（Ind・Ctor・Recur）にした
  - Item は Decl と IndDecl のどちらか（Lean の Item.decl・Item.ind の包みは無い）
  - Int.toNat は max(0, …)、List.getD は範囲外なら既定値、`args[p]?` は範囲を確かめてから読む
  - 燃料は Lean と同じ所に渡した（出力を突き合わせるため）
  - proofIrrelAll では、型の型の型…と比べ続けて燃料（1000）を使い切るまで isDefEq が入れ子になる。
    Python の再帰の上限（既定 1000）では足りないので、sys.setrecursionlimit で上げた
"""

from __future__ import annotations

import sys
from dataclasses import dataclass
from enum import Enum, auto

sys.setrecursionlimit(20000)


# ## 1. 項・宣言・環境


@dataclass(frozen=True)
class Var:
    i: int


@dataclass(frozen=True)
class Sort:
    u: int  # Sort u。Sort 0 が Prop、Sort (n+1) が Type n


@dataclass(frozen=True)
class Pi:
    a: Term  # Π (x : a), b
    b: Term


@dataclass(frozen=True)
class Lam:
    a: Term  # λ (x : a), b
    b: Term


@dataclass(frozen=True)
class App:
    f: Term
    x: Term


@dataclass(frozen=True)
class Const:
    n: str
    u: int  # u は再帰子の動機の宇宙 Sort u。ほかの定数では 0


Term = Var | Sort | Pi | Lam | App | Const


class Kind(Enum):
    defn = auto()
    thm = auto()
    ax = auto()


@dataclass(frozen=True)
class Ind:
    """帰納型。構成子の名前を順に"""
    ctors: tuple[str, ...]


@dataclass(frozen=True)
class Ctor:
    """構成子。何番目か"""
    ind: str
    idx: int


@dataclass(frozen=True)
class Recur:
    """再帰子"""
    ind: str


AnyKind = Kind | Ind | Ctor | Recur


@dataclass(frozen=True)
class Decl:
    name: str
    kind: AnyKind
    type: Term
    value: Term | None


@dataclass(frozen=True)
class IndDecl:
    """inductive 宣言の入力: 名前、入る宇宙 Sort u（0 なら Prop）、構成子の名前と型"""
    name: str
    univ: int
    ctors: list[tuple[str, Term]]


Item = Decl | IndDecl

# 環境。後から足した宣言が先頭
Env = list[Decl]


def has(l: list[str], n: str) -> bool:
    return any(x == n for x in l)


def env_get(env: Env, n: str) -> Decl | None:
    """Lean の Env.get?。先頭（新しい方）から見て、最初に名前の合う宣言"""
    for d in env:
        if d.name == n:
            return d
    return None


def getD(l: list, i: int, default):
    """Lean の List.getD"""
    return l[i] if 0 <= i < len(l) else default


# ## 2. わざと壊す場所（変異）


class Mutant(Enum):
    correct = auto()
    predicativeProp = auto()  # Π の宇宙を imax でなく max にする（Prop の非可述性をなくす）
    noProofIrrel = auto()     # 証明の無関係性を入れない
    proofIrrelAll = auto()    # 証明の無関係性を、Prop 以外の型にも広げる
    largeElimAll = auto()     # Prop の帰納型から何にでも除去できる
    largeElimNone = auto()    # Prop の帰納型からは、部分単一の型でも Prop にしか除去できない
    propInProp = auto()       # Prop : Prop にする


(correct, predicativeProp, noProofIrrel, proofIrrelAll,
 largeElimAll, largeElimNone, propInProp) = Mutant


def imax(u: int, v: int) -> int:
    return 0 if v == 0 else max(u, v)


# ## 3. 番号のずらしと代入


def shift(d: int, c: int, t: Term) -> Term:
    match t:
        case Var(i):
            return Var(i) if i < c else Var(max(0, i + d))
        case Sort(u):
            return Sort(u)
        case Pi(a, b):
            return Pi(shift(d, c, a), shift(d, c + 1, b))
        case Lam(a, b):
            return Lam(shift(d, c, a), shift(d, c + 1, b))
        case App(f, x):
            return App(shift(d, c, f), shift(d, c, x))
        case Const(n, u):
            return Const(n, u)
    raise AssertionError(t)


def subst(j: int, s: Term, t: Term) -> Term:
    match t:
        case Var(i):
            return s if i == j else Var(i)
        case Sort(u):
            return Sort(u)
        case Pi(a, b):
            return Pi(subst(j, s, a), subst(j + 1, shift(1, 0, s), b))
        case Lam(a, b):
            return Lam(subst(j, s, a), subst(j + 1, shift(1, 0, s), b))
        case App(f, x):
            return App(subst(j, s, f), subst(j, s, x))
        case Const(n, u):
            return Const(n, u)
    raise AssertionError(t)


def inst(body: Term, arg: Term) -> Term:
    return shift(-1, 0, subst(0, shift(1, 0, arg), body))


def ap(f: Term, xs: list[Term]) -> Term:
    for x in xs:
        f = App(f, x)
    return f


def unpi(t: Term) -> tuple[list[Term], Term]:
    """Π の列をほどく: Π (a1 : A1) … (ak : Ak), B ↦ ([A1, …, Ak], B)"""
    match t:
        case Pi(a, b):
            r = unpi(b)
            return [a, *r[0]], r[1]
        case _:
            return [], t


def piAll(as_: list[Term], b: Term) -> Term:
    for a in reversed(as_):
        b = Pi(a, b)
    return b


def lamAll(as_: list[Term], b: Term) -> Term:
    for a in reversed(as_):
        b = Lam(a, b)
    return b


def spine(t: Term) -> tuple[Term, list[Term]]:
    """適用の列をほどく: f a1 … ak ↦ (f, [a1, …, ak])"""
    match t:
        case App(f, x):
            r = spine(f)
            return r[0], r[1] + [x]
        case _:
            return t, []


def vars_(n: int) -> list[Term]:
    """`[var (n-1), …, var 0]`（Lean の vars。Python の組み込み vars と名前がぶつかるので _ を付けた）"""
    return [Var(i) for i in reversed(range(n))]


def mentions(n: str, t: Term) -> bool:
    match t:
        case Const(m, _):
            return m == n
        case Var(_):
            return False
        case Sort(_):
            return False
        case Pi(a, b):
            return mentions(n, a) or mentions(n, b)
        case Lam(a, b):
            return mentions(n, a) or mentions(n, b)
        case App(a, b):
            return mentions(n, a) or mentions(n, b)
    raise AssertionError(t)


def isConst(n: str, t: Term) -> bool:
    match t:
        case Const(m, _):
            return m == n
        case _:
            return False


# ## 4. 構成子の引数の分類と、厳密正値性
#
# 構成子の引数の型は次のどれか。
#   - plain: 帰納型を含まない
#   - direct: 帰納型そのもの（`succ : Nat → Nat` の引数）
#   - func: `Π (x1 : B1) … (xn : Bn), I` で、B に帰納型を含まない（無限に枝分かれする木）
#   - bad: それ以外で帰納型を含む（`(Bad → Empty) → Bad` の引数）。厳密正値性を破る


class ArgKind(Enum):
    plain = auto()
    direct = auto()
    func = auto()  # Lean では func (n : Nat)。n はどこでも使っていないので持たせなかった
    bad = auto()


def classify(I: str, a: Term) -> ArgKind:
    if not mentions(I, a):
        return ArgKind.plain
    bs, r = unpi(a)
    if isConst(I, r) and all(not mentions(I, b) for b in bs):
        return ArgKind.direct if not bs else ArgKind.func
    return ArgKind.bad


# ## 5. 再帰子の型を作る
#
# `I.rec.{w} : Π (motive : I → Sort w), minor_0 → … → minor_{n-1} → Π (t : I), motive t`
# 構成子 `c : Π (a1 : A1) … (ak : Ak), I` の場合（minor）は
# `Π (a1 : A1) … (ak : Ak), Π (帰納法の仮定 …), motive (c a1 … ak)`。
# 帰納法の仮定は、direct な引数 a に `motive a`、func な引数 f に `Π (xs : Bs), motive (f xs)`。


def minorType(I: str, c: str, cty: Term, i: int) -> Term:
    """i 番目の構成子の場合の型。外側に motive と、前の場合 i 個が束縛されている"""
    args, _ = unpi(cty)
    k = len(args)
    # 再帰する引数の位置
    recs = [p for p in range(k)
            if p < len(args) and classify(I, args[p]) in (ArgKind.direct, ArgKind.func)]
    R = len(recs)

    # 帰納法の仮定の型（r 個目。k 個の引数と r 個の仮定の内側で書く）
    def ihType(r: int, p: int) -> Term:
        a = args[p] if p < len(args) else Sort(0)
        bs, _ = unpi(shift(max(0, k - p) + r, 0, a))
        n = len(bs)
        return piAll(bs, App(Var(i + k + r + n), ap(Var(max(0, k - 1 - p) + r + n), vars_(n))))

    ihs = [ihType(r, getD(recs, r, 0)) for r in range(R)]
    result = App(Var(i + k + R), ap(Const(c, 0), vars_(k + R)[:k]))
    return piAll(args, piAll(ihs, result))


def ctorsOf(env: Env, I: str) -> list[str]:
    d = env_get(env, I)
    if d is not None and isinstance(d.kind, Ind):
        return list(d.kind.ctors)
    return []


def ctorType(env: Env, c: str) -> Term:
    d = env_get(env, c)
    return d.type if d is not None else Sort(0)


def recType(env: Env, I: str, w: int) -> Term:
    cs = ctorsOf(env, I)
    n = len(cs)
    minors = []
    for i in range(n):
        c = getD(cs, i, "")
        minors.append(minorType(I, c, ctorType(env, c), i))
    return Pi(Pi(Const(I, 0), Sort(w)),
              piAll(minors, Pi(Const(I, 0), App(Var(n + 1), Var(0)))))


# ## 6. ι 簡約
#
# `I.rec motive minor_0 … minor_{n-1} (c_i a1 … ak)` を
# `minor_i a1 … ak (帰納法の仮定 …)` に置き換える。帰納法の仮定は再帰子をもう一度呼んだもの。


def instArgs(t: Term, as_: list[Term]) -> Term:
    """構成子の i 番目の引数の型に、実際の引数 a_0 … a_{i-1} を入れる"""
    for j in reversed(range(len(as_))):
        t = inst(t, shift(j, 0, getD(as_, j, Sort(0))))
    return t


def iotaStep(env: Env, I: str, w: int, args: list[Term], major: Term) -> Term | None:
    cs = ctorsOf(env, I)
    n = len(cs)
    motive = getD(args, 0, Sort(0))
    minors = args[1:][:n]
    match spine(major):
        case (Const(c, _), cargs):
            d = env_get(env, c)
            match d:
                case Decl(_, Ctor(I2, i), cty, _):
                    if I2 != I:
                        return None
                    atys, _ = unpi(cty)
                    if len(cargs) != len(atys):
                        return None
                    minor = getD(minors, i, Sort(0))

                    def recApp(shiftBy: int, x: Term) -> Term:
                        return ap(Const(I + ".rec", w), [shift(shiftBy, 0, t) for t in [motive, *minors]] + [x])

                    ihs = []
                    for p in range(len(atys)):
                        a = getD(atys, p, Sort(0))
                        x = getD(cargs, p, Sort(0))
                        match classify(I, a):
                            case ArgKind.direct:
                                ihs.append(recApp(0, x))
                            case ArgKind.func:
                                bs, _ = unpi(instArgs(a, cargs[:p]))
                                k = len(bs)
                                ihs.append(lamAll(bs, recApp(k, ap(shift(k, 0, x), vars_(k)))))
                            case _:
                                pass
                    return ap(minor, cargs + ihs)
                case _:
                    return None
        case _:
            return None


# ## 7. 計算


def recInfo(env: Env, t: Term) -> tuple[str, int] | None:
    match t:
        case Const(n, w):
            d = env_get(env, n)
            if d is not None and isinstance(d.kind, Recur):
                return d.kind.ind, w
            return None
        case _:
            return None


def whnf(env: Env, fuel: int, t: Term) -> Term:
    if fuel == 0:
        return t
    f1 = fuel - 1
    match t:
        case App(f, x):
            match whnf(env, f1, f):
                case Lam(_, b):
                    return whnf(env, f1, inst(b, x))
                case f2:
                    t2 = App(f2, x)
                    h, args = spine(t2)
                    info = recInfo(env, h)
                    if info is None:
                        return t2
                    I, w = info
                    if len(args) != len(ctorsOf(env, I)) + 2:
                        return t2
                    r = iotaStep(env, I, w, args, whnf(env, f1, x))
                    if r is None:
                        return t2
                    return whnf(env, f1, r)
        case Const(n, u):
            d = env_get(env, n)
            if d is not None and d.kind == Kind.defn and d.value is not None:
                return whnf(env, f1, d.value)
            return Const(n, u)
        case _:
            return t


def sortOfSort(m: Mutant, u: int) -> int:
    return 0 if m == propInProp and u == 0 else u + 1


def piSort(m: Mutant, u: int, v: int) -> int:
    return max(u, v) if m == predicativeProp else imax(u, v)


class TypeCheckError(Exception):
    pass


def asSortW(env: Env, fuel: int, t: Term) -> int:
    match whnf(env, fuel, t):
        case Sort(u):
            return u
        case _:
            raise TypeCheckError("型でないもの")


# ## 8. 検査せずに型だけを求める（inferOnly）
#
# 証明の無関係性では「この項の型は Prop か」を、等しさを比べている途中で知る必要がある。
# 引数の型を確かめずに型だけを求めれば、isDefEq を呼ばずに済む（Lean のカーネルの infer_type にも
# 「検査しない」形がある）。


def inferOnly(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term) -> Term:
    match t:
        case Var(i):
            if i < len(ctx):
                return shift(i + 1, 0, ctx[i])
            raise TypeCheckError("束縛されていない変数")
        case Sort(u):
            return Sort(sortOfSort(m, u))
        case Pi(a, b):
            u = asSortW(env, fuel, inferOnly(m, env, fuel, ctx, a))
            v = asSortW(env, fuel, inferOnly(m, env, fuel, [a, *ctx], b))
            return Sort(piSort(m, u, v))
        case Lam(a, b):
            tb = inferOnly(m, env, fuel, [a, *ctx], b)
            return Pi(a, tb)
        case App(f, x):
            tf = inferOnly(m, env, fuel, ctx, f)
            match whnf(env, fuel, tf):
                case Pi(_, b):
                    return inst(b, x)
                case _:
                    raise TypeCheckError("関数でないものに適用した")
        case Const(n, w):
            d = env_get(env, n)
            if d is not None and isinstance(d.kind, Recur):
                return recType(env, d.kind.ind, w)
            if d is not None:
                return d.type
            raise TypeCheckError(f"知らない名前 {n}")
    raise AssertionError(t)


def proofType(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term) -> Term | None:
    """t が証明なら（型の型が Prop なら）、その型を返す"""
    try:
        ty = inferOnly(m, env, fuel, ctx, t)
    except TypeCheckError:
        return None
    if m == proofIrrelAll:
        return ty
    try:
        s = inferOnly(m, env, fuel, ctx, ty)
    except TypeCheckError:
        return None
    match whnf(env, fuel, s):
        case Sort(0):
            return ty
        case _:
            return None


# ## 9. 等しさ（文脈と、証明の無関係性が増えた）


def isDefEq(m: Mutant, env: Env, fuel: int, ctx: list[Term], s: Term, t: Term) -> bool:
    if fuel == 0:
        return False
    if s == t:
        return True
    f = fuel - 1
    if m == noProofIrrel:
        irrel = False
    else:
        match proofType(m, env, f, ctx, s), proofType(m, env, f, ctx, t):
            case ts, tt if ts is not None and tt is not None:
                irrel = isDefEq(m, env, f, ctx, ts, tt)
            case _:
                irrel = False
    if irrel:
        return True
    match whnf(env, f, s), whnf(env, f, t):
        case Var(i), Var(j):
            return i == j
        case Sort(u), Sort(v):
            return u == v
        case Const(a, u), Const(b, v):
            return a == b and u == v
        case Pi(a, b), Pi(a2, b2):
            return isDefEq(m, env, f, ctx, a, a2) and isDefEq(m, env, f, [a, *ctx], b, b2)
        case Lam(a, b), Lam(a2, b2):
            return isDefEq(m, env, f, ctx, a, a2) and isDefEq(m, env, f, [a, *ctx], b, b2)
        case App(g, x), App(g2, x2):
            return isDefEq(m, env, f, ctx, g, g2) and isDefEq(m, env, f, ctx, x, x2)
        case _:
            return False


# ## 10. どこへ除去できるか
#
# Prop に置いた帰納型の再帰子は、動機が Prop（Sort 0）のときだけ使える。
# 例外は部分単一（subsingleton）の型: 構成子が無いか、構成子が 1 つで引数が全部証明のもの。


def univOf(env: Env, I: str) -> int:
    d = env_get(env, I)
    if d is None:
        return 0
    match d.type:
        case Sort(u):
            return u
        case _:
            return 0


def argsAllProp(m: Mutant, env: Env, fuel: int, ctx: list[Term], as_: list[Term]) -> bool:
    if not as_:
        return True
    a, rest = as_[0], as_[1:]
    try:
        s = inferOnly(m, env, fuel, ctx, a)
    except TypeCheckError:
        isProp = False
    else:
        match whnf(env, fuel, s):
            case Sort(0):
                isProp = True
            case _:
                isProp = False
    return isProp and argsAllProp(m, env, fuel, [a, *ctx], rest)


def subsingleton(m: Mutant, env: Env, fuel: int, I: str) -> bool:
    match ctorsOf(env, I):
        case []:
            return True
        case [c]:
            return argsAllProp(m, env, fuel, [], unpi(ctorType(env, c))[0])
        case _:
            return False


def elimAllowed(m: Mutant, env: Env, fuel: int, I: str, w: int) -> bool:
    if w == 0 or univOf(env, I) != 0 or m == largeElimAll:
        return True
    elif m == largeElimNone:
        return False
    else:
        return subsingleton(m, env, fuel, I)


# ## 11. 型検査


def infer(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term) -> Term:
    match t:
        case Var(i):
            if i < len(ctx):
                return shift(i + 1, 0, ctx[i])
            raise TypeCheckError("束縛されていない変数")
        case Sort(u):
            return Sort(sortOfSort(m, u))
        case Pi(a, b):
            u = asSortW(env, fuel, infer(m, env, fuel, ctx, a))
            v = asSortW(env, fuel, infer(m, env, fuel, [a, *ctx], b))
            return Sort(piSort(m, u, v))
        case Lam(a, b):
            asSortW(env, fuel, infer(m, env, fuel, ctx, a))
            tb = infer(m, env, fuel, [a, *ctx], b)
            return Pi(a, tb)
        case App(f, x):
            tf = infer(m, env, fuel, ctx, f)
            tx = infer(m, env, fuel, ctx, x)
            match whnf(env, fuel, tf):
                case Pi(a, b):
                    if isDefEq(m, env, fuel, ctx, a, tx):
                        return inst(b, x)
                    raise TypeCheckError("引数の型が合わない")
                case _:
                    raise TypeCheckError("関数でないものに適用した")
        case Const(n, w):
            d = env_get(env, n)
            if d is not None and isinstance(d.kind, Recur):
                I = d.kind.ind
                if elimAllowed(m, env, fuel, I, w):
                    return recType(env, I, w)
                raise TypeCheckError(f"{I} は Prop なので Sort {w} へは除去できない")
            if d is not None:
                return d.type
            raise TypeCheckError(f"知らない名前 {n}")
    raise AssertionError(t)


# ## 12. 宣言を足す（step4 と同じ。宇宙の検査は imax で自然に Prop を許す）

fuel = 1000


def addDecl(m: Mutant, env: Env, d: Decl) -> Env:
    if env_get(env, d.name) is not None:
        raise TypeCheckError(f"{d.name} はもうある")
    asSortW(env, fuel, infer(m, env, fuel, [], d.type))
    match d.kind, d.value:
        case Kind.ax, None:
            pass
        case _, v if v is not None:
            tv = infer(m, env, fuel, [], v)
            if not isDefEq(m, env, fuel, [], tv, d.type):
                raise TypeCheckError(f"{d.name} の値の型が合わない")
        case _:
            raise TypeCheckError("宣言の形がおかしい")
    return [d, *env]


def addInd(m: Mutant, env: Env, i: IndDecl) -> Env:
    names = [i.name, i.name + ".rec", *(c for c, _ in i.ctors)]
    for n in names:
        if env_get(env, n) is not None:
            raise TypeCheckError(f"{n} はもうある")
    indDecl = Decl(i.name, Ind(tuple(c for c, _ in i.ctors)), Sort(i.univ), None)
    env1 = [indDecl, *env]
    for c, cty in i.ctors:
        args, r = unpi(cty)
        if not isConst(i.name, r):
            raise TypeCheckError(f"{c} の結果が {i.name} でない")
        u = asSortW(env1, fuel, infer(m, env1, fuel, [], cty))
        if u != i.univ:
            raise TypeCheckError(f"{c} の引数が Sort {i.univ} に収まらない")
        if any(classify(i.name, a) == ArgKind.bad for a in args):
            raise TypeCheckError(f"{c} の引数に {i.name} が正でない位置に出る")
    ctorDecls = []
    for j in range(len(i.ctors)):
        c, cty = getD(i.ctors, j, ("", Sort(0)))
        ctorDecls.append(Decl(c, Ctor(i.name, j), cty, None))
    recDecl = Decl(i.name + ".rec", Recur(i.name), Sort(0), None)
    return [recDecl, *reversed(ctorDecls), *env1]


def addItem(m: Mutant, env: Env, it: Item) -> Env:
    match it:
        case Decl():
            return addDecl(m, env, it)
        case IndDecl():
            return addInd(m, env, it)
    raise AssertionError(it)


def runProgram(m: Mutant, items: list[Item]) -> Env | None:
    """宣言を順に足す。どこかで拒まれたら None（Lean では .error）"""
    env: Env = []
    try:
        for it in items:
            env = addItem(m, env, it)
    except TypeCheckError:
        return None
    return env


# ## 13. テストに使う宣言

P0 = Sort(0)  # Prop
T0 = Sort(1)  # Type 0
T1 = Sort(2)  # Type 1


def arr(a: Term, b: Term) -> Term:
    return Pi(a, shift(1, 0, b))


def c(n: str) -> Term:
    return Const(n, 0)


N = c("Nat")


def mkDef(n: str, ty: Term, v: Term) -> Item:
    return Decl(n, Kind.defn, ty, v)


def mkThm(n: str, ty: Term, v: Term) -> Item:
    return Decl(n, Kind.thm, ty, v)


def mkInd(n: str, u: int, cs: list[tuple[str, Term]]) -> Item:
    return IndDecl(n, u, cs)


def nat(k: int) -> Term:
    return c("zero") if k == 0 else App(c("succ"), nat(k - 1))


prelude: list[Item] = [
    mkInd("Nat", 1, [("zero", N), ("succ", arr(N, N))]),
    mkInd("Unit", 1, [("star", c("Unit"))]),
    mkInd("Empty", 1, []),
    mkInd("TrueP", 0, [("intro", c("TrueP"))]),
    mkInd("FalseP", 0, []),
    # LEq A a b := Π (P : A → Prop), P a → P b 。Prop に入る（非可述性）
    mkDef("LEq", Pi(T0, arr(Var(0), arr(Var(0), P0))),
          Lam(T0, Lam(Var(0), Lam(Var(1),
              Pi(arr(Var(2), P0), arr(App(Var(0), Var(2)), App(Var(0), Var(1)))))))),
    mkDef("add", arr(N, arr(N, N)),
          Lam(N, Lam(N, ap(Const("Nat.rec", 1),
              [Lam(N, N), Var(1), Lam(N, Lam(N, App(c("succ"), Var(0)))), Var(0)])))),
]


def leq(a: Term, x: Term, y: Term) -> Term:
    return ap(c("LEq"), [a, x, y])


def byCompute(a: Term, x: Term) -> Term:
    return Lam(arr(a, P0), Lam(App(Var(0), x), Var(0)))


# Π (A : Type 0) (a : A), LEq A a a
reflItem: Item = mkThm(
    "refl", Pi(T0, Pi(Var(0), leq(Var(1), Var(0), Var(0)))),
    Lam(T0, Lam(Var(0), Lam(arr(Var(1), P0), Lam(App(Var(0), Var(1)), Var(0))))))

positives: list[tuple[str, list[Item]]] = [
    ("Π の非可述性", prelude + [
        mkDef("idProp", P0, Pi(P0, arr(Var(0), Var(0))))]),
    ("2 + 2 = 4 を計算で", prelude + [
        mkThm("two_add_two", leq(N, ap(c("add"), [nat(2), nat(2)]), nat(4)),
              byCompute(N, ap(c("add"), [nat(2), nat(2)])))]),
    # λ A a b h, h (λ x, LEq A x a) (refl A a) 。動機が Prop を返すので、非可述性で書ける
    ("等しさの対称律", prelude + [reflItem,
        mkThm("symm",
              Pi(T0, Pi(Var(0), Pi(Var(1),
                  arr(leq(Var(2), Var(1), Var(0)), leq(Var(2), Var(0), Var(1)))))),
              Lam(T0, Lam(Var(0), Lam(Var(1), Lam(leq(Var(2), Var(1), Var(0)),
                  ap(Var(0), [Lam(Var(3), leq(Var(4), Var(0), Var(3))), ap(c("refl"), [Var(3), Var(2)])]))))))]),
    # λ P h1 h2 Q q, q : Q h1 → Q h2 。h1 と h2 は同じ命題の証明なので等しい
    ("証明の無関係性", prelude + [
        mkThm("irrel",
              Pi(P0, Pi(Var(0), Pi(Var(1), Pi(arr(Var(2), P0),
                  arr(App(Var(0), Var(2)), App(Var(0), Var(1))))))),
              Lam(P0, Lam(Var(0), Lam(Var(1), Lam(arr(Var(2), P0),
                  Lam(App(Var(0), Var(2)), Var(0)))))))]),
    # 構成子 1 つで引数の無い Prop の型は、Type へも除去できる
    ("部分単一の型からの大きな除去", prelude + [
        mkDef("toNat", arr(c("TrueP"), N),
              Lam(c("TrueP"), ap(Const("TrueP.rec", 1), [Lam(c("TrueP"), N), nat(0), Var(0)])))]),
    ("偽からは何でも", prelude + [
        mkDef("exfalso", Pi(T0, arr(c("FalseP"), Var(0))),
              Lam(T0, Lam(c("FalseP"), ap(Const("FalseP.rec", 1), [Lam(c("FalseP"), Var(2)), Var(0)]))))]),
    # IsZero n := Nat.rec (λ _, Prop) TrueP (λ k ih, FalseP) n
    ("0 ≠ 1", prelude + [
        mkDef("IsZero", arr(N, P0),
              Lam(N, ap(Const("Nat.rec", 1), [Lam(N, P0), c("TrueP"), Lam(N, Lam(P0, c("FalseP"))), Var(0)]))),
        mkThm("zero_ne_one", arr(leq(N, nat(0), nat(1)), c("FalseP")),
              Lam(leq(N, nat(0), nat(1)), ap(Var(0), [c("IsZero"), c("intro")])))]),
]

negatives: list[tuple[str, list[Item]]] = [
    # Prop に置いた Bool。t と f は証明の無関係性で等しい。そこから Type へ除去できると矛盾する
    ("Prop の Bool から矛盾", prelude + [
        mkInd("PBool", 0, [("t", c("PBool")), ("f", c("PBool"))]),
        mkDef("T", arr(c("PBool"), T0),
              Lam(c("PBool"), ap(Const("PBool.rec", 2), [Lam(c("PBool"), T0), c("Unit"), c("Empty"), Var(0)]))),
        # LEqT A a b := Π (P : A → Type 0), P a → P b
        mkDef("LEqT", Pi(P0, arr(Var(0), arr(Var(0), T1))),
              Lam(P0, Lam(Var(0), Lam(Var(1),
                  Pi(arr(Var(2), T0), arr(App(Var(0), Var(2)), App(Var(0), Var(1)))))))),
        mkDef("e", ap(c("LEqT"), [c("PBool"), c("t"), c("f")]),
              Lam(arr(c("PBool"), T0), Lam(App(Var(0), c("t")), Var(0)))),
        mkThm("boom", c("Empty"), ap(c("e"), [c("T"), c("star")]))]),
    ("Nat に証明の無関係性", prelude + [
        mkThm("bad", leq(N, nat(0), nat(1)), byCompute(N, nat(0)))]),
    ("Prop : Prop", prelude + [
        mkDef("pp", P0, P0)]),
]


def posFailures(m: Mutant) -> list[str]:
    return [n for n, items in positives if runProgram(m, items) is None]


def negFailures(m: Mutant) -> list[str]:
    return [n for n, items in negatives if runProgram(m, items) is not None]


allMutants = [correct, predicativeProp, noProofIrrel, proofIrrelAll, largeElimAll, largeElimNone, propInProp]


def showList(l: list[str]) -> str:
    return "-" if not l else ", ".join(l)


def main() -> None:
    for m in allMutants:
        print(f"MiniLean.Props.Mutant.{m.name}")
        print(f"  合格させるテストで落ちた: {showList(posFailures(m))}")
        print(f"  落とさせるテストで通った: {showList(negFailures(m))}")

    # ## 14. Lean の theorem に当たるもの
    assert posFailures(correct) == [] and negFailures(correct) == []
    # Prop の Bool からの大きな除去を許すと、公理なしで Empty の要素が作れてしまう
    assert negFailures(largeElimAll) == ["Prop の Bool から矛盾"]


if __name__ == "__main__":
    main()
