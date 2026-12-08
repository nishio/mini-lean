"""
Lean のサブセットを自作する、の step7: 本物の Lean の宣言を読む（2026-12-09）。Export.lean を Python で書き写したもの。
実行: python3 export.py [書き出しのファイル]
  書き出しのファイルを渡さないと、同じディレクトリの prelude.ndjson を読む。作り方:
  leanexport Init.Prelude > prelude.ndjson （Lean 4.36.0 の toolchain に入っている）
解説: https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step7_%E6%9C%AC%E7%89%A9%E3%81%AE_Lean_%E3%81%AE%E5%AE%A3%E8%A8%80%E3%82%92%E8%AA%AD%E3%82%80

1〜12 節は props.py（step5）のカーネルをそのまま写した。新しいのは 13 節から後
  13. 書き出し（lean4export 3.1.0 の形、1 行 1 JSON）を読み、連載の項に直す。直せない形は理由を付けて数える
  14. 依存の順に検査する。使う定数が通っていなければ、その宣言も通らない
  15. テスト（export-fixtures/ の小さな書き出し）と、読み込みを壊した版（変異）
  16. Init.Prelude を何割通せるか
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


# ## 13. 書き出しを読む
#
# lean4export の書き出しは 1 行 1 JSON。名前・宇宙・式は表になっていて、番号（in・il・ie）で互いを指す。
# 名前の 0 番は空の名前、宇宙の 0 番は zero。式は、それを使う式より前に出る。
# 連載の項に直せない形は、項の代わりに理由（文字列）を表に入れる。

import json
import pathlib


class Reader(Enum):
    correct = auto()
    bvarPlusOne = auto()       # 束縛の番号を 1 つずらして読む
    levelParamAsZero = auto()  # 宇宙変数を拒まず 0 と読む


# 落ちた理由。並びは、step8 以降で扱う順
REASONS = ["宇宙変数", "型の引数", "添字", "入れ子", "相互", "let", "射影", "数の値", "文字列の値", "商型", "opaque"]

Read = Term | str  # 項か、直せない理由


@dataclass
class Tables:
    names: dict[int, str]
    levels: dict[int, int | str]  # 宇宙の数か、直せない理由
    exprs: dict[int, Read]


def readName(t: Tables, o: dict) -> str:
    if "str" in o:
        pre, s = o["str"]["pre"], o["str"]["str"]
    else:
        pre, s = o["num"]["pre"], str(o["num"]["i"])
    p = t.names[pre]
    return p + "." + s if p else s


def readLevel(r: Reader, t: Tables, o: dict) -> int | str:
    if "succ" in o:
        u = t.levels[o["succ"]]
        return u if isinstance(u, str) else u + 1
    if "max" in o or "imax" in o:
        a, b = (t.levels[i] for i in o.get("max", o.get("imax")))
        if isinstance(a, str):
            return a
        if isinstance(b, str):
            return b
        return max(a, b) if "max" in o else imax(a, b)
    if "param" in o:
        return 0 if r == Reader.levelParamAsZero else "宇宙変数"
    raise ValueError(o)


def firstReason(xs: list) -> str | None:
    for x in xs:
        if isinstance(x, str):
            return x
    return None


def readExpr(r: Reader, t: Tables, o: dict) -> Read:
    e = t.exprs
    if "bvar" in o:
        return Var(o["bvar"] + 1 if r == Reader.bvarPlusOne else o["bvar"])
    if "sort" in o:
        u = t.levels[o["sort"]]
        return u if isinstance(u, str) else Sort(u)
    if "const" in o:
        us = [t.levels[i] for i in o["const"]["us"]]
        bad = firstReason(us)
        if bad is not None:
            return bad
        if len(us) > 1:
            return "宇宙変数"  # 連載の定数は宇宙を 1 つ（再帰子の動機の宇宙）しか持てない
        return Const(t.names[o["const"]["name"]], us[0] if us else 0)
    if "app" in o:
        f, x = e[o["app"]["fn"]], e[o["app"]["arg"]]
        return firstReason([f, x]) or App(f, x)
    if "lam" in o or "forallE" in o:
        v = o.get("lam", o.get("forallE"))
        a, b = e[v["type"]], e[v["body"]]
        bad = firstReason([a, b])
        if bad is not None:
            return bad
        return Lam(a, b) if "lam" in o else Pi(a, b)
    if "letE" in o:
        return "let"
    if "proj" in o:
        return "射影"
    if "natVal" in o:
        return "数の値"
    if "strVal" in o:
        return "文字列の値"
    raise ValueError(o)


# ## 14. 依存の順に検査する
#
# 宣言ごとに、まず自分の形（宇宙変数、型の引数…）を見る。次に、使う定数がどれも通っているかを見る。
# どちらも良ければ、step5 のカーネルに足す。落ちた宣言には、元の理由（root）を付けて残す。
# 依存先が落ちた宣言の root は、その依存先の root。


@dataclass
class Result:
    kind: str            # 帰納型・定義・定理・opaque・公理・商型
    name: str
    own: str | None      # 自分の形で落ちた理由
    dep: str | None      # 落ちた依存先
    root: str | None     # 落ちた元の理由。通れば None、カーネルが拒めば "カーネル"
    msg: str = ""


@dataclass
class State:
    tables: Tables
    env: Env
    status: dict[str, Result]
    results: list[Result]


def constsOf(t: Term, out: list[str], seen: set[str]) -> None:
    stack = [t]
    while stack:
        x = stack.pop()
        match x:
            case Const(n, _):
                if n not in seen:
                    seen.add(n)
                    out.append(n)
            case Pi(a, b) | Lam(a, b):
                stack += [b, a]
            case App(f, y):
                stack += [y, f]
            case _:
                pass


def settle(st: State, kind: str, names: list[str], own: str | None, terms: list[Read], mkItem) -> None:
    if own is None:
        own = firstReason(terms)
    if own is not None:
        res = Result(kind, names[0], own, None, own)
    else:
        deps: list[str] = []
        seen = set(names)
        for x in terms:
            constsOf(x, deps, seen)
        failed = [d for d in deps if d in st.status and st.status[d].root is not None]
        if failed:
            res = Result(kind, names[0], None, failed[0], st.status[failed[0]].root)
        else:
            try:
                st.env = addItem(correct, st.env, mkItem())
                res = Result(kind, names[0], None, None, None)
            except TypeCheckError as ex:
                res = Result(kind, names[0], None, None, "カーネル", str(ex))
    for n in names:
        st.status[n] = res
    st.results.append(res)


def readDecl(r: Reader, st: State, o: dict) -> None:
    t = st.tables
    e = t.exprs
    for key, kind, k in [("def", "定義", Kind.defn), ("thm", "定理", Kind.thm), ("axiom", "公理", Kind.ax)]:
        if key in o:
            v = o[key]
            name = t.names[v["name"]]
            own = "宇宙変数" if v["levelParams"] and r != Reader.levelParamAsZero else None
            ty = e[v["type"]]
            val = e[v["value"]] if "value" in v else None
            terms = [ty] if val is None else [ty, val]
            settle(st, kind, [name], own, terms, lambda: Decl(name, k, ty, val))
            return
    if "opaque" in o:
        settle(st, "opaque", [t.names[o["opaque"]["name"]]], "opaque", [], None)
        return
    if "quot" in o:
        settle(st, "商型", [t.names[o["quot"]["name"]]], "商型", [], None)
        return
    if "inductive" in o:
        v = o["inductive"]
        ty0 = v["types"][0]
        I = t.names[ty0["name"]]
        names = [t.names[x["name"]] for x in v["types"]] + [t.names[c["name"]] for c in v["ctors"]] + \
                [t.names[x["name"]] for x in v["recs"]]
        own = None
        if len(v["types"]) > 1:
            own = "相互"
        elif ty0["levelParams"] and r != Reader.levelParamAsZero:
            own = "宇宙変数"
        elif ty0["numParams"] > 0:
            own = "型の引数"
        elif ty0["numIndices"] > 0:
            own = "添字"
        elif ty0["numNested"] > 0:
            own = "入れ子"
        ity = e[ty0["type"]]
        ctors = [(t.names[c["name"]], e[c["type"]]) for c in v["ctors"]]
        terms = [ity] + [cty for _, cty in ctors]
        if own is None and firstReason(terms) is None and not isinstance(ity, Sort):
            own = "型の形"
        settle(st, "帰納型", names, own, terms, lambda: IndDecl(I, ity.u, ctors))
        return
    raise ValueError(o)


def readExport(r: Reader, lines: list[str]) -> State:
    st = State(Tables({0: ""}, {0: 0}, {}), [], {}, [])
    t = st.tables
    for line in lines:
        o = json.loads(line)
        if "in" in o:
            t.names[o["in"]] = readName(t, o)
        elif "il" in o:
            t.levels[o["il"]] = readLevel(r, t, o)
        elif "ie" in o:
            t.exprs[o["ie"]] = readExpr(r, t, o)
        elif "meta" in o:
            pass
        else:
            readDecl(r, st, o)
    return st


def passed(st: State, n: str) -> bool:
    return n in st.status and st.status[n].root is None


# ## 15. テストと、読み込みを壊した版

here = pathlib.Path(__file__).resolve().parent


def fixture(name: str) -> list[str]:
    return (here / "export-fixtures" / name).read_text().splitlines()


positives = [
    ("自分で書いた定義と定理", "fx.ndjson", ["Nat", "fst", "snd", "LEqN", "snd_eq"]),
]

negatives = [
    ("snd の値を fst にすり替えた", "fx-swap.ndjson", "snd_eq"),
    ("定理を、使う定義より前に置いた", "fx-order.ndjson", "snd_eq"),
    ("Nat.succ を正でない型にした", "fx-neg.ndjson", "Nat"),
    ("宇宙変数を使う定義", "fx-univ.ndjson", "myid"),
]


def posFailures(r: Reader) -> list[str]:
    out = []
    for n, f, names in positives:
        st = readExport(r, fixture(f))
        if not all(passed(st, x) for x in names):
            out.append(n)
    return out


def negFailures(r: Reader) -> list[str]:
    out = []
    for n, f, x in negatives:
        if passed(readExport(r, fixture(f)), x):
            out.append(n)
    return out


def describe(st: State, n: str) -> str:
    x = st.status[n]
    if x.root is None:
        return "通った"
    if x.own is not None:
        return f"自分の形（{x.own}）で落ちた"
    if x.dep is not None:
        return f"依存先 {x.dep} が落ちた"
    return f"カーネルが拒んだ（{x.msg}）"


def showList(l: list[str]) -> str:
    return ", ".join(l) if l else "-"


# ## 16. Init.Prelude を何割通せるか

KINDS = ["帰納型", "定義", "定理", "opaque", "公理", "商型"]


def report(st: State) -> list[str]:
    rs = st.results
    ok = [x for x in rs if x.root is None]
    out = [f"宣言 {len(rs)} 個のうち、通ったもの {len(ok)} 個"]
    for k in KINDS:
        all_k = [x for x in rs if x.kind == k]
        ok_k = [x.name for x in all_k if x.root is None]
        out.append(f"  {k} {len(all_k)} 個のうち {len(ok_k)}: {showList(ok_k)}")
    out.append("自分の形で落ちたもの（理由ごと）")
    for why in REASONS + ["型の形"]:
        n = len([x for x in rs if x.own == why])
        if n:
            out.append(f"  {why} {n}")
    out.append("依存先が落ちて落ちたもの（元の理由ごと）")
    for why in REASONS + ["型の形", "カーネル"]:
        n = len([x for x in rs if x.dep is not None and x.root == why])
        if n:
            out.append(f"  {why} {n}")
    kern = [x for x in rs if x.root == "カーネル" and x.dep is None]
    out.append(f"カーネルが拒んだもの {len(kern)}")
    for x in kern:
        out.append(f"  {x.name}: {x.msg}")
    return out


def main() -> None:
    path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else here / "prelude.ndjson"
    prelude = path.read_text().splitlines()
    for r in Reader:
        print(r.name)
        print(f"  合格させるテストで落ちた: {showList(posFailures(r))}")
        print(f"  落とさせるテストで通った: {showList(negFailures(r))}")
        st = readExport(r, prelude)
        print(f"  Init.Prelude で通った宣言: {len([x for x in st.results if x.root is None])}")
    print("観察")
    observations = [
        ("正しい読み込みで、落とさせるテストの書き出し", Reader.correct,
         [("fx-swap.ndjson", "snd_eq"), ("fx-order.ndjson", "snd_eq"), ("fx-neg.ndjson", "Nat"),
          ("fx-univ.ndjson", "myid"), ("fx-univ.ndjson", "useId")]),
        ("Nat を Prop に置き、snd を fst にすり替えた書き出し", Reader.correct,
         [("fx-prop.ndjson", "Nat"), ("fx-prop.ndjson", "snd"), ("fx-prop.ndjson", "snd_eq")]),
        ("番号を 1 つずらして読む", Reader.bvarPlusOne,
         [("fx.ndjson", n) for n in ["Nat", "fst", "snd", "LEqN", "snd_eq"]]),
        ("宇宙変数を 0 と読む", Reader.levelParamAsZero,
         [("fx-univ.ndjson", "myid"), ("fx-univ.ndjson", "useId")]),
    ]
    for title, r, cases in observations:
        print(f"  {title}")
        for f, n in cases:
            print(f"    {f} の {n}: {describe(readExport(r, fixture(f)), n)}")
    print(f"Init.Prelude（{path.name}、{len(prelude)} 行）を正しい読み込みで")
    for line in report(readExport(Reader.correct, prelude)):
        print(line)


if __name__ == "__main__":
    main()
