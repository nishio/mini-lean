"""
Surface.lean を Python で書き写したもの（2026-12-07）。節の番号・名前・テストの順を Lean にそろえた。
実行: python3 surface.py
出力は Lean の #eval と同じになるはず。
1〜13 節は props.py と同じ（13 節はテストを除いた基本の宣言だけ）。14〜22 節が step6 の表面の言語。

Lean との違い
  - Except の代わりに例外（TypeCheckError）を投げる。字句・構文の解析の誤りも同じ例外にした。
    runSurface は通れば状態（St）を返し、拒まれれば TypeCheckError を投げる。accepted はそれを受ける
  - StateT St (Except String) の状態は、書き換えられる St を関数に渡して表した。
    リスト（env・implicits・mvars）はその場で書き換えず、いつも新しいリストに差し替える。
    そのため、Lean の `let st ← get` は浅い写し（snapshot）、`set st` は写しを書き戻す（restore）で同じになる。
    Lean では例外が出ると状態ごと捨てられる。Python で例外の後に St が残っても、誰も読まないので同じ
  - `return (← unify a) && (← unify b)` は、Lean では 2 つの unify を両方走らせてから && を取る
    （入れ子の ← は文の前に持ち上がる）。unify は穴を埋めるので、Python でも両方を先に呼んでから and を取った
  - mvars と implicits は新しいものが先頭。List.lookup は lookup で、先頭から最初に合うものを返す
  - Mutant（カーネル）と EMutant（エラボレータ）は、Lean ではどちらも correct を持ち、型で見分ける。
    Python ではカーネルの correct は props.py と同じ大域の名前、エラボレータの方は EMutant.correct と書く
  - 構文の木の構成子は、カーネルの項（Pi・Lam・App）と名前がぶつかるので S を付けた（SIdent・SPi など）。
    Body は BTerm・BTactics・BNone、Tok は Id・Sym
  - String.toNat? は「空でなく、全部 ASCII の数字」として写した（ここに来る名前は ? の後が数字だけ）
  - Char.isAlphanum は ASCII だけを見るので、Python でも ASCII に限った
  - 最後の 2 つの #eval（エラボレータが作った項を見る）は、ind.py の 12 節と同じ Lean の repr・Std.Format の
    書き写しで出す（23 節）。構成子の前置きは MiniLean.Surface.Term.、Option は `some ` ++ reprArg の形
  - 燃料は Lean と同じ所に渡した（出力を突き合わせるため）
  - 証明の無関係性で isDefEq が入れ子になるので、props.py と同じく sys.setrecursionlimit で上げた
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


# ## 13. 基本の宣言（step5 と同じ）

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


# ## 14. 表面の構文


@dataclass(frozen=True)
class SIdent:
    n: str


@dataclass(frozen=True)
class SExplicit:
    n: str  # @f: 暗黙の引数を入れない


@dataclass(frozen=True)
class SHole:
    pass  # _


@dataclass(frozen=True)
class SProp:
    pass


@dataclass(frozen=True)
class SType:
    pass  # Type（= Type 0）


@dataclass(frozen=True)
class SPi:
    x: str
    implicit: bool
    a: Syn
    b: Syn


@dataclass(frozen=True)
class SLam:
    x: str
    a: Syn
    b: Syn


@dataclass(frozen=True)
class SApp:
    f: Syn
    x: Syn


Syn = SIdent | SExplicit | SHole | SProp | SType | SPi | SLam | SApp


@dataclass(frozen=True)
class Intro:
    x: str


@dataclass(frozen=True)
class Exact:
    s: Syn


@dataclass(frozen=True)
class Apply:
    s: Syn


Tac = Intro | Exact | Apply


@dataclass(frozen=True)
class BTerm:
    s: Syn


@dataclass(frozen=True)
class BTactics:
    ts: list[Tac]


@dataclass(frozen=True)
class BNone:
    pass


Body = BTerm | BTactics | BNone


@dataclass(frozen=True)
class SDecl:
    kind: Kind
    name: str
    type: Syn
    body: Body


# ## 15. 字句と構文の解析


@dataclass(frozen=True)
class Id:
    s: str


@dataclass(frozen=True)
class Sym:
    s: str


Tok = Id | Sym


def isIdChar(ch: str) -> bool:
    return (ch.isascii() and ch.isalnum()) or ch == "_" or ch == "." or ch == "'"


def tokenize(cs: list[str]) -> list[Tok]:
    match cs:
        case []:
            return []
        case [ch, *rest]:
            if ch == " " or ch == "\n":
                return tokenize(rest)
            elif ch == ":":
                match rest:
                    case ["=", *r]:
                        return [Sym(":="), *tokenize(r)]
                    case _:
                        return [Sym(":"), *tokenize(rest)]
            elif ch == "=":
                match rest:
                    case [">", *r]:
                        return [Sym("=>"), *tokenize(r)]
                    case _:
                        return [Sym("="), *tokenize(rest)]
            elif ch == "-":
                match rest:
                    case [">", *r]:
                        return [Sym("→"), *tokenize(r)]
                    case _:
                        return [Sym("-"), *tokenize(rest)]
            elif isIdChar(ch):
                k = 0
                while k < len(cs) and isIdChar(cs[k]):
                    k += 1
                return [Id("".join(cs[:k])), *tokenize(cs[k:])]
            else:
                return [Sym(ch), *tokenize(rest)]
    raise AssertionError(cs)


# Lean の P α は List Tok → Except String (α × List Tok)。Python では (α, 残り) を返し、誤りは例外


def expect(s: str, ts: list[Tok]) -> list[Tok]:
    match ts:
        case [Sym(t), *r]:
            if t == s:
                return r
            raise TypeCheckError(f"{s} が要る")
        case _:
            raise TypeCheckError(f"{s} が要る")


def parseTerm(ts: list[Tok]) -> tuple[Syn, list[Tok]]:
    """項。`(x : A) → B`、`{x : A} → B`、`fun …`、`A → B`、適用"""
    match ts:
        case [Sym("("), Id(x), Sym(":"), *r]:
            a, r1 = parseTerm(r)
            r2 = expect(")", r1)
            r3 = expect("→", r2)
            b, r4 = parseTerm(r3)
            return SPi(x, False, a, b), r4
        case [Sym("{"), Id(x), Sym(":"), *r]:
            a, r1 = parseTerm(r)
            r2 = expect("}", r1)
            r3 = expect("→", r2)
            b, r4 = parseTerm(r3)
            return SPi(x, True, a, b), r4
        case _:
            f, r = parseApp(ts)
            match r:
                case [Sym("→"), *r2]:
                    b, r3 = parseTerm(r2)
                    return SPi("_", False, f, b), r3
                case _:
                    return f, r


def parseFun(ts: list[Tok]) -> tuple[Syn, list[Tok]]:
    """`fun (x : A) (y : B) => t` の束縛の並び"""
    match ts:
        case [Sym("("), Id(x), Sym(":"), *r]:
            a, r1 = parseTerm(r)
            r2 = expect(")", r1)
            b, r3 = parseFun(r2)
            return SLam(x, a, b), r3
        case [Sym("=>"), *r]:
            return parseTerm(r)
        case _:
            raise TypeCheckError("fun の束縛が要る")


def parseAtom(ts: list[Tok]) -> tuple[Syn, list[Tok]] | None:
    match ts:
        case [Id("Prop"), *r]:
            return SProp(), r
        case [Id("Type"), *r]:
            return SType(), r
        case [Id("_"), *r]:
            return SHole(), r
        case [Id("fun"), *r]:
            t, r1 = parseFun(r)
            return t, r1
        case [Id("by"), *_]:
            return None
        case [Id(x), *r]:
            return SIdent(x), r
        case [Sym("@"), Id(x), *r]:
            return SExplicit(x), r
        case [Sym("("), *r]:
            t, r1 = parseTerm(r)
            r2 = expect(")", r1)
            return t, r2
        case _:
            return None


def parseAppRest(f: Syn, ts: list[Tok]) -> tuple[Syn, list[Tok]]:
    match parseAtom(ts):
        case (x, r):
            return parseAppRest(SApp(f, x), r)
        case None:
            return f, ts
    raise AssertionError(ts)


def parseApp(ts: list[Tok]) -> tuple[Syn, list[Tok]]:
    match parseAtom(ts):
        case (f, r):
            return parseAppRest(f, r)
        case None:
            raise TypeCheckError("項が要る")
    raise AssertionError(ts)


def parseAll(ts: list[Tok]) -> Syn:
    t, r = parseTerm(ts)
    if not r:
        return t
    raise TypeCheckError("項の後に余りがある")


def span(p, l: list) -> tuple[list, list]:
    """Lean の List.span: p が成り立つ間の先頭と、残り"""
    k = 0
    while k < len(l) and p(l[k]):
        k += 1
    return l[:k], l[k:]


def splitSemi(ts: list[Tok]) -> list[list[Tok]]:
    match span(lambda t: t != Sym(";"), ts):
        case (a, []):
            return [a]
        case (a, [_, *r]):
            return [a, *splitSemi(r)]
    raise AssertionError(ts)


def parseTac(ts: list[Tok]) -> Tac:
    match ts:
        case [Id("intro"), Id(x)]:
            return Intro(x)
        case [Id("exact"), *r]:
            return Exact(parseAll(r))
        case [Id("apply"), *r]:
            return Apply(parseAll(r))
        case _:
            raise TypeCheckError("知らないタクティク")


def parseDecl(s: str) -> SDecl:
    match tokenize(list(s)):
        case [Id(kw), Id(name), Sym(":"), *r]:
            match kw:
                case "def":
                    kind = Kind.defn
                case "theorem":
                    kind = Kind.thm
                case "axiom":
                    kind = Kind.ax
                case _:
                    raise TypeCheckError(f"知らない宣言 {kw}")
            ty, r1 = parseTerm(r)
            match r1:
                case []:
                    return SDecl(kind, name, ty, BNone())
                case [Sym(":="), Id("by"), *r2]:
                    return SDecl(kind, name, ty, BTactics([parseTac(x) for x in splitSemi(r2)]))
                case [Sym(":="), *r2]:
                    return SDecl(kind, name, ty, BTerm(parseAll(r2)))
                case _:
                    raise TypeCheckError("宣言の形がおかしい")
        case _:
            raise TypeCheckError("宣言の形がおかしい")


# ## 16. エラボレータの変異


class EMutant(Enum):
    correct = auto()
    nameOffByOne = auto()     # 名前を 1 つずれた変数に直す
    skipImplicit = auto()     # 暗黙の引数を入れない
    exactNoCheck = auto()     # exact が型を確かめずにゴールを埋める
    unifyAlwaysTrue = auto()  # 穴の無い 2 つの項の単一化を、比べずに成功にする
    introNoExtend = auto()    # intro が文脈に変数を足さない


# correct はカーネルの Mutant.correct と名前がぶつかるので、EMutant.correct と書く
(_, nameOffByOne, skipImplicit, exactNoCheck, unifyAlwaysTrue, introNoExtend) = EMutant


# ## 17. 穴（メタ変数）と状態
#
# 穴はカーネルの項の中では `?3` のような名前の定数で表す。カーネルはこの名前を知らないので、
# 穴が残ったまま渡すと「知らない名前」で拒む。


@dataclass(frozen=True)
class MVarDecl:
    ctx: list[tuple[str, Term]]  # 穴のある場所の文脈（名前と型。内側が先頭）
    type: Term
    val: Term | None


@dataclass
class St:
    """Lean の StateT の状態。リストはその場で書き換えず、新しいリストに差し替える"""
    env: Env
    implicits: list[tuple[str, int]]  # 宣言ごとの、先頭の暗黙の引数の数
    mvars: list[tuple[int, MVarDecl]]
    next: int


def snapshot(st: St) -> St:
    """Lean の `let st ← get`"""
    return St(st.env, st.implicits, st.mvars, st.next)


def restore(st: St, saved: St) -> None:
    """Lean の `set st`"""
    st.env, st.implicits, st.mvars, st.next = saved.env, saved.implicits, saved.mvars, saved.next


def lookup(l: list, k):
    """Lean の List.lookup。先頭から見て最初に合うもの"""
    for j, v in l:
        if j == k:
            return v
    return None


def toNat(s: str) -> int | None:
    """Lean の String.toNat?"""
    if s and all(ch in "0123456789" for ch in s):
        return int(s)
    return None


def mvTerm(k: int) -> Term:
    return Const("?" + str(k), 0)


def isMVar(t: Term) -> int | None:
    match t:
        case Const(n, _):
            return toNat(n[1:]) if n.startswith("?") else None
        case _:
            return None


def hasMVar(t: Term) -> bool:
    match t:
        case Const(n, _):
            return n.startswith("?")
        case Var(_):
            return False
        case Sort(_):
            return False
        case Pi(a, b):
            return hasMVar(a) or hasMVar(b)
        case Lam(a, b):
            return hasMVar(a) or hasMVar(b)
        case App(a, b):
            return hasMVar(a) or hasMVar(b)
    raise AssertionError(t)


def newMVar(st: St, ctx: list[tuple[str, Term]], ty: Term) -> int:
    k = st.next
    st.mvars = [(k, MVarDecl(ctx, ty, None)), *st.mvars]
    st.next = k + 1
    return k


def getMVar(st: St, k: int) -> MVarDecl:
    d = lookup(st.mvars, k)
    if d is not None:
        return d
    raise TypeCheckError("知らない穴")


def assign(st: St, k: int, v: Term) -> None:
    st.mvars = [(j, MVarDecl(d.ctx, d.type, v)) if j == k else (j, d) for j, d in st.mvars]


def instM(st: St, t: Term) -> Term:
    """埋まった穴を中身に置き換える"""
    match t:
        case Const(_, _):
            k = isMVar(t)
            if k is not None:
                v = getMVar(st, k).val
                if v is not None:
                    return instM(st, v)
                return t
            return t
        case Pi(a, b):
            return Pi(instM(st, a), instM(st, b))
        case Lam(a, b):
            return Lam(instM(st, a), instM(st, b))
        case App(f, x):
            return App(instM(st, f), instM(st, x))
        case _:
            return t


def whnfE(st: St, t: Term) -> Term:
    t = instM(st, t)
    return whnf(st.env, fuel, t)


# ## 18. 単一化
#
# 2 つの項を同じにするよう、穴を埋める。片方が埋まっていない穴なら、もう片方を入れる。
# 穴が無くなったら、カーネルの isDefEq に任せる。


def unify(st: St, m: EMutant, ctx: list[Term], s: Term, t: Term) -> bool:
    s = instM(st, s)
    t = instM(st, t)
    if s == t:
        return True
    match isMVar(s), isMVar(t):
        case k, _ if k is not None:
            assign(st, k, t)
            return True
        case _, k if k is not None:
            assign(st, k, s)
            return True
        case _:
            if not hasMVar(s) and not hasMVar(t):
                return m == unifyAlwaysTrue or isDefEq(correct, st.env, fuel, ctx, s, t)
            env = st.env
            match whnf(env, fuel, s), whnf(env, fuel, t):
                # Lean の `return (← unify …) && (← unify …)` は両方を走らせてから && を取る
                case Pi(a, b), Pi(a2, b2):
                    r1 = unify(st, m, ctx, a, a2)
                    r2 = unify(st, m, [a, *ctx], b, b2)
                    return r1 and r2
                case Lam(a, b), Lam(a2, b2):
                    r1 = unify(st, m, ctx, a, a2)
                    r2 = unify(st, m, [a, *ctx], b, b2)
                    return r1 and r2
                case App(f, x), App(f2, x2):
                    r1 = unify(st, m, ctx, f, f2)
                    r2 = unify(st, m, ctx, x, x2)
                    return r1 and r2
                case Sort(u), Sort(v):
                    return u == v
                case Const(a, u), Const(b, v):
                    return a == b and u == v
                case Var(i), Var(j):
                    return i == j
                case _:
                    return False


# ## 19. エラボレータ: 構文の木からカーネルの項と型を作る


def sortOf(st: St, ty: Term) -> int:
    match whnfE(st, ty):
        case Sort(u):
            return u
        case _:
            raise TypeCheckError("型でないもの")


def insertImplicits(st: St, ctx: list[tuple[str, Term]], t: Term, ty: Term, n: int) -> tuple[Term, Term]:
    """暗黙の引数の数だけ穴を作って適用する"""
    if n == 0:
        return t, ty
    match whnfE(st, ty):
        case Pi(a, b):
            k = newMVar(st, ctx, a)
            return insertImplicits(st, ctx, App(t, mvTerm(k)), inst(b, mvTerm(k)), n - 1)
        case _:
            raise TypeCheckError("暗黙の引数が多すぎる")


def globalType(st: St, n: str) -> Term:
    return inferOnly(correct, st.env, fuel, [], Const(n, 0))


def findIdx(p, l: list) -> int | None:
    """Lean の List.findIdx?"""
    for i, x in enumerate(l):
        if p(x):
            return i
    return None


def elabTerm(st: St, m: EMutant, ctx: list[tuple[str, Term]], s: Syn,
             expected: Term | None) -> tuple[Term, Term]:
    match s:
        case SIdent("_") | SHole():
            if expected is not None:
                k = newMVar(st, ctx, expected)
                return mvTerm(k), expected
            raise TypeCheckError("穴の型が分からない")
        case SIdent(x):
            i = findIdx(lambda p: p[0] == x, ctx)
            if i is not None:
                j = i + 1 if m == nameOffByOne else i
                if j < len(ctx):
                    _, ty = ctx[j]
                    return Var(j), shift(j + 1, 0, ty)
                raise TypeCheckError(f"{x} の位置がおかしい")
            ty = globalType(st, x)
            imps = st.implicits
            n = 0 if m == skipImplicit else (lookup(imps, x) or 0)
            return insertImplicits(st, ctx, Const(x, 0), ty, n)
        case SExplicit(x):
            ty = globalType(st, x)
            return Const(x, 0), ty
        case SProp():
            return Sort(0), Sort(1)
        case SType():
            return Sort(1), Sort(2)
        case SPi(x, _, a, b):
            a2, ta = elabTerm(st, m, ctx, a, None)
            u = sortOf(st, ta)
            b2, tb = elabTerm(st, m, [(x, a2), *ctx], b, None)
            v = sortOf(st, tb)
            return Pi(a2, b2), Sort(imax(u, v))
        case SLam(x, a, b):
            a2, ta = elabTerm(st, m, ctx, a, None)
            sortOf(st, ta)
            b2, tb = elabTerm(st, m, [(x, a2), *ctx], b, None)
            return Lam(a2, b2), Pi(a2, tb)
        case SApp(f, x):
            f2, tf = elabTerm(st, m, ctx, f, None)
            match whnfE(st, tf):
                case Pi(a, b):
                    x2, tx = elabTerm(st, m, ctx, x, a)
                    if not unify(st, m, [ty for _, ty in ctx], a, tx):
                        raise TypeCheckError("引数の型が合わない")
                    return App(f2, x2), inst(b, x2)
                case _:
                    raise TypeCheckError("関数でないものに適用した")
    raise AssertionError(s)


def elabCheck(st: St, m: EMutant, ctx: list[tuple[str, Term]], s: Syn, expected: Term) -> Term:
    t, ty = elabTerm(st, m, ctx, s, expected)
    if not unify(st, m, [ty2 for _, ty2 in ctx], ty, expected):
        raise TypeCheckError("型が合わない")
    return t


# ## 20. タクティク
#
# ゴールは埋めるべき穴。intro は λ を作って中に新しいゴールを置く。exact は項で埋める。
# apply は関数の結果の型をゴールに合わせ、足りない引数を新しいゴールにする。


def applyLoop(st: St, m: EMutant, g: int, d: MVarDecl, f: Term, tf: Term, n: int) -> list[int]:
    if n == 0:
        raise TypeCheckError("apply できない")
    saved = snapshot(st)
    if unify(st, m, [ty for _, ty in d.ctx], tf, d.type):
        assign(st, g, f)
        return []
    restore(st, saved)
    match whnfE(st, tf):
        case Pi(a, b):
            k = newMVar(st, d.ctx, a)
            rest = applyLoop(st, m, g, d, App(f, mvTerm(k)), inst(b, mvTerm(k)), n - 1)
            return [k, *rest]
        case _:
            raise TypeCheckError("apply できない")


def runTacs(st: St, m: EMutant, goals: list[int], tacs: list[Tac]) -> None:
    match tacs:
        case []:
            if not goals:
                return
            raise TypeCheckError("ゴールが残っている")
        case [tac, *rest]:
            match goals:
                case []:
                    raise TypeCheckError("ゴールが無い")
                case [g, *gs]:
                    d = getMVar(st, g)
                    match tac:
                        case Intro(x):
                            match whnfE(st, d.type):
                                case Pi(a, b):
                                    ctx2 = d.ctx if m == introNoExtend else [(x, a), *d.ctx]
                                    g2 = newMVar(st, ctx2, b)
                                    assign(st, g, Lam(a, mvTerm(g2)))
                                    return runTacs(st, m, [g2, *gs], rest)
                                case _:
                                    raise TypeCheckError("intro できない")
                        case Exact(s):
                            if m == exactNoCheck:
                                t = elabTerm(st, m, d.ctx, s, None)[0]
                            else:
                                t = elabCheck(st, m, d.ctx, s, d.type)
                            assign(st, g, t)
                            return runTacs(st, m, gs, rest)
                        case Apply(s):
                            f, tf = elabTerm(st, m, d.ctx, s, None)
                            ks = applyLoop(st, m, g, d, f, tf, 10)
                            open_ = [k for k in ks if getMVar(st, k).val is None]
                            return runTacs(st, m, open_ + gs, rest)
    raise AssertionError(tacs)


# ## 21. 宣言をエラボレートして、カーネルに渡す


def implicitPrefix(s: Syn) -> int:
    match s:
        case SPi(_, True, _, b):
            return implicitPrefix(b) + 1
        case _:
            return 0


def elabDecl(st: St, m: EMutant, kernel: bool, d: SDecl) -> None:
    """kernel が False なら、エラボレータの結果をカーネルに検査させずに環境に入れる（比べるため）"""
    ty, tty = elabTerm(st, m, [], d.type, None)
    sortOf(st, tty)
    match d.body:
        case BNone():
            v = None
        case BTerm(s):
            v = elabCheck(st, m, [], s, ty)
        case BTactics(ts):
            g = newMVar(st, [], ty)
            runTacs(st, m, [g], ts)
            v = mvTerm(g)
    ty = instM(st, ty)
    v = instM(st, v) if v is not None else None
    if hasMVar(ty) or (v is not None and hasMVar(v)):
        raise TypeCheckError("穴が埋まらない")
    decl = Decl(d.name, d.kind, ty, v)
    env2 = addDecl(correct, st.env, decl) if kernel else [decl, *st.env]
    st.env = env2
    st.implicits = [(d.name, implicitPrefix(d.type)), *st.implicits]


def runSurface(m: EMutant, kernel: bool, src: list[str]) -> St:
    env = runProgram(correct, prelude)
    if env is None:
        raise TypeCheckError("prelude が通らない")  # Lean ではカーネルのエラーの文
    st = St(env, [], [], 0)
    for line in src:
        d = parseDecl(line)
        elabDecl(st, m, kernel, d)
    return st


# ## 22. テスト（表面の言語で書く）

positives: list[tuple[str, list[str]]] = [
    ("暗黙の引数", [
        "def id : {A : Type} → A → A := fun (A : Type) (x : A) => x",
        "theorem id_zero : LEq Nat (id zero) zero := fun (P : Nat → Prop) (h : P zero) => h"]),
    ("穴を単一化で埋める", [
        "theorem refl : (A : Type) → (a : A) → LEq A a a := fun (A : Type) (a : A) (P : A → Prop) (h : P a) => h",
        "theorem r0 : LEq Nat zero zero := refl _ zero"]),
    ("intro と exact", [
        "theorem refl2 : (a : Nat) → LEq Nat a a := by intro a; intro P; intro h; exact h"]),
    ("apply", [
        "theorem mp : (P : Prop) → (Q : Prop) → (P → Q) → P → Q := by intro P; intro Q; intro f; intro p; apply f; exact p"]),
    ("2 + 2 = 4 を計算で", [
        "theorem t : LEq Nat (add (succ (succ zero)) (succ (succ zero))) (succ (succ (succ (succ zero)))) := fun (P : Nat → Prop) (h : P (add (succ (succ zero)) (succ (succ zero)))) => h"]),
]

# 偽の主張。どれも受け付けてはいけない
negatives: list[tuple[str, list[str]]] = [
    ("命題を証明の代わりに", ["theorem bad1 : (P : Prop) → P := by intro P; exact P"]),
    ("0 = 1", ["theorem bad2 : LEq Nat zero (succ zero) := fun (P : Nat → Prop) (h : P zero) => h"]),
    ("取り違えた仮定", ["theorem bad3 : (P : Prop) → (Q : Prop) → P → Q := by intro P; intro Q; intro p; exact p"]),
    ("穴のままの証明", ["theorem bad4 : FalseP := _"]),
]


def accepted(m: EMutant, kernel: bool, src: list[str]) -> bool:
    try:
        runSurface(m, kernel, src)
    except TypeCheckError:
        return False
    return True


def posFailures(m: EMutant, kernel: bool) -> list[str]:
    return [n for n, src in positives if not accepted(m, kernel, src)]


def negFailures(m: EMutant, kernel: bool) -> list[str]:
    return [n for n, src in negatives if accepted(m, kernel, src)]


allMutants = [EMutant.correct, nameOffByOne, skipImplicit, exactNoCheck, unifyAlwaysTrue, introNoExtend]


def showList(l: list[str]) -> str:
    return "-" if not l else ", ".join(l)


def showDecl(src: list[str], n: str, value: bool) -> str:
    """エラボレータが作ったカーネルの項を見る（型か値か）"""
    try:
        st = runSurface(EMutant.correct, True, src)
    except TypeCheckError as e:
        return str(e)
    d = env_get(st.env, n)
    if d is None:
        return "無い"
    return pretty(reprOption(d.value, 0)) if value else pretty(reprTerm(d.type, 0))


# ## 23. Lean の repr と Std.Format の書き写し（最後の 2 つの #eval の出力を合わせるため。ind.py の 12 節と同じ）
#
# deriving Repr が作る形: 構成子 `C x y` は
#   Repr.addAppParen (group (nest (if prec >= max_prec then 1 else 2) ("C" ++ line ++ x ++ line ++ y))) prec
# addAppParen は prec >= max_prec のとき paren（= group (nest 1 ("(" ++ f ++ ")"))）で囲む。
# Option は `none`、または Repr.addAppParen ("some " ++ reprArg a) prec。
# 行の割り方は Lean の Init/Data/Format/Basic.lean の spaceUptoLine・pushGroup・be を写した（幅 120）。
# group を平らにできるかは、group の中だけでなく、その後ろに続く物の次の改行までの長さも数えて決める。



@dataclass(frozen=True)
class FNil:
    pass


@dataclass(frozen=True)
class FLine:
    pass


@dataclass(frozen=True)
class FText:
    s: str


@dataclass(frozen=True)
class FNest:
    n: int
    f: Format


@dataclass(frozen=True)
class FAppend:
    f1: Format
    f2: Format


@dataclass(frozen=True)
class FGroup:
    f: Format


Format = FNil | FLine | FText | FNest | FAppend | FGroup

max_prec = 1024


def fcat(*fs: Format) -> Format:
    """Lean の ++ は左結合"""
    out = fs[0]
    for f in fs[1:]:
        out = FAppend(out, f)
    return out


def paren(f: Format) -> Format:
    return FGroup(FNest(1, fcat(FText("("), f, FText(")"))))


def addAppParen(f: Format, prec: int) -> Format:
    return paren(f) if prec >= max_prec else f


def quote(s: str) -> str:
    """Lean の String.quote（ここで使う名前は ASCII だけなので、" と \\ だけ逃がす）"""
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def reprTerm(t: Term, prec: int) -> Format:
    match t:
        case Var(i):
            name, fields = "var", [FText(str(i))]
        case Sort(u):
            name, fields = "sort", [FText(str(u))]
        case Pi(a, b):
            name, fields = "pi", [reprTerm(a, max_prec), reprTerm(b, max_prec)]
        case Lam(a, b):
            name, fields = "lam", [reprTerm(a, max_prec), reprTerm(b, max_prec)]
        case App(f, x):
            name, fields = "app", [reprTerm(f, max_prec), reprTerm(x, max_prec)]
        case Const(n, u):
            name, fields = "const", [FText(quote(n)), FText(str(u))]
        case _:
            raise AssertionError(t)
    body: Format = FText(f"MiniLean.Surface.Term.{name}")
    for x in fields:
        body = fcat(body, FLine(), x)
    return addAppParen(FGroup(FNest(1 if prec >= max_prec else 2, body)), prec)



def reprOption(t: Term | None, prec: int) -> Format:
    """Lean の Option.repr: none、または Repr.addAppParen ("some " ++ reprArg a) prec"""
    if t is None:
        return FText("none")
    return addAppParen(fcat(FText("some "), reprTerm(t, max_prec)), prec)


@dataclass(frozen=True)
class SpaceResult:
    foundLine: bool = False
    foundFlattenedHardLine: bool = False
    space: int = 0


def merge(w: int, r1: SpaceResult, r2) -> SpaceResult:
    if r1.space > w or r1.foundLine:
        return r1
    r = r2(max(0, w - r1.space))
    return SpaceResult(r.foundLine, r.foundFlattenedHardLine, r1.space + r.space)


def spaceUptoLine(f: Format, flatten: bool, w: int) -> SpaceResult:
    match f:
        case FNil():
            return SpaceResult()
        case FLine():
            return SpaceResult(space=1) if flatten else SpaceResult(foundLine=True)
        case FText(s):
            p = s.find("\n")
            if p < 0:
                return SpaceResult(space=len(s))
            return SpaceResult(True, flatten, p)
        case FAppend(f1, f2):
            return merge(w, spaceUptoLine(f1, flatten, w), lambda w2: spaceUptoLine(f2, flatten, w2))
        case FNest(_, g):
            return spaceUptoLine(g, flatten, w)
        case FGroup(g):
            return spaceUptoLine(g, True, w)
    raise AssertionError(f)


@dataclass(frozen=True)
class WorkItem:
    f: Format
    indent: int


@dataclass(frozen=True)
class WorkGroup:
    fla: bool | None  # None は disallow、True/False は allow (fits)
    items: list[WorkItem]


def spaceUptoLine2(gs: list[WorkGroup], w: int) -> SpaceResult:
    """Lean の spaceUptoLine'"""
    if not gs:
        return SpaceResult()
    g, rest = gs[0], gs[1:]
    if not g.items:
        return spaceUptoLine2(rest, w)
    i = g.items[0]
    return merge(w, spaceUptoLine(i.f, g.fla is True, w),
                 lambda w2: spaceUptoLine2([WorkGroup(g.fla, g.items[1:]), *rest], w2))


def pretty(f: Format, width: int = 120) -> str:
    out: list[str] = []
    col = 0

    def pushGroup(items: list[WorkItem], gs: list[WorkGroup]) -> list[WorkGroup]:
        k = col
        g = WorkGroup(True, items)
        r = spaceUptoLine2([g], max(0, width - k))
        r2 = merge(max(0, width - k), r, lambda w2: spaceUptoLine2(gs, w2))
        return [WorkGroup(not r.foundFlattenedHardLine and r2.space <= max(0, width - k), items), *gs]

    gs: list[WorkGroup] = [WorkGroup(None, [WorkItem(f, 0)])]
    while gs:
        g, rest = gs[0], gs[1:]
        if not g.items:
            gs = rest
            continue
        i, is_ = g.items[0], g.items[1:]

        def gs_(items: list[WorkItem]) -> list[WorkGroup]:
            return [WorkGroup(g.fla, items), *rest]

        match i.f:
            case FNil():
                gs = gs_(is_)
            case FAppend(f1, f2):
                gs = gs_([WorkItem(f1, i.indent), WorkItem(f2, i.indent), *is_])
            case FNest(n, f2):
                gs = gs_([WorkItem(f2, i.indent + n), *is_])
            case FText(s):
                p = s.find("\n")
                if p < 0:
                    out.append(s)
                    col += len(s)
                    gs = gs_(is_)
                else:
                    out.append(s[:p])
                    out.append("\n" + " " * i.indent)
                    col = i.indent
                    is2 = [WorkItem(FText(s[p + 1:]), i.indent), *is_]
                    gs = gs_(is2) if g.fla is None else pushGroup(is2, rest)
            case FLine():
                if g.fla is True:
                    out.append(" ")
                    col += 1
                else:
                    out.append("\n" + " " * i.indent)
                    col = i.indent
                gs = gs_(is_)
            case FGroup(f2):
                if g.fla is True:
                    gs = gs_([WorkItem(f2, i.indent), *is_])
                else:
                    gs = pushGroup([WorkItem(f2, i.indent)], gs_(is_))
            case _:
                raise AssertionError(i.f)
    return "".join(out)


def main() -> None:
    for m in allMutants:
        print(f"MiniLean.Surface.EMutant.{m.name}")
        print(f"  カーネルあり: 合格させるテストで落ちた: {showList(posFailures(m, True))}")
        print(f"  カーネルあり: 落とさせるテストで通った: {showList(negFailures(m, True))}")
        print(f"  カーネルなし: 落とさせるテストで通った: {showList(negFailures(m, False))}")

    # `LEq Nat (id zero) zero` の型。id に暗黙の引数 Nat が入っている
    print(showDecl(getD(positives, 0, ("", []))[1], "id_zero", False))
    # タクティクで作った mp の証明の項
    print(showDecl(getD(positives, 3, ("", []))[1], "mp", True))


if __name__ == "__main__":
    main()
