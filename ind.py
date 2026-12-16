"""
Ind.lean を Python で書き写したもの（2026-12-07）。節の番号・名前・テストの順を Lean にそろえた。
実行: python3 ind.py
出力は Lean の #eval と同じになるはず（`#print axioms` の行を除く）。

Lean との違い
  - Except の代わりに例外（TypeCheckError）を投げる。runProgram は通れば環境を、拒まれれば None を返す
  - 環境は list[Decl]（後から足した宣言が先頭）。Env.get? は env_get で、先頭から最初に合う宣言を返す。
    addInd が返す並び（再帰子、構成子を後ろから、帰納型、それまでの環境）も Lean と同じにした
  - Kind のうち中身の無いもの（defn・thm・ax）は Enum、中身のあるもの（ind・ctor・recur）は
    小さな dataclass（Ind・Ctor・Recur）にした
  - Item は Decl と IndDecl のどちらか（Lean の Item.decl・Item.ind の包みは無い）
  - Int.toNat は max(0, …)、List.getD は範囲外なら既定値、`args[p]?` は範囲を確かめてから読む
  - 2 つめの #eval（再帰子の型を見る）は、Lean の `repr` が作る Format と、それを幅 120 で行に割る
    Std.Format の pretty を書き写して同じ文字列を出す（12 節）。Lean の Format のうち、ここで使う
    nil・line・text・nest・append・group（allOrNone）だけを写した
  - 燃料は Lean と同じ所に渡した（出力を突き合わせるため）
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, auto


# ## 1. 項・宣言・環境


@dataclass(frozen=True)
class Var:
    i: int


@dataclass(frozen=True)
class Sort:
    u: int  # Type u


@dataclass(frozen=True)
class Pi:
    a: Term  # Π (x : a), b
    b: Term


@dataclass(frozen=True)
class Lam:
    a: Term  # fun (x : a) => b
    b: Term


@dataclass(frozen=True)
class App:
    f: Term
    x: Term


@dataclass(frozen=True)
class Const:
    n: str
    u: int  # u は再帰子の動機の宇宙。ほかの定数では 0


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
    """inductive 宣言の入力: 名前、入る宇宙 Type u、構成子の名前と型"""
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
    noPositivity = auto()     # 厳密正値性を確かめない
    noUnivCheck = auto()      # 構成子の引数が帰納型の宇宙に収まるかを確かめない
    noCodomainCheck = auto()  # 構成子の結果が帰納型そのものかを確かめない
    noIota = auto()           # ι 簡約をしない
    iotaWrongMinor = auto()   # ι 簡約で、場合を逆の順に選ぶ
    iotaNoIH = auto()         # ι 簡約で、帰納法の仮定に再帰の結果ではなく引数そのものを渡す


(correct, noPositivity, noUnivCheck, noCodomainCheck,
 noIota, iotaWrongMinor, iotaNoIH) = Mutant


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
# `I.rec.{w} : Π (motive : I → Type w), minor_0 → … → minor_{n-1} → Π (t : I), motive t`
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


def iotaStep(m: Mutant, env: Env, I: str, w: int, args: list[Term], major: Term) -> Term | None:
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
                    j = max(0, n - 1 - i) if m == iotaWrongMinor else i
                    minor = getD(minors, j, Sort(0))

                    def recApp(shiftBy: int, x: Term) -> Term:
                        return ap(Const(I + ".rec", w), [shift(shiftBy, 0, t) for t in [motive, *minors]] + [x])

                    ihs = []
                    for p in range(len(atys)):
                        a = getD(atys, p, Sort(0))
                        x = getD(cargs, p, Sort(0))
                        match classify(I, a):
                            case ArgKind.direct:
                                ihs.append(x if m == iotaNoIH else recApp(0, x))
                            case ArgKind.func:
                                if m == iotaNoIH:
                                    ihs.append(x)
                                else:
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


# ## 7. 計算と等しさ


def recInfo(env: Env, t: Term) -> tuple[str, int] | None:
    match t:
        case Const(n, w):
            d = env_get(env, n)
            if d is not None and isinstance(d.kind, Recur):
                return d.kind.ind, w
            return None
        case _:
            return None


def whnf(m: Mutant, env: Env, fuel: int, t: Term) -> Term:
    if fuel == 0:
        return t
    f1 = fuel - 1
    match t:
        case App(f, x):
            match whnf(m, env, f1, f):
                case Lam(_, b):
                    return whnf(m, env, f1, inst(b, x))
                case f2:
                    t2 = App(f2, x)
                    if m == noIota:
                        return t2
                    h, args = spine(t2)
                    info = recInfo(env, h)
                    if info is None:
                        return t2
                    I, w = info
                    if len(args) != len(ctorsOf(env, I)) + 2:
                        return t2
                    r = iotaStep(m, env, I, w, args, whnf(m, env, f1, x))
                    if r is None:
                        return t2
                    return whnf(m, env, f1, r)
        case Const(n, u):
            d = env_get(env, n)
            if d is not None and d.kind == Kind.defn and d.value is not None:
                return whnf(m, env, f1, d.value)
            return Const(n, u)
        case _:
            return t


def isDefEq(m: Mutant, env: Env, fuel: int, s: Term, t: Term) -> bool:
    if fuel == 0:
        return False
    if s == t:
        return True
    f = fuel - 1
    match whnf(m, env, f, s), whnf(m, env, f, t):
        case Var(i), Var(j):
            return i == j
        case Sort(u), Sort(v):
            return u == v
        case Const(a, u), Const(b, v):
            return a == b and u == v
        case Pi(a, b), Pi(a2, b2):
            return isDefEq(m, env, f, a, a2) and isDefEq(m, env, f, b, b2)
        case Lam(a, b), Lam(a2, b2):
            return isDefEq(m, env, f, a, a2) and isDefEq(m, env, f, b, b2)
        case App(g, x), App(g2, x2):
            return isDefEq(m, env, f, g, g2) and isDefEq(m, env, f, x, x2)
        case _:
            return False


class TypeCheckError(Exception):
    pass


def asSort(m: Mutant, env: Env, fuel: int, t: Term) -> int:
    match whnf(m, env, fuel, t):
        case Sort(u):
            return u
        case _:
            raise TypeCheckError("型でないもの")


# ## 8. 型検査


def infer(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term) -> Term:
    match t:
        case Var(i):
            if i < len(ctx):
                return shift(i + 1, 0, ctx[i])
            raise TypeCheckError("束縛されていない変数")
        case Sort(u):
            return Sort(u + 1)
        case Pi(a, b):
            u = asSort(m, env, fuel, infer(m, env, fuel, ctx, a))
            v = asSort(m, env, fuel, infer(m, env, fuel, [a, *ctx], b))
            return Sort(max(u, v))
        case Lam(a, b):
            asSort(m, env, fuel, infer(m, env, fuel, ctx, a))
            tb = infer(m, env, fuel, [a, *ctx], b)
            return Pi(a, tb)
        case App(f, x):
            tf = infer(m, env, fuel, ctx, f)
            tx = infer(m, env, fuel, ctx, x)
            match whnf(m, env, fuel, tf):
                case Pi(a, b):
                    if isDefEq(m, env, fuel, a, tx):
                        return inst(b, x)
                    raise TypeCheckError("引数の型が合わない")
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


# ## 9. 宣言を足す

fuel = 1000


def addDecl(m: Mutant, env: Env, d: Decl) -> Env:
    if env_get(env, d.name) is not None:
        raise TypeCheckError(f"{d.name} はもうある")
    asSort(m, env, fuel, infer(m, env, fuel, [], d.type))
    match d.kind, d.value:
        case Kind.ax, None:
            pass
        case _, v if v is not None:
            tv = infer(m, env, fuel, [], v)
            if not isDefEq(m, env, fuel, tv, d.type):
                raise TypeCheckError(f"{d.name} の値の型が合わない")
        case _:
            raise TypeCheckError("宣言の形がおかしい")
    return [d, *env]


def addInd(m: Mutant, env: Env, i: IndDecl) -> Env:
    """inductive 宣言を足す。帰納型を先に環境に入れてから、構成子の型を検査する"""
    names = [i.name, i.name + ".rec", *(cname for cname, _ in i.ctors)]
    for n in names:
        if env_get(env, n) is not None:
            raise TypeCheckError(f"{n} はもうある")
    indDecl = Decl(i.name, Ind(tuple(cname for cname, _ in i.ctors)), Sort(i.univ), None)
    env1 = [indDecl, *env]
    for cname, cty in i.ctors:
        args, r = unpi(cty)
        if m != noCodomainCheck and not isConst(i.name, r):
            raise TypeCheckError(f"{cname} の結果が {i.name} でない")
        u = asSort(m, env1, fuel, infer(m, env1, fuel, [], cty))
        if m != noUnivCheck and u != i.univ:
            raise TypeCheckError(f"{cname} の引数が Type {i.univ} に収まらない")
        if m != noPositivity and any(classify(i.name, a) == ArgKind.bad for a in args):
            raise TypeCheckError(f"{cname} の引数に {i.name} が正でない位置に出る")
    ctorDecls = []
    for j in range(len(i.ctors)):
        cname, cty = getD(i.ctors, j, ("", Sort(0)))
        ctorDecls.append(Decl(cname, Ctor(i.name, j), cty, None))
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


# ## 10. テストに使う宣言

T0 = Sort(0)
T1 = Sort(1)


def arr(a: Term, b: Term) -> Term:
    return Pi(a, shift(1, 0, b))


def c(n: str) -> Term:
    return Const(n, 0)


N = c("Nat")


def mkDef(n: str, ty: Term, v: Term) -> Item:
    return Decl(n, Kind.defn, ty, v)


def mkThm(n: str, ty: Term, v: Term) -> Item:
    return Decl(n, Kind.thm, ty, v)


def mkInd(n: str, cs: list[tuple[str, Term]]) -> Item:
    return IndDecl(n, 0, cs)


def nat(k: int) -> Term:
    return c("zero") if k == 0 else App(c("succ"), nat(k - 1))


# 基本の宣言: Nat、Unit、Empty、ライプニッツの等しさ、足し算
prelude: list[Item] = [
    mkInd("Nat", [("zero", N), ("succ", arr(N, N))]),
    mkInd("Unit", [("star", c("Unit"))]),
    mkInd("Empty", []),
    # LEq A a b := Π (P : A → Type 0), P a → P b
    mkDef("LEq", Pi(T0, arr(Var(0), arr(Var(0), T1))),
          Lam(T0, Lam(Var(0), Lam(Var(1),
              Pi(arr(Var(2), T0), arr(App(Var(0), Var(2)), App(Var(0), Var(1)))))))),
    # add m n := Nat.rec (fun _ => Nat) m (fun k ih => succ ih) n
    mkDef("add", arr(N, arr(N, N)),
          Lam(N, Lam(N, ap(Const("Nat.rec", 0),
              [Lam(N, N), Var(1), Lam(N, Lam(N, App(c("succ"), Var(0)))), Var(0)])))),
]


def leq(a: Term, x: Term, y: Term) -> Term:
    return ap(c("LEq"), [a, x, y])


def byCompute(a: Term, x: Term) -> Term:
    """fun P h => h : 計算すると同じなら、これが LEq の証明になる"""
    return Lam(arr(a, T0), Lam(App(Var(0), x), Var(0)))


positives: list[tuple[str, list[Item]]] = [
    ("2 + 2 = 4 を計算で", prelude + [
        mkThm("two_add_two", leq(N, ap(c("add"), [nat(2), nat(2)]), nat(4)),
              byCompute(N, ap(c("add"), [nat(2), nat(2)])))]),
    # IsZero n := Nat.rec.{1} (fun _ => Type 0) Unit (fun k ih => Empty) n 。動機が Type 0 を返す（強い除去）
    ("0 ≠ 1 を強い除去で", prelude + [
        mkDef("IsZero", arr(N, T0),
              Lam(N, ap(Const("Nat.rec", 1), [Lam(N, T0), c("Unit"), Lam(N, Lam(T0, c("Empty"))), Var(0)]))),
        mkThm("zero_ne_one", arr(leq(N, nat(0), nat(1)), c("Empty")),
              Lam(leq(N, nat(0), nat(1)), ap(Var(0), [c("IsZero"), c("star")])))]),
    # Π n, 0 + n = n を Nat.rec.{1} で（帰納法）
    ("0 + n = n を帰納法で", prelude + [
        mkThm("zero_add", Pi(N, leq(N, ap(c("add"), [nat(0), Var(0)]), Var(0))),
              Lam(N, ap(Const("Nat.rec", 1), [
                  Lam(N, leq(N, ap(c("add"), [nat(0), Var(0)]), Var(0))),
                  byCompute(N, nat(0)),
                  # fun k ih P h => ih (fun x => P (succ x)) h
                  Lam(N, Lam(leq(N, ap(c("add"), [nat(0), Var(0)]), Var(0)),
                      Lam(arr(N, T0), Lam(App(Var(0), App(c("succ"), ap(c("add"), [nat(0), Var(2)]))),
                          ap(Var(2), [Lam(N, App(Var(2), App(c("succ"), Var(0)))), Var(0)]))))),
                  Var(0)])))]),
    ("Bool の否定", prelude + [
        mkInd("Bool", [("tt", c("Bool")), ("ff", c("Bool"))]),
        mkDef("not", arr(c("Bool"), c("Bool")),
              Lam(c("Bool"), ap(Const("Bool.rec", 0), [Lam(c("Bool"), c("Bool")), c("ff"), c("tt"), Var(0)]))),
        mkThm("not_tt", leq(c("Bool"), App(c("not"), c("tt")), c("ff")),
              byCompute(c("Bool"), App(c("not"), c("tt"))))]),
    # Tree: leaf | node (Nat → Tree)。node の引数は Nat で枝分かれする関数（func）
    ("無限に枝分かれする木", prelude + [
        mkInd("Tree", [("leaf", c("Tree")), ("node", arr(arr(N, c("Tree")), c("Tree")))]),
        # size t := Tree.rec (fun _ => Nat) 1 (fun f ih => ih 0) t
        mkDef("size", arr(c("Tree"), N),
              Lam(c("Tree"), ap(Const("Tree.rec", 0),
                  [Lam(c("Tree"), N), nat(1), Lam(arr(N, c("Tree")), Lam(arr(N, N), App(Var(0), nat(0)))), Var(0)]))),
        mkThm("size_node", leq(N, App(c("size"), App(c("node"), Lam(N, c("leaf")))), nat(1)),
              byCompute(N, App(c("size"), App(c("node"), Lam(N, c("leaf"))))))]),
]

negatives: list[tuple[str, list[Item]]] = [
    # Bad の構成子は Bad → Empty を取る。正でない位置に Bad がある。許すと Empty の要素が作れる
    ("正でない帰納型から矛盾", prelude + [
        mkInd("Bad", [("mk", arr(arr(c("Bad"), c("Empty")), c("Bad")))]),
        # f b := Bad.rec (fun _ => Empty) (fun g => g (mk g)) b
        mkDef("f", arr(c("Bad"), c("Empty")),
              Lam(c("Bad"), ap(Const("Bad.rec", 0),
                  [Lam(c("Bad"), c("Empty")), Lam(arr(c("Bad"), c("Empty")), App(Var(0), App(c("mk"), Var(0)))), Var(0)]))),
        mkThm("boom", c("Empty"), App(c("f"), App(c("mk"), c("f"))))]),
    ("宇宙に収まらない構成子", prelude + [
        mkInd("Big", [("mk", arr(T0, c("Big")))])]),
    ("結果が別の型の構成子", prelude + [
        mkInd("W", [("mk", N)])]),
    ("2 + 2 = 5", prelude + [
        mkThm("wrong", leq(N, ap(c("add"), [nat(2), nat(2)]), nat(5)),
              byCompute(N, ap(c("add"), [nat(2), nat(2)])))]),
    # 帰納法の仮定に、再帰の結果ではなく値そのものを渡す検査器は、add 2 2 を 2 と計算して、これを通す
    ("2 + 2 = 2", prelude + [
        mkThm("wrong", leq(N, ap(c("add"), [nat(2), nat(2)]), nat(2)),
              byCompute(N, ap(c("add"), [nat(2), nat(2)])))]),
    # 木の再帰で、leaf の場合を外の変数 y にする。枝ごとの仮定を作るとき、動機と場合の番号をずらさない検査器は、
    # y を枝の番号と取り違えて、下の偽の定理を通す
    ("枝の答えの取り違えから矛盾", prelude + [
        mkInd("Tree", [("leaf", c("Tree")), ("node", arr(arr(N, c("Tree")), c("Tree")))]),
        # depthFrom y t := Tree.rec (fun _ => Nat) y (fun f ih => succ (ih 0)) t
        mkDef("depthFrom", arr(N, arr(c("Tree"), N)),
              Lam(N, Lam(c("Tree"), ap(Const("Tree.rec", 0),
                  [Lam(c("Tree"), N), Var(1),
                   Lam(arr(N, c("Tree")), Lam(arr(N, N), App(c("succ"), App(Var(0), nat(0))))), Var(0)])))),
        mkDef("IsZero", arr(N, T0),
              Lam(N, ap(Const("Nat.rec", 1), [Lam(N, T0), c("Unit"), Lam(N, Lam(T0, c("Empty"))), Var(0)]))),
        # 偽の定理: どの z と y でも、depthFrom z (node (fun _ => leaf)) = succ y（計算すると succ z）
        mkThm("depthFrom_any",
              Pi(N, Pi(N, leq(N, ap(c("depthFrom"), [Var(1), App(c("node"), Lam(N, c("leaf")))]), App(c("succ"), Var(0))))),
              Lam(N, Lam(N, byCompute(N, ap(c("depthFrom"), [Var(2), App(c("node"), Lam(N, c("leaf")))]))))),
        # z に 0、y に 1 を渡すと 1 = 2。P n := Nat.rec.{1} (fun _ => Type 0) Unit (fun k ih => IsZero k) n は
        # P 1 が Unit、P 2 が Empty なので、star : P 1 から Empty の値ができる
        mkThm("empty_noshift", c("Empty"),
              ap(c("depthFrom_any"), [nat(0), nat(1),
                  Lam(N, ap(Const("Nat.rec", 1), [Lam(N, T0), c("Unit"), Lam(N, Lam(T0, App(c("IsZero"), Var(1)))), Var(0)])),
                  c("star")]))]),
]


def posFailures(m: Mutant) -> list[str]:
    return [n for n, items in positives if runProgram(m, items) is None]


def negFailures(m: Mutant) -> list[str]:
    return [n for n, items in negatives if runProgram(m, items) is not None]


allMutants = [correct, noPositivity, noUnivCheck, noCodomainCheck, noIota, iotaWrongMinor, iotaNoIH]


def showList(l: list[str]) -> str:
    return "-" if not l else ", ".join(l)


def showRec(I: str, w: int) -> str:
    """生成した再帰子の型を見る"""
    env = runProgram(correct, prelude)
    if env is None:
        return "prelude が通らない"  # Lean ではエラーの文を返す
    return pretty(reprTerm(recType(env, I, w), 0))


# ## 12. Lean の repr と Std.Format の書き写し（2 つめの #eval の出力を合わせるため）
#
# deriving Repr が作る形: 構成子 `C x y` は
#   Repr.addAppParen (group (nest (if prec >= max_prec then 1 else 2) ("C" ++ line ++ x ++ line ++ y))) prec
# addAppParen は prec >= max_prec のとき paren（= group (nest 1 ("(" ++ f ++ ")"))）で囲む。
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
    body: Format = FText(f"MiniLean.Ind.Term.{name}")
    for x in fields:
        body = fcat(body, FLine(), x)
    return addAppParen(FGroup(FNest(1 if prec >= max_prec else 2, body)), prec)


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
        print(f"MiniLean.Ind.Mutant.{m.name}")
        print(f"  合格させるテストで落ちた: {showList(posFailures(m))}")
        print(f"  落とさせるテストで通った: {showList(negFailures(m))}")

    print(showRec("Nat", 0))

    # ## 11. Lean の theorem に当たるもの
    assert posFailures(correct) == [] and negFailures(correct) == []
    # 厳密正値性を外すと、公理なしで Empty の要素が作れてしまう
    assert negFailures(noPositivity) == ["正でない帰納型から矛盾"]


if __name__ == "__main__":
    main()
