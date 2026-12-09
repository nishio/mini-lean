"""
Lean のサブセットを自作する、の step11: カーネルの細部（2026-12-09）。Details.lean を Python で書き写したもの。
実行: python3 details.py [書き出しのファイル]
  書き出しのファイルを渡さないと、同じディレクトリの prelude.ndjson を読む。作り方:
  leanexport Init.Prelude > prelude.ndjson （Lean 4.36.0 の toolchain に入っている）
解説: https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step11_%E3%82%AB%E3%83%BC%E3%83%8D%E3%83%AB%E3%81%AE%E7%B4%B0%E9%83%A8

step10（indices.py）からの違い
  - 項に 4 つの形を足した: let（Let）、構造体の射影（Proj）、数の値（NatLit）、文字列の値（StrLit）
  - let は中身に値を入れて計算する。射影は、構成子の形の値からフィールドを取り出す。命題から命題でないフィールドは射影できない
  - 数の値は Nat.succ を重ねた値と同じとみなし、Nat.add などは多倍長整数で計算する。文字列の値は String.ofList の形とみなす
  - 等しさに、関数の η（λ x, f x と f）と構造体の η（c ps p.1 … p.k と p）を足した
  - 変異は step11 の 5 つに入れ替えた（step10 の変異の切り替えは外した）
"""



from __future__ import annotations

import math
import sys
from dataclasses import dataclass
from enum import Enum, auto
from itertools import product

sys.setrecursionlimit(20000)


# ## 1. 宇宙の式・項・宣言・環境


@dataclass(frozen=True)
class LZero:
    pass


@dataclass(frozen=True)
class LSucc:
    a: Level


@dataclass(frozen=True)
class LMax:
    a: Level
    b: Level


@dataclass(frozen=True)
class LIMax:
    a: Level
    b: Level


@dataclass(frozen=True)
class LParam:
    n: str


Level = LZero | LSucc | LMax | LIMax | LParam


@dataclass(frozen=True)
class Var:
    i: int


@dataclass(frozen=True)
class Sort:
    u: Level  # Sort u。Sort 0 が Prop、Sort (u+1) が Type u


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
    us: tuple  # 当てはめる宇宙の並び（tuple[Level, ...]）


@dataclass(frozen=True)
class Let:
    t: Term  # let (x : t) := v; b
    v: Term
    b: Term


@dataclass(frozen=True)
class Proj:
    I: str   # 構造体 I の idx 番目のフィールドを、s から取り出す
    idx: int
    s: Term


@dataclass(frozen=True)
class NatLit:
    n: int   # 自然数の値（Nat.succ を重ねない形）


@dataclass(frozen=True)
class StrLit:
    s: str   # 文字列の値


Term = Var | Sort | Pi | Lam | App | Const | Let | Proj | NatLit | StrLit


class Kind(Enum):
    defn = auto()
    thm = auto()
    ax = auto()


@dataclass(frozen=True)
class Ind:
    """帰納型。構成子の名前を順に、型の引数の数"""
    ctors: tuple[str, ...]
    np: int = 0
    ni: int = 0


@dataclass(frozen=True)
class Ctor:
    """構成子。何番目か"""
    ind: str
    idx: int


@dataclass(frozen=True)
class Recur:
    """再帰子。large なら動機の宇宙を宇宙変数として持つ（どこへでも除去できる）。k なら K のような簡約をする"""
    ind: str
    large: bool
    k: bool = False


AnyKind = Kind | Ind | Ctor | Recur


@dataclass(frozen=True)
class Decl:
    name: str
    kind: AnyKind
    type: Term
    value: Term | None
    lparams: tuple[str, ...] = ()  # 宇宙変数の名前


@dataclass(frozen=True)
class IndDecl:
    """inductive 宣言の入力: 名前、宇宙変数、型の引数の数、添字の数、型（Π 型の引数… 添字…, Sort univ）、構成子の名前と型"""
    name: str
    lparams: tuple[str, ...]
    np: int
    ni: int
    type: Term
    ctors: list[tuple[str, Term]]


Item = Decl | IndDecl

# 環境。後から足した宣言が先頭
Env = list[Decl]


def env_get(env: Env, n: str) -> Decl | None:
    for d in env:
        if d.name == n:
            return d
    return None


def getD(l: list, i: int, default):
    return l[i] if 0 <= i < len(l) else default


# ## 2. わざと壊す場所（変異）


class Mutant(Enum):
    correct = auto()
    letNoValueCheck = auto()  # let の値の型を確かめない
    noEta = auto()            # 関数の η（λ x, f x と f が等しい）を入れない
    noStructEta = auto()      # 構造体の η を入れない（等しさでも ι 簡約でも）
    natLitOffByOne = auto()   # 数の値 n を Nat.succ n とほどく（1 つずれる）
    projFromProp = auto()     # 命題の構造体から、命題でないフィールドも射影できるとする


(correct, letNoValueCheck, noEta, noStructEta, natLitOffByOne, projFromProp) = Mutant


# ## 3. 宇宙の式を比べる
#
# 宇宙変数は 0 以上の数。宇宙変数ごとに「0 のとき」と「1 以上のとき」に分け、1 以上のときは
# u を succ u' に置き換える（u' は 0 以上）。分けた後は、どの部分も「いつも 0」か「いつも 1 以上」の
# どちらかに決まるので、imax u v は v がいつも 0 なら 0、そうでなければ max u v と計算できる。
# 計算した式は「max (定数 k、u + k、v + k …)」の形（nf）になり、大小は項ごとに比べられる。


def paramsOf(l: Level) -> list[str]:
    match l:
        case LZero():
            return []
        case LSucc(a):
            return paramsOf(a)
        case LMax(a, b) | LIMax(a, b):
            return paramsOf(a) + [p for p in paramsOf(b) if p not in paramsOf(a)]
        case LParam(n):
            return [n]
    raise AssertionError(l)


def substL(sub: dict, l: Level) -> Level:
    match l:
        case LZero():
            return l
        case LSucc(a):
            return LSucc(substL(sub, a))
        case LMax(a, b):
            return LMax(substL(sub, a), substL(sub, b))
        case LIMax(a, b):
            return LIMax(substL(sub, a), substL(sub, b))
        case LParam(n):
            return sub.get(n, l)
    raise AssertionError(l)


def nf(l: Level) -> list[tuple[str | None, int]]:
    """max の項の並び。(None, k) は定数 k、(u, k) は u + k"""
    match l:
        case LZero():
            return [(None, 0)]
        case LSucc(a):
            return [(p, k + 1) for p, k in nf(a)]
        case LMax(a, b):
            return nf(a) + nf(b)
        case LIMax(a, b):
            nb = nf(b)
            return [(None, 0)] if alwaysZero(nb) else nf(a) + nb
        case LParam(n):
            return [(n, 0)]
    raise AssertionError(l)


def alwaysZero(s: list[tuple[str | None, int]]) -> bool:
    return all(p is None and k == 0 for p, k in s)


def leqNF(s: list, t: list) -> bool:
    for p, k in s:
        if p is None:
            if not any(k2 >= k for _, k2 in t):
                return False
        elif not any(p2 == p and k2 >= k for p2, k2 in t):
            return False
    return True


def cases(m: Mutant, ps: list[str]) -> list[dict]:
    """宇宙変数ごとに 0 か 1 以上かを決めた、全部の場合"""
    return [{p: (LZero() if z else LSucc(LParam(p))) for p, z in zip(ps, zs)}
            for zs in product([True, False], repeat=len(ps))]


def leqL(m: Mutant, a: Level, b: Level) -> bool:
    ps = paramsOf(LMax(a, b))
    return all(leqNF(nf(substL(c, a)), nf(substL(c, b))) for c in cases(m, ps))


def eqL(m: Mutant, a: Level, b: Level) -> bool:
    return leqL(m, a, b) and leqL(m, b, a)


def isZero(m: Mutant, l: Level) -> bool:
    return leqL(m, l, LZero())


def isNotZero(m: Mutant, l: Level) -> bool:
    return leqL(m, LSucc(LZero()), l)


def lit(n: int) -> Level:
    l: Level = LZero()
    for _ in range(n):
        l = LSucc(l)
    return l


# ## 4. 番号のずらしと代入、宇宙の当てはめ


def shift(d: int, c: int, t: Term) -> Term:
    match t:
        case Var(i):
            return Var(i) if i < c else Var(max(0, i + d))
        case Sort(_) | Const(_, _) | NatLit(_) | StrLit(_):
            return t
        case Pi(a, b):
            return Pi(shift(d, c, a), shift(d, c + 1, b))
        case Lam(a, b):
            return Lam(shift(d, c, a), shift(d, c + 1, b))
        case App(f, x):
            return App(shift(d, c, f), shift(d, c, x))
        case Let(ty, v, b):
            return Let(shift(d, c, ty), shift(d, c, v), shift(d, c + 1, b))
        case Proj(I, k, s):
            return Proj(I, k, shift(d, c, s))
    raise AssertionError(t)


def subst(j: int, s: Term, t: Term) -> Term:
    match t:
        case Var(i):
            return s if i == j else Var(i)
        case Sort(_) | Const(_, _) | NatLit(_) | StrLit(_):
            return t
        case Pi(a, b):
            return Pi(subst(j, s, a), subst(j + 1, shift(1, 0, s), b))
        case Lam(a, b):
            return Lam(subst(j, s, a), subst(j + 1, shift(1, 0, s), b))
        case App(f, x):
            return App(subst(j, s, f), subst(j, s, x))
        case Let(ty, v, b):
            return Let(subst(j, s, ty), subst(j, s, v), subst(j + 1, shift(1, 0, s), b))
        case Proj(I, k, x):
            return Proj(I, k, subst(j, s, x))
    raise AssertionError(t)


def instUniv(ps: tuple, us: tuple, t: Term) -> Term:
    """宇宙変数 ps に宇宙の式 us を当てはめる"""
    sub = dict(zip(ps, us))
    if not sub:
        return t

    def go(t: Term) -> Term:
        match t:
            case Var(_) | NatLit(_) | StrLit(_):
                return t
            case Sort(u):
                return Sort(substL(sub, u))
            case Const(n, vs):
                return Const(n, tuple(substL(sub, v) for v in vs))
            case Pi(a, b):
                return Pi(go(a), go(b))
            case Lam(a, b):
                return Lam(go(a), go(b))
            case App(f, x):
                return App(go(f), go(x))
            case Let(ty, v, b):
                return Let(go(ty), go(v), go(b))
            case Proj(I, k, s):
                return Proj(I, k, go(s))
        raise AssertionError(t)
    return go(t)


def univParamsOf(t: Term, out: list[str]) -> None:
    """項に出てくる宇宙変数を集める（宣言していない宇宙変数を見つけるため）"""
    match t:
        case Sort(u):
            out += [p for p in paramsOf(u) if p not in out]
        case Const(_, vs):
            for v in vs:
                out += [p for p in paramsOf(v) if p not in out]
        case Pi(a, b) | Lam(a, b):
            univParamsOf(a, out)
            univParamsOf(b, out)
        case App(f, x):
            univParamsOf(f, out)
            univParamsOf(x, out)
        case Let(ty, v, b):
            univParamsOf(ty, out)
            univParamsOf(v, out)
            univParamsOf(b, out)
        case Proj(_, _, s):
            univParamsOf(s, out)
        case _:
            pass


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
        case Var(_) | Sort(_) | NatLit(_) | StrLit(_):
            return False
        case Pi(a, b):
            return mentions(n, a) or mentions(n, b)
        case Lam(a, b):
            return mentions(n, a) or mentions(n, b)
        case App(a, b):
            return mentions(n, a) or mentions(n, b)
        case Let(ty, v, b):
            return mentions(n, ty) or mentions(n, v) or mentions(n, b)
        case Proj(I, _, s):
            return I == n or mentions(n, s)
    raise AssertionError(t)


def isConst(n: str, t: Term) -> bool:
    match t:
        case Const(m, _):
            return m == n
        case _:
            return False


# ## 5. 構成子の引数の分類と、厳密正値性
#
# 構成子の引数の型は次のどれか。
#   - plain: 帰納型を含まない
#   - direct: 帰納型そのもの（`cons : α → List α → List α` の 2 つめの引数 `List α`）
#   - func: `Π (x1 : B1) … (xn : Bn), I …` で、B に帰納型を含まない（無限に枝分かれする木）
#   - bad: それ以外で帰納型を含む（`(Bad → Empty) → Bad` の引数）。厳密正値性を破る
# step9 から、帰納型は型の引数を受け取った形（`List α`）で出てくる。頭が I で、引数に I を含まなければよい。
# 型の引数がそのまま当たっているか（`List Nat` になっていないか）は、宣言を足すときに別に調べる（uniformAt）。


class ArgKind(Enum):
    plain = auto()
    direct = auto()
    func = auto()
    bad = auto()


def classify(I: str, a: Term) -> ArgKind:
    if not mentions(I, a):
        return ArgKind.plain
    bs, r = unpi(a)
    h, xs = spine(r)
    if isConst(I, h) and all(not mentions(I, x) for x in xs) and all(not mentions(I, b) for b in bs):
        return ArgKind.direct if not bs else ArgKind.func
    return ArgKind.bad


def paramVars(np_: int, depth: int) -> list[Term]:
    """型の引数 p_0 … p_{np-1} を、その内側に depth 個の束縛がある所から指す番号"""
    return [Var(depth + np_ - 1 - j) for j in range(np_)]


def uniformAt(I: str, np_: int, depth: int, a: Term) -> bool:
    """a の中の帰納型 I が、型の引数をそのまま当てた形 `I p_0 … p_{np-1} …` で出ているか（後ろの添字は何でもよい）"""
    bs, r = unpi(a)
    h, xs = spine(r)
    if not isConst(I, h):
        return True
    return xs[:np_] == paramVars(np_, depth + len(bs))


# ## 6. 再帰子の型を作る
#
# 型の引数 ps（np 個）と添字 is（ni 個）を持つ帰納型の再帰子（Lean と同じ並び）:
# `I.rec.{w, us} : Π (ps…), Π (motive : Π (is…), I ps is → Sort w), minor_0 → … → minor_{n-1} →
#                   Π (is…), Π (t : I ps is), motive is t`
# 動機は添字も受け取る。構成子 `c : Π (ps…), Π (a1 : A1) … (ak : Ak), I ps e1 … e_ni` の場合（minor）は
# `Π (a1 : A1) … (ak : Ak), Π (帰納法の仮定 …), motive e1 … e_ni (c ps a1 … ak)`。
# 帰納法の仮定は、再帰するフィールド a : I ps e'（関数の形なら Π bs, I ps e'）について `motive e' a`。


def stripPis(n: int, t: Term) -> Term:
    """外側の Π を n 個はがした中身（はがした束縛は、中身の 0 … n-1 番として残る）"""
    for _ in range(n):
        match t:
            case Pi(_, b):
                t = b
            case _:
                return t
    return t


def minorType(m: Mutant, I: str, c: str, fields: Term, i: int, indUs: tuple, np_: int) -> Term:
    """i 番目の構成子の場合の型。fields は構成子の型から型の引数の Π をはがしたもの。
    外側に（型の引数、）motive、前の場合 i 個が束縛されている"""
    args, res = unpi(fields)
    args = [stripAnnotation(a) for a in args]
    k = len(args)
    resIdx = spine(res)[1][np_:]   # 構成子の結果の添字 e1 … e_ni（k 個のフィールドの内側）
    # 再帰する引数の位置
    recs = [p for p in range(k)
            if p < len(args) and classify(I, args[p]) in (ArgKind.direct, ArgKind.func)]
    R = len(recs)

    # 帰納法の仮定の型（r 個目。k 個の引数と r 個の仮定の内側で書く）
    def ihType(r: int, p: int) -> Term:
        a = args[p] if p < len(args) else Sort(LZero())
        bs, ar = unpi(shift(max(0, k - p) + r, 0, a))
        n = len(bs)
        idx = spine(ar)[1][np_:]
        return piAll(bs, ap(Var(i + k + r + n), idx + [ap(Var(max(0, k - 1 - p) + r + n), vars_(n))]))

    ihs = [ihType(r, getD(recs, r, 0)) for r in range(R)]
    ps = paramVars(np_, k + R + i + 1)
    idx = [shift(R, 0, e) for e in resIdx]
    result = ap(Var(i + k + R), idx + [ap(Const(c, indUs), ps + vars_(k + R)[:k])])
    return piAll(args, piAll(ihs, result))


def ctorsOf(env: Env, I: str) -> list[str]:
    d = env_get(env, I)
    if d is not None and isinstance(d.kind, Ind):
        return list(d.kind.ctors)
    return []


def numParams(env: Env, I: str) -> int:
    d = env_get(env, I)
    if d is not None and isinstance(d.kind, Ind):
        return d.kind.np
    return 0


def numIndices(env: Env, I: str) -> int:
    d = env_get(env, I)
    if d is not None and isinstance(d.kind, Ind):
        return d.kind.ni
    return 0


def ctorType(env: Env, c: str, indUs: tuple) -> Term:
    """構成子の型に、帰納型の宇宙を当てはめたもの"""
    d = env_get(env, c)
    return instUniv(d.lparams, indUs, d.type) if d is not None else Sort(LZero())


def recDecl(env: Env, I: str) -> Recur | None:
    r = env_get(env, I + ".rec")
    return r.kind if r is not None and isinstance(r.kind, Recur) else None


def recArity(env: Env, I: str) -> int:
    """再帰子が受け取る宇宙の数"""
    d = env_get(env, I)
    r = recDecl(env, I)
    n = len(d.lparams) if d is not None else 0
    return n + 1 if r is not None and r.large else n


def recLevels(env: Env, I: str, us: tuple) -> tuple[Level, tuple]:
    """再帰子に当てはめた宇宙を、動機の宇宙と帰納型の宇宙に分ける"""
    r = recDecl(env, I)
    if r is not None and r.large:
        return (us[0] if us else LZero()), tuple(us[1:])
    return LZero(), tuple(us)


# Lean は再帰子を作るとき、型の引数とフィールドの型の外側にある印を外す。`outParam T`・`semiOutParam T` は T に、
# 既定値つきの引数の印 `optParam T d`・`autoParam T s` も T にする
# （step9 で型の引数の 29 個、step11 でフィールドの `optParam`（Lean.SourceInfo・Lean.ParserDescr）を確かめた）
ANNOTATIONS = {"outParam": 1, "semiOutParam": 1, "optParam": 2, "autoParam": 2}


def stripAnnotation(t: Term) -> Term:
    h, xs = spine(t)
    if isinstance(h, Const) and ANNOTATIONS.get(h.n) == len(xs):
        return stripAnnotation(xs[0])
    return t


def recType(m: Mutant, env: Env, I: str, us: tuple) -> Term:
    w, indUs = recLevels(env, I, us)
    d = env_get(env, I)
    np_ = numParams(env, I)
    ni = numIndices(env, I)
    allBs = unpi(instUniv(d.lparams, indUs, d.type))[0] if d is not None else []
    pts = [stripAnnotation(a) for a in allBs[:np_]]
    its = allBs[np_:np_ + ni]          # 添字の型（型の引数と、前の添字の内側）
    cs = ctorsOf(env, I)
    n = len(cs)
    minors = []
    for i in range(n):
        c = getD(cs, i, "")
        fields = shift(1 + i, 0, stripPis(np_, ctorType(env, c, indUs)))
        minors.append(minorType(m, I, c, fields, i, indUs, np_))
    motive = piAll(its, Pi(ap(Const(I, indUs), paramVars(np_, ni) + vars_(ni)), Sort(w)))
    its2 = [shift(1 + n, j, a) for j, a in enumerate(its)]
    major = piAll(its2, Pi(ap(Const(I, indUs), paramVars(np_, 1 + n + ni) + vars_(ni)),
                           ap(Var(n + ni + 1), vars_(ni + 1))))
    return piAll(pts, Pi(motive, piAll(minors, major)))


# ## 7. ι 簡約と、K のような簡約
#
# `I.rec ps motive minor_0 … minor_{n-1} is (c_i ps' a1 … ak)` を
# `minor_i a1 … ak (帰納法の仮定 …)` に置き換える。構成子の型の引数 ps' は読み飛ばす。
# 帰納法の仮定は、再帰子を同じ ps で、フィールドの添字 e' を渡してもう一度呼んだもの。
# K のような簡約: Prop に入り、構成子が 1 つでフィールドを持たない帰納型（Eq など）では、
# 値が構成子の形でなくても、その型が構成子の型と等しければ、値を構成子に置き換えて計算を進める。


def instArgs(t: Term, as_: list[Term]) -> Term:
    """構成子の i 番目の引数の型に、実際の引数 a_0 … a_{i-1} を入れる"""
    for j in reversed(range(len(as_))):
        t = inst(t, shift(j, 0, getD(as_, j, Sort(LZero()))))
    return t


def iotaStep(m: Mutant, env: Env, I: str, us: tuple, args: list[Term], major: Term) -> Term | None:
    cs = ctorsOf(env, I)
    n = len(cs)
    np_ = numParams(env, I)
    ps = args[:np_]
    motive = getD(args, np_, Sort(LZero()))
    minors = args[np_ + 1:][:n]
    _, indUs = recLevels(env, I, us)
    match spine(major):
        case (Const(c, _), cargs):
            d = env_get(env, c)
            match d:
                case Decl(_, Ctor(I2, i), _, _, _):
                    if I2 != I:
                        return None
                    atys, _ = unpi(ctorType(env, c, indUs))
                    if len(cargs) != len(atys):
                        return None
                    minor = getD(minors, i, Sort(LZero()))

                    def recApp(shiftBy: int, idx: list[Term], x: Term) -> Term:
                        return ap(Const(I + ".rec", us),
                                  [shift(shiftBy, 0, t) for t in [*ps, motive, *minors]] + idx + [x])

                    ihs = []
                    for p in range(np_, len(atys)):
                        a = getD(atys, p, Sort(LZero()))
                        x = getD(cargs, p, Sort(LZero()))
                        match classify(I, a):
                            case ArgKind.direct:
                                idx = spine(instArgs(a, cargs[:p]))[1][np_:]
                                ihs.append(recApp(0, idx, x))
                            case ArgKind.func:
                                bs, ar = unpi(instArgs(a, cargs[:p]))
                                k = len(bs)
                                idx = spine(ar)[1][np_:]
                                ihs.append(lamAll(bs, recApp(k, idx, ap(shift(k, 0, x), vars_(k)))))
                            case _:
                                pass
                    return ap(minor, cargs[np_:] + ihs)
                case _:
                    return None
        case _:
            return None


# ## 8b. 数の値と文字列の値
#
# 数の値 `NatLit n` は Nat.succ を n 回重ねた値と同じものとして扱う。必要なときだけ 1 段ほどく（natLitToCtor）。
# カーネルは、足し算などの決まった関数を数の値どうしに当てると、定義を展開せずに多倍長整数で計算する（reduceNat）。
# 文字列の値 `StrLit s` は、文字の並びから文字列を作る `String.ofList [c1, c2, …]` と同じものとして扱う。

NAT_BINOPS = {
    "Nat.add": lambda a, b: a + b,
    "Nat.sub": lambda a, b: max(0, a - b),
    "Nat.mul": lambda a, b: a * b,
    "Nat.div": lambda a, b: a // b if b != 0 else 0,
    "Nat.mod": lambda a, b: a % b if b != 0 else a,
    "Nat.gcd": lambda a, b: math.gcd(a, b),
    "Nat.land": lambda a, b: a & b,
    "Nat.lor": lambda a, b: a | b,
    "Nat.xor": lambda a, b: a ^ b,
    "Nat.shiftLeft": lambda a, b: a << b,
    "Nat.shiftRight": lambda a, b: a >> b,
    "Nat.pow": lambda a, b: a ** b,
}
NAT_PREDS = {"Nat.beq": lambda a, b: a == b, "Nat.ble": lambda a, b: a <= b}


def natLitToCtor(m: Mutant, t: NatLit) -> Term:
    """数の値を 1 段ほどく: 0 は Nat.zero、n + 1 は Nat.succ n"""
    if t.n == 0:
        return Const("Nat.zero", ())
    return App(Const("Nat.succ", ()), NatLit(t.n if m == natLitOffByOne else t.n - 1))


def strLitToCtor(t: StrLit) -> Term:
    """文字列の値を String.ofList [Char.ofNat c1, …] にする"""
    char = Const("Char", ())
    lst: Term = App(Const("List.nil", (LZero(),)), char)
    for ch in reversed(t.s):
        lst = ap(Const("List.cons", (LZero(),)), [char, App(Const("Char.ofNat", ()), NatLit(ord(ch))), lst])
    return App(Const("String.ofList", ()), lst)


def natValue(t: Term) -> int | None:
    match t:
        case NatLit(n):
            return n
        case Const("Nat.zero", _):
            return 0
        case _:
            return None


def reduceNat(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term) -> Term | None:
    """Nat.add などを数の値どうしに当てたもの（と、数の値に当てた Nat.succ）を、定義を展開せずに計算する"""
    h, args = spine(t)
    if isinstance(h, Const) and h.n == "Nat.succ" and len(args) == 1:
        a = natValue(whnf(m, env, fuel, ctx, args[0]))
        return NatLit(a + 1) if a is not None else None
    if not isinstance(h, Const) or len(args) != 2 or (h.n not in NAT_BINOPS and h.n not in NAT_PREDS):
        return None
    a = natValue(whnf(m, env, fuel, ctx, args[0]))
    b = natValue(whnf(m, env, fuel, ctx, args[1]))
    if a is None or b is None:
        return None
    if h.n == "Nat.pow" and b > 2 ** 24:
        return None
    if h.n in NAT_PREDS:
        return Const("Bool.true" if NAT_PREDS[h.n](a, b) else "Bool.false", ())
    return NatLit(NAT_BINOPS[h.n](a, b))


def structLike(env: Env, I: str) -> bool:
    """構成子が 1 つで添字の無い帰納型（構造体）か"""
    d = env_get(env, I)
    return d is not None and isinstance(d.kind, Ind) and len(d.kind.ctors) == 1 and d.kind.ni == 0


# ## 8c. 計算


def recInfo(env: Env, t: Term) -> tuple[str, tuple] | None:
    match t:
        case Const(n, us):
            d = env_get(env, n)
            if d is not None and isinstance(d.kind, Recur):
                return d.kind.ind, us
            return None
        case _:
            return None


def toCtorWhenK(m: Mutant, env: Env, fuel: int, ctx: list[Term], I: str, major: Term) -> Term:
    """K のような簡約: 値 major の型が I ps is で、それが構成子 c ps の型と等しければ、c ps を返す"""
    r = recDecl(env, I)
    if r is None or not r.k:
        return major
    try:
        ty = whnf(m, env, fuel, ctx, inferOnly(m, env, fuel, ctx, major))
    except TypeCheckError:
        return major
    h, xs = spine(ty)
    np_ = numParams(env, I)
    if not isinstance(h, Const) or h.n != I or len(xs) != np_ + numIndices(env, I):
        return major
    cand = ap(Const(ctorsOf(env, I)[0], h.us), xs[:np_])
    try:
        cty = inferOnly(m, env, fuel, ctx, cand)
    except TypeCheckError:
        return major
    return cand if isDefEq(m, env, fuel, ctx, ty, cty) else major


def toCtorWhenStruct(m: Mutant, env: Env, fuel: int, ctx: list[Term], I: str, major: Term) -> Term:
    """構造体の η を ι 簡約に使う: 値 major の型が構造体 I ps なら、major を c ps major.1 … major.k とみなす。
    命題の構造体には使わない"""
    if m == noStructEta or not structLike(env, I):
        return major
    try:
        ty = whnf(m, env, fuel, ctx, inferOnly(m, env, fuel, ctx, major))
    except TypeCheckError:
        return major
    h, xs = spine(ty)
    np_ = numParams(env, I)
    if not isinstance(h, Const) or h.n != I or len(xs) != np_:
        return major
    d = env_get(env, I)
    body = unpi(instUniv(d.lparams, h.us, d.type))[1]
    if isinstance(body, Sort) and isZero(m, body.u):
        return major
    c = ctorsOf(env, I)[0]
    k = len(unpi(ctorType(env, c, h.us))[0]) - np_
    return ap(Const(c, h.us), xs + [Proj(I, j, major) for j in range(k)])


def whnf(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term) -> Term:
    if fuel == 0:
        return t
    f1 = fuel - 1
    match t:
        case App(f, x):
            r = reduceNat(m, env, f1, ctx, t)
            if r is not None:
                return r
            match whnf(m, env, f1, ctx, f):
                case Lam(_, b):
                    return whnf(m, env, f1, ctx, inst(b, x))
                case f2:
                    t2 = App(f2, x)
                    h, args = spine(t2)
                    info = recInfo(env, h)
                    if info is None:
                        return t2
                    I, us = info
                    if len(args) != numParams(env, I) + len(ctorsOf(env, I)) + numIndices(env, I) + 2:
                        return t2
                    major = whnf(m, env, f1, ctx, x)
                    if isinstance(major, NatLit):
                        major = natLitToCtor(m, major)
                    elif isinstance(major, StrLit):
                        major = whnf(m, env, f1, ctx, strLitToCtor(major))
                    r = iotaStep(m, env, I, us, args, major)
                    if r is None:
                        major = toCtorWhenK(m, env, f1, ctx, I, major)
                        r = iotaStep(m, env, I, us, args, major)
                    if r is None:
                        major = toCtorWhenStruct(m, env, f1, ctx, I, major)
                        r = iotaStep(m, env, I, us, args, major)
                    if r is None:
                        return t2
                    return whnf(m, env, f1, ctx, r)
        case Let(_, v, b):
            return whnf(m, env, f1, ctx, inst(b, v))
        case Proj(I, k, s):
            s2 = whnf(m, env, f1, ctx, s)
            if isinstance(s2, StrLit):
                s2 = whnf(m, env, f1, ctx, strLitToCtor(s2))
            h, args = spine(s2)
            np_ = numParams(env, I)
            if isinstance(h, Const) and h.n in ctorsOf(env, I) and np_ + k < len(args):
                return whnf(m, env, f1, ctx, args[np_ + k])
            return t
        case Const(n, us):
            d = env_get(env, n)
            if d is not None and d.kind == Kind.defn and d.value is not None:
                v = instUniv(d.lparams, us, d.value)
                return whnf(m, env, f1, ctx, v)
            return t
        case _:
            return t


class TypeCheckError(Exception):
    pass


def asSortW(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term) -> Level:
    match whnf(m, env, fuel, ctx, t):
        case Sort(u):
            return u
        case _:
            raise TypeCheckError("型でないもの")


def constType(m: Mutant, env: Env, n: str, us: tuple) -> Term:
    """定数の型に宇宙を当てはめたもの。宇宙の数は確かめない"""
    d = env_get(env, n)
    if d is None:
        raise TypeCheckError(f"知らない名前 {n}")
    if isinstance(d.kind, Recur):
        return recType(m, env, d.kind.ind, us)
    return instUniv(d.lparams, us, d.type)


def arity(env: Env, n: str) -> int:
    d = env_get(env, n)
    if d is not None and isinstance(d.kind, Recur):
        return recArity(env, d.kind.ind)
    return len(d.lparams) if d is not None else 0


# ## 9. 検査せずに型だけを求める（inferOnly）


def projType(m: Mutant, env: Env, fuel: int, ctx: list[Term], I: str, k: int, s: Term, ts: Term,
             check: bool) -> Term:
    """s : ts のとき、構造体 I の k 番目のフィールドの型。前のフィールドは射影で置き換える"""
    ty = whnf(m, env, fuel, ctx, ts)
    h, xs = spine(ty)
    np_ = numParams(env, I)
    if not isinstance(h, Const) or h.n != I or not structLike(env, I) or len(xs) != np_:
        raise TypeCheckError(f"{I} の射影を、{I} でないものに当てた")
    cty = ctorType(env, ctorsOf(env, I)[0], h.us)
    for p in xs:
        match whnf(m, env, fuel, ctx, cty):
            case Pi(_, b):
                cty = inst(b, p)
            case _:
                raise TypeCheckError("構成子の型の形がおかしい")
    for j in range(k):
        match whnf(m, env, fuel, ctx, cty):
            case Pi(_, b):
                cty = inst(b, Proj(I, j, s))
            case _:
                raise TypeCheckError(f"{I} の射影の番号が大きすぎる")
    match whnf(m, env, fuel, ctx, cty):
        case Pi(a, _):
            fieldTy = a
        case _:
            raise TypeCheckError(f"{I} の射影の番号が大きすぎる")
    if check and m != projFromProp:
        d = env_get(env, I)
        body = unpi(instUniv(d.lparams, h.us, d.type))[1]
        if isinstance(body, Sort) and isZero(m, body.u):
            sf = whnf(m, env, fuel, ctx, inferOnly(m, env, fuel, ctx, fieldTy))
            if not (isinstance(sf, Sort) and isZero(m, sf.u)):
                raise TypeCheckError(f"命題 {I} から、命題でないフィールドを射影した")
    return fieldTy


def inferOnly(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term) -> Term:
    match t:
        case Var(i):
            if i < len(ctx):
                return shift(i + 1, 0, ctx[i])
            raise TypeCheckError("束縛されていない変数")
        case Sort(u):
            return Sort(LSucc(u))
        case Pi(a, b):
            u = asSortW(m, env, fuel, ctx, inferOnly(m, env, fuel, ctx, a))
            v = asSortW(m, env, fuel, [a, *ctx], inferOnly(m, env, fuel, [a, *ctx], b))
            return Sort(LIMax(u, v))
        case Lam(a, b):
            tb = inferOnly(m, env, fuel, [a, *ctx], b)
            return Pi(a, tb)
        case App(f, x):
            tf = inferOnly(m, env, fuel, ctx, f)
            match whnf(m, env, fuel, ctx, tf):
                case Pi(_, b):
                    return inst(b, x)
                case _:
                    raise TypeCheckError("関数でないものに適用した")
        case Const(n, us):
            return constType(m, env, n, us)
        case Let(_, v, b):
            return inferOnly(m, env, fuel, ctx, inst(b, v))
        case Proj(I, k, s):
            return projType(m, env, fuel, ctx, I, k, s, inferOnly(m, env, fuel, ctx, s), False)
        case NatLit(_):
            return Const("Nat", ())
        case StrLit(_):
            return Const("String", ())
    raise AssertionError(t)


def proofType(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term) -> Term | None:
    """t が証明なら（型の型が Prop なら）、その型を返す"""
    try:
        ty = inferOnly(m, env, fuel, ctx, t)
        s = inferOnly(m, env, fuel, ctx, ty)
    except TypeCheckError:
        return None
    match whnf(m, env, fuel, ctx, s):
        case Sort(u) if isZero(m, u):
            return ty
        case _:
            return None


# ## 10. 等しさ（宇宙は式として比べる）


def isDefEq(m: Mutant, env: Env, fuel: int, ctx: list[Term], s: Term, t: Term) -> bool:
    if fuel == 0:
        return False
    if s == t:
        return True
    f = fuel - 1
    match proofType(m, env, f, ctx, s), proofType(m, env, f, ctx, t):
        case ts, tt if ts is not None and tt is not None:
            if isDefEq(m, env, f, ctx, ts, tt):
                return True
        case _:
            pass
    s2, t2 = whnf(m, env, f, ctx, s), whnf(m, env, f, ctx, t)
    match s2, t2:
        case Var(i), Var(j):
            if i == j:
                return True
        case Sort(u), Sort(v):
            return eqL(m, u, v)
        case Const(a, us), Const(b, vs):
            if a == b and len(us) == len(vs) and all(eqL(m, u, v) for u, v in zip(us, vs)):
                return True
        case Pi(a, b), Pi(a2, b2):
            return isDefEq(m, env, f, ctx, a, a2) and isDefEq(m, env, f, [a, *ctx], b, b2)
        case Lam(a, b), Lam(a2, b2):
            return isDefEq(m, env, f, ctx, a, a2) and isDefEq(m, env, f, [a, *ctx], b, b2)
        case App(g, x), App(g2, x2):
            if isDefEq(m, env, f, ctx, g, g2) and isDefEq(m, env, f, ctx, x, x2):
                return True
        case Proj(I, k, x), Proj(I2, k2, y):
            if I == I2 and k == k2 and isDefEq(m, env, f, ctx, x, y):
                return True
        case NatLit(a), NatLit(b):
            return a == b
        case StrLit(a), StrLit(b):
            return a == b
        case _:
            pass
    return defEqFallback(m, env, f, ctx, s2, t2) or defEqFallback(m, env, f, ctx, t2, s2)


def defEqFallback(m: Mutant, env: Env, f: int, ctx: list[Term], s: Term, t: Term) -> bool:
    """形がそろわないときに試す: 数と文字列の値をほどく、関数の η、構造体の η"""
    if isinstance(s, NatLit) and not isinstance(t, NatLit):
        return isDefEq(m, env, f, ctx, natLitToCtor(m, s), t)
    if isinstance(s, StrLit) and not isinstance(t, StrLit):
        return isDefEq(m, env, f, ctx, strLitToCtor(s), t)
    # 関数の η: λ x, b と t は、b と t x が等しければ等しい
    if m != noEta and isinstance(s, Lam) and not isinstance(t, Lam):
        return isDefEq(m, env, f, [s.a, *ctx], s.b, App(shift(1, 0, t), Var(0)))
    # 構造体の η: c ps a1 … ak と t は、各 aj と「t の j 番目の射影」が等しければ等しい
    if m != noStructEta:
        h, args = spine(s)
        if isinstance(h, Const):
            d = env_get(env, h.n)
            if d is not None and isinstance(d.kind, Ctor) and structLike(env, d.kind.ind):
                I = d.kind.ind
                np_ = numParams(env, I)
                try:
                    tt = whnf(m, env, f, ctx, inferOnly(m, env, f, ctx, t))
                except TypeCheckError:
                    return False
                th, _ = spine(tt)
                if isinstance(th, Const) and th.n == I and len(args) > np_:
                    return all(isDefEq(m, env, f, ctx, a, Proj(I, j, t)) for j, a in enumerate(args[np_:]))
    return False


def fits(m: Mutant, env: Env, fuel: int, ctx: list[Term], actual: Term, expected: Term) -> bool:
    """型 actual の値を、型 expected の所に置けるか。Lean では等しいときだけ（累積しない）"""
    return isDefEq(m, env, fuel, ctx, actual, expected)


# ## 11. どこへ除去できるか
#
# 入る宇宙がいつも 1 以上の帰納型は、どこへでも除去できる。0（Prop）になりうる帰納型は、
# 部分単一（構成子が無いか、構成子が 1 つで引数が全部証明）のときだけ、どこへでも除去できる。
# Lean の再帰子では、これが「動機の宇宙を宇宙変数として持つか」に表れる。


def argsAllProp(m: Mutant, env: Env, fuel: int, ctx: list[Term], as_: list[Term]) -> bool:
    if not as_:
        return True
    a, rest = as_[0], as_[1:]
    try:
        s = inferOnly(m, env, fuel, ctx, a)
    except TypeCheckError:
        isProp = False
    else:
        match whnf(m, env, fuel, ctx, s):
            case Sort(u) if isZero(m, u):
                isProp = True
            case _:
                isProp = False
    return isProp and argsAllProp(m, env, fuel, [a, *ctx], rest)


def largeElim(m: Mutant, env: Env, fuel: int, i: IndDecl, univ: Level, pts: list[Term]) -> bool:
    """Prop に入りうる帰納型は、構成子が無いか、構成子が 1 つで、フィールドがどれも
    証明か、結果の添字にそのまま出てくるときだけ、どこへでも除去できる"""
    if isNotZero(m, univ):
        return True
    match i.ctors:
        case []:
            return True
        case [(_, cty)]:
            bs, res = unpi(cty)
            fs = bs[i.np:]
            k = len(fs)
            resIdx = spine(res)[1][i.np:]
            ctx = list(reversed(pts))
            for p, a in enumerate(fs):
                inIdx = Var(k - 1 - p) in resIdx
                if not inIdx and not argsAllProp(m, env, fuel, ctx, [a]):
                    return False
                ctx = [a, *ctx]
            return True
        case _:
            return False


def mentionsVar(i: int, t: Term) -> bool:
    match t:
        case Var(j):
            return i == j
        case Pi(a, b) | Lam(a, b):
            return mentionsVar(i, a) or mentionsVar(i + 1, b)
        case Let(ty, v, b):
            return mentionsVar(i, ty) or mentionsVar(i, v) or mentionsVar(i + 1, b)
        case Proj(_, _, s):
            return mentionsVar(i, s)
        case App(f, x):
            return mentionsVar(i, f) or mentionsVar(i, x)
        case _:
            return False


# ## 12. 型検査


def infer(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term) -> Term:
    match t:
        case Var(i):
            if i < len(ctx):
                return shift(i + 1, 0, ctx[i])
            raise TypeCheckError("束縛されていない変数")
        case Sort(u):
            return Sort(LSucc(u))
        case Pi(a, b):
            u = asSortW(m, env, fuel, ctx, infer(m, env, fuel, ctx, a))
            v = asSortW(m, env, fuel, [a, *ctx], infer(m, env, fuel, [a, *ctx], b))
            return Sort(LIMax(u, v))
        case Lam(a, b):
            asSortW(m, env, fuel, ctx, infer(m, env, fuel, ctx, a))
            tb = infer(m, env, fuel, [a, *ctx], b)
            return Pi(a, tb)
        case App(f, x):
            tf = infer(m, env, fuel, ctx, f)
            tx = infer(m, env, fuel, ctx, x)
            match whnf(m, env, fuel, ctx, tf):
                case Pi(a, b):
                    if fits(m, env, fuel, ctx, tx, a):
                        return inst(b, x)
                    raise TypeCheckError("引数の型が合わない")
                case _:
                    raise TypeCheckError("関数でないものに適用した")
        case Const(n, us):
            if env_get(env, n) is None:
                raise TypeCheckError(f"知らない名前 {n}")
            if len(us) != arity(env, n):
                raise TypeCheckError(f"{n} に当てはめた宇宙の数が合わない")
            return constType(m, env, n, us)
        case Let(ty, v, b):
            asSortW(m, env, fuel, ctx, infer(m, env, fuel, ctx, ty))
            tv = infer(m, env, fuel, ctx, v)
            if m != letNoValueCheck and not fits(m, env, fuel, ctx, tv, ty):
                raise TypeCheckError("let の値の型が合わない")
            return infer(m, env, fuel, ctx, inst(b, v))
        case Proj(I, k, s):
            return projType(m, env, fuel, ctx, I, k, s, infer(m, env, fuel, ctx, s), True)
        case NatLit(_):
            return Const("Nat", ())
        case StrLit(_):
            return Const("String", ())
    raise AssertionError(t)


# ## 13. 宣言を足す

fuel = 1000


def checkUnivParams(lparams: tuple, ts: list[Term], name: str) -> None:
    used: list[str] = []
    for t in ts:
        univParamsOf(t, used)
    for p in used:
        if p not in lparams:
            raise TypeCheckError(f"{name} に宣言していない宇宙変数 {p} がある")


def addDecl(m: Mutant, env: Env, d: Decl) -> Env:
    if env_get(env, d.name) is not None:
        raise TypeCheckError(f"{d.name} はもうある")
    checkUnivParams(d.lparams, [d.type] + ([d.value] if d.value is not None else []), d.name)
    asSortW(m, env, fuel, [], infer(m, env, fuel, [], d.type))
    match d.kind, d.value:
        case Kind.ax, None:
            pass
        case _, v if v is not None:
            tv = infer(m, env, fuel, [], v)
            if not fits(m, env, fuel, [], tv, d.type):
                raise TypeCheckError(f"{d.name} の値の型が合わない")
        case _:
            raise TypeCheckError("宣言の形がおかしい")
    return [d, *env]


def addInd(m: Mutant, env: Env, i: IndDecl) -> Env:
    names = [i.name, i.name + ".rec", *(c for c, _ in i.ctors)]
    for n in names:
        if env_get(env, n) is not None:
            raise TypeCheckError(f"{n} はもうある")
    checkUnivParams(i.lparams, [i.type] + [cty for _, cty in i.ctors], i.name)
    asSortW(m, env, fuel, [], infer(m, env, fuel, [], i.type))
    allBs, body = unpi(i.type)
    if len(allBs) != i.np + i.ni:
        raise TypeCheckError(f"{i.name} の型が、型の引数と添字の後で Sort になっていない")
    pts = allBs[:i.np]
    match body:
        case Sort(univ):
            pass
        case _:
            raise TypeCheckError(f"{i.name} の型が、型の引数と添字の後で Sort になっていない")
    selfUs = tuple(LParam(p) for p in i.lparams)
    indDecl = Decl(i.name, Ind(tuple(c for c, _ in i.ctors), i.np, i.ni), i.type, None, i.lparams)
    env1 = [indDecl, *env]
    for c, cty in i.ctors:
        asSortW(m, env1, fuel, [], infer(m, env1, fuel, [], cty))
        bs, r = unpi(cty)
        if len(bs) < i.np:
            raise TypeCheckError(f"{c} が型の引数を受け取らない")
        # 型の引数の型が、帰納型の型の引数と同じか
        for j in range(i.np):
            if bs[j] != pts[j]:
                raise TypeCheckError(f"{c} の {j} 番目の型の引数が {i.name} と違う")
        fields = bs[i.np:]
        k = len(fields)
        # 結果が I ps e1 … e_ni（型の引数はそのまま、添字は I を含まない式）か
        h, xs = spine(r)
        if not (isConst(i.name, h) and h.us == selfUs and len(xs) == i.np + i.ni
                and xs[:i.np] == paramVars(i.np, k) and not any(mentions(i.name, e) for e in xs[i.np:])):
            raise TypeCheckError(f"{c} の結果が {i.name} に型の引数と添字を当てたものでない")
        ctx = list(reversed(pts))
        for p, a in enumerate(fields):
            kind = classify(i.name, a)
            if kind == ArgKind.bad:
                raise TypeCheckError(f"{c} の引数に {i.name} が正でない位置に出る")
            if not uniformAt(i.name, i.np, p, a):
                raise TypeCheckError(f"{c} の引数で {i.name} の型の引数が変わっている")
            if not isZero(m, univ):
                s = asSortW(m, env1, fuel, ctx, infer(m, env1, fuel, ctx, a))
                if not leqL(m, s, univ):
                    raise TypeCheckError(f"{c} の引数が {i.name} の宇宙に収まらない")
            ctx = [a, *ctx]
    ctorDecls = []
    for j in range(len(i.ctors)):
        c, cty = getD(i.ctors, j, ("", Sort(LZero())))
        ctorDecls.append(Decl(c, Ctor(i.name, j), cty, None, i.lparams))
    large = largeElim(m, env1, fuel, i, univ, pts)
    # K のような簡約をしてよい: Prop に入り、構成子が 1 つで、フィールドが無い
    k = isZero(m, univ) and len(i.ctors) == 1 and len(unpi(i.ctors[0][1])[0]) == i.np
    rd = Decl(i.name + ".rec", Recur(i.name, large, k), Sort(LZero()), None)
    return [rd, *reversed(ctorDecls), *env1]


def addItem(m: Mutant, env: Env, it: Item) -> Env:
    match it:
        case Decl():
            return addDecl(m, env, it)
        case IndDecl():
            return addInd(m, env, it)
    raise AssertionError(it)


# ## 14. 書き出しを読む（step7 から。宇宙を式として読む）

import json
import pathlib

# 落ちた理由。並びは、step12 で扱う順
REASONS = ["入れ子", "相互", "商型", "opaque"]

Read = Term | str  # 項か、直せない理由


@dataclass
class Tables:
    names: dict[int, str]
    levels: dict[int, Level]
    exprs: dict[int, Read]


def readName(t: Tables, o: dict) -> str:
    if "str" in o:
        pre, s = o["str"]["pre"], o["str"]["str"]
    else:
        pre, s = o["num"]["pre"], str(o["num"]["i"])
    p = t.names[pre]
    return p + "." + s if p else s


def readLevel(t: Tables, o: dict) -> Level:
    lv = t.levels
    if "succ" in o:
        return LSucc(lv[o["succ"]])
    if "max" in o:
        a, b = o["max"]
        return LMax(lv[a], lv[b])
    if "imax" in o:
        a, b = o["imax"]
        return LIMax(lv[a], lv[b])
    if "param" in o:
        return LParam(t.names[o["param"]])
    raise ValueError(o)


def firstReason(xs: list) -> str | None:
    for x in xs:
        if isinstance(x, str):
            return x
    return None


def readExpr(t: Tables, o: dict) -> Read:
    e = t.exprs
    if "bvar" in o:
        return Var(o["bvar"])
    if "sort" in o:
        return Sort(t.levels[o["sort"]])
    if "const" in o:
        return Const(t.names[o["const"]["name"]], tuple(t.levels[i] for i in o["const"]["us"]))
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
        v = o["letE"]
        ty, val, b = e[v["type"]], e[v["value"]], e[v["body"]]
        return firstReason([ty, val, b]) or Let(ty, val, b)
    if "proj" in o:
        v = o["proj"]
        s = e[v["struct"]]
        return firstReason([s]) or Proj(t.names[v["typeName"]], v["idx"], s)
    if "natVal" in o:
        return NatLit(int(o["natVal"]))
    if "strVal" in o:
        return StrLit(o["strVal"])
    raise ValueError(o)


# ## 15. 依存の順に検査する（step7 と同じ。カーネルの変異を渡せるようにした）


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
    recChecks: list[tuple[str, bool]]  # 書き出しの再帰子と比べた結果（再帰子の名前、同じか）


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
            case Let(ty, v, b):
                stack += [b, v, ty]
            case Proj(I, _, s):
                if I not in seen:
                    seen.add(I)
                    out.append(I)
                stack += [s]
            case _:
                pass


def settle(m: Mutant, st: State, kind: str, names: list[str], own: str | None, terms: list[Read], mkItem) -> None:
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
                st.env = addItem(m, st.env, mkItem())
                res = Result(kind, names[0], None, None, None)
            except TypeCheckError as ex:
                res = Result(kind, names[0], None, None, "カーネル", str(ex))
    for n in names:
        st.status[n] = res
    st.results.append(res)


def readDecl(m: Mutant, st: State, o: dict) -> None:
    t = st.tables
    e = t.exprs
    for key, kind, k in [("def", "定義", Kind.defn), ("thm", "定理", Kind.thm), ("axiom", "公理", Kind.ax)]:
        if key in o:
            v = o[key]
            name = t.names[v["name"]]
            ps = tuple(t.names[x] for x in v["levelParams"])
            ty = e[v["type"]]
            val = e[v["value"]] if "value" in v else None
            terms = [ty] if val is None else [ty, val]
            settle(m, st, kind, [name], None, terms, lambda: Decl(name, k, ty, val, ps))
            return
    if "opaque" in o:
        settle(m, st, "opaque", [t.names[o["opaque"]["name"]]], "opaque", [], None)
        return
    if "quot" in o:
        settle(m, st, "商型", [t.names[o["quot"]["name"]]], "商型", [], None)
        return
    if "inductive" in o:
        v = o["inductive"]
        ty0 = v["types"][0]
        I = t.names[ty0["name"]]
        names = [t.names[x["name"]] for x in v["types"]] + [t.names[c["name"]] for c in v["ctors"]] + \
                [t.names[x["name"]] for x in v["recs"]]
        ps = tuple(t.names[x] for x in ty0["levelParams"])
        own = None
        if len(v["types"]) > 1:
            own = "相互"
        elif ty0["numNested"] > 0:
            own = "入れ子"
        ity = e[ty0["type"]]
        ctors = [(t.names[c["name"]], e[c["type"]]) for c in v["ctors"]]
        terms = [ity] + [cty for _, cty in ctors]
        settle(m, st, "帰納型", names, own, terms, lambda: IndDecl(I, ps, ty0["numParams"], ty0["numIndices"], ity, ctors))
        if passed(st, I):
            compareRecs(m, st, I, v["recs"])
        return
    raise ValueError(o)


def compareRecs(m: Mutant, st: State, I: str, recs: list[dict]) -> None:
    """自分で作った再帰子の型を、書き出しの再帰子の型と比べる（一字一句同じか）"""
    t = st.tables
    for r in recs:
        us = tuple(LParam(t.names[x]) for x in r["levelParams"])
        theirs = t.exprs[r["type"]]
        same = len(us) == recArity(st.env, I) and recType(m, st.env, I, us) == theirs
        st.recChecks.append((t.names[r["name"]], same))


def readExport(m: Mutant, lines: list[str]) -> State:
    st = State(Tables({0: ""}, {0: LZero()}, {}), [], {}, [], [])
    t = st.tables
    for line in lines:
        o = json.loads(line)
        if "in" in o:
            t.names[o["in"]] = readName(t, o)
        elif "il" in o:
            t.levels[o["il"]] = readLevel(t, o)
        elif "ie" in o:
            t.exprs[o["ie"]] = readExpr(t, o)
        elif "meta" in o:
            pass
        else:
            readDecl(m, st, o)
    return st


def passed(st: State, n: str) -> bool:
    return n in st.status and st.status[n].root is None


# ## 16. テストと、カーネルを壊した版

here = pathlib.Path(__file__).resolve().parent


def fixture(name: str) -> list[str]:
    return (here / name).read_text().splitlines()


positives = [
    ("let・射影・数と文字列の値・η を使う定義と定理", "detail-fixtures/fx11.ndjson",
     ["letTwice", "letTwice_eq", "letUnused", "add_lit", "mul_big", "succ_lit", "pred", "pred_lit",
      "MyPair", "MyPair.snd", "proj_snd", "MyPair.fst", "pair_eta", "fun_eta", "hello", "MyBox", "MyBox.n", "unbox"]),
    ("step10 の添字のある帰納型", "index-fixtures/fx10.ndjson",
     ["MyEq", "myEq_symm", "myEq_subst", "myCast", "kNat", "k_red", "MyLe", "myLe_trans",
      "Vec", "vlen", "vlen_one", "Eq", "vlen_eq", "W5", "w5snd", "w5_eq",
      "MyEq.casesOn", "MyLe.casesOn", "Vec.casesOn"]),
    ("step9 の型の引数のある帰納型", "params-fixtures/fx9.ndjson",
     ["MyList", "len", "len_two", "MyProd", "myFst", "fst_eq", "MyTree", "leftmost", "leftmost_eq",
      "MyAnd", "and_left", "MyOr", "or_comm'", "MyList0", "Box1", "MyList.casesOn"]),
    ("step8 の宇宙変数を使う定義と定理", "univ-fixtures/fx8.ndjson",
     ["myid", "useId", "useIdProp", "constFn", "useConst", "allA", "MyType", "natIn",
      "MyPUnit", "fromUnit", "fromUnit_eq", "tt"]),
    ("step7 の自分で書いた定義と定理", "export-fixtures/fx.ndjson", ["Nat", "fst", "snd", "LEqN", "snd_eq"]),
]

negatives = [
    ("let の値の型が合わない", "detail-fixtures/fx11-letbad.ndjson", "letUnused"),
    ("命題の構造体から数を射影する", "detail-fixtures/fx11-propproj.ndjson", "MyBox.n"),
    ("step10: フィールドが添字にそのまま出ない命題からの除去", "index-fixtures/fx10-loose.ndjson", "w5snd"),
    ("step9: 型の引数を変えた再帰（MyList0 Nat）", "params-fixtures/fx9-nonuniform.ndjson", "MyList0"),
    ("step9: フィールドが入る宇宙より大きい", "params-fixtures/fx9-fieldlevel.ndjson", "Box1"),
    ("step8: 宇宙を 1 つ多く当てはめた", "univ-fixtures/fx8-arity.ndjson", "useId"),
    ("step8: Type を Type 2 の値にした", "univ-fixtures/fx8-cumul.ndjson", "tt"),
    ("step8: imax を max に書き換えた", "univ-fixtures/fx8-imax.ndjson", "allA"),
    ("step8: 宇宙変数の宣言を消した", "univ-fixtures/fx8-undecl.ndjson", "myid"),
    ("step7: snd の値を fst にすり替えた", "export-fixtures/fx-swap.ndjson", "snd_eq"),
    ("step7: Nat.succ を正でない型にした", "export-fixtures/fx-neg.ndjson", "Nat"),
]


def posFailures(m: Mutant) -> list[str]:
    out = []
    for n, f, names in positives:
        st = readExport(m, fixture(f))
        if not all(passed(st, x) for x in names):
            out.append(n)
    st = readExport(m, fixture("detail-fixtures/fx11.ndjson"))
    if not all(same for _, same in st.recChecks):
        out.append("再帰子の型が書き出しと同じ")
    return out


def negFailures(m: Mutant) -> list[str]:
    out = []
    for n, f, x in negatives:
        if passed(readExport(m, fixture(f)), x):
            out.append(n)
    return out


def showList(l: list[str]) -> str:
    return ", ".join(l) if l else "-"


def describe(st: State, n: str) -> str:
    x = st.status[n]
    if x.root is None:
        return "通った"
    if x.own is not None:
        return f"自分の形（{x.own}）で落ちた"
    if x.dep is not None:
        return f"依存先 {x.dep} が落ちた"
    return f"カーネルが拒んだ（{x.msg}）"


# ## 17. Init.Prelude を何割通せるか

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
    diff = [n for n, same in st.recChecks if not same]
    out.append(f"書き出しの再帰子と比べたもの {len(st.recChecks)} 個のうち、同じだったもの {len(st.recChecks) - len(diff)} 個")
    for n in diff:
        out.append(f"  違った: {n}")
    return out


def main() -> None:
    path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else here / "prelude.ndjson"
    prelude = path.read_text().splitlines()
    for m in Mutant:
        print(m.name)
        print(f"  合格させるテストで落ちた: {showList(posFailures(m))}")
        print(f"  落とさせるテストで通った: {showList(negFailures(m))}")
        if m == natLitOffByOne:
            # 数の値をほどくたびに 1 ずつ増え、Nat.rec の計算が 0 に届かない。Init.Prelude では計算が終わらなかった
            print("  Init.Prelude: 測らない（計算が終わらない）")
            continue
        st = readExport(m, prelude)
        same = len([1 for _, s in st.recChecks if s])
        print(f"  Init.Prelude で通った宣言: {len([x for x in st.results if x.root is None])}"
              f"、書き出しと同じ再帰子: {same}/{len(st.recChecks)}")
    print("観察")
    for f, x in [(f, x) for _, f, x in negatives[:2]]:
        print(f"  正しいカーネルで {f} の {x}: {describe(readExport(correct, fixture(f)), x)}")
    print(f"Init.Prelude（{path.name}、{len(prelude)} 行）を正しいカーネルで")
    for line in report(readExport(correct, prelude)):
        print(line)


if __name__ == "__main__":
    main()
