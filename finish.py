"""
Lean のサブセットを自作する、の step12: Init.Prelude を通す（2026-12-09）。Finish.lean を Python で書き写したもの。
実行: python3 finish.py [書き出しのファイル]
  書き出しのファイルを渡さないと、同じディレクトリの prelude.ndjson を読む。作り方:
  leanexport Init.Prelude > prelude.ndjson （Lean 4.36.0 の toolchain に入っている）
解説: https://scrapbox.io/etude-verification/mini-lean%C2%A712_Init.Prelude_%E3%82%92%E9%80%9A%E3%81%99

step11（details.py）からの違い
  - 商型: 組み込みの 4 つ（Quot・Quot.mk・Quot.lift・Quot.ind）を足し、Quot.lift f h (Quot.mk r a) を f a に、
    Quot.ind h (Quot.mk r a) を h a に計算する
  - opaque: 値の型は確かめるが、計算では展開しない定義
  - 相互の帰納型: いくつかの型をいっしょに定義する。再帰子は型の数だけ動機を受け取る
  - 入れ子の帰納型: List Rose のような所を補助の型に置き換えて相互の帰納型として検査し、再帰子の型を元の形に戻す
  - 変異は step12 の 5 つに入れ替えた（step11 の変異の切り替えは外した）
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
    opq = auto()   # opaque。値はあるが展開しない


@dataclass(frozen=True)
class QuotK:
    """商型の組み込み。kind は type・ctor・lift・ind（書き出しの quot の行の kind）"""
    kind: str


@dataclass(frozen=True)
class Ind:
    """帰納型。構成子の名前を順に、型の引数の数、添字の数、いっしょに定義する型の並び（block）、再帰子の名前。
    入れ子の補助の型なら auxOf に（元の帰納型 J、J の宇宙、型の引数の式、構成子の対応）"""
    ctors: tuple[str, ...]
    np: int = 0
    ni: int = 0
    block: tuple = ()
    recName: str = ""
    auxOf: tuple | None = None


@dataclass(frozen=True)
class Ctor:
    """構成子。何番目か。入れ子の帰納型の構成子なら、inner に入れ子を補助の型に置き換えた型（再帰子を作るときに使う）。
    フィールドの型を計算すると形が変わる構成子なら、reduced にフィールドの型を計算した形にした型（再帰するフィールドを決めるのに使う）"""
    ind: str
    idx: int
    inner: Term | None = None
    reduced: Term | None = None


@dataclass(frozen=True)
class Recur:
    """再帰子。large なら動機の宇宙を宇宙変数として持つ（どこへでも除去できる）。k なら K のような簡約をする"""
    ind: str
    large: bool
    k: bool = False


AnyKind = Kind | QuotK | Ind | Ctor | Recur


@dataclass(frozen=True)
class Decl:
    name: str
    kind: AnyKind
    type: Term
    value: Term | None
    lparams: tuple[str, ...] = ()  # 宇宙変数の名前


@dataclass(frozen=True)
class IndType:
    """いっしょに定義する型の 1 つ: 名前、添字の数、型（Π 型の引数… 添字…, Sort univ）、構成子の名前と型"""
    name: str
    ni: int
    type: Term
    ctors: list[tuple[str, Term]]


@dataclass(frozen=True)
class IndDecl:
    """inductive 宣言の入力: 宇宙変数、型の引数の数（共通）、いっしょに定義する型の並び"""
    lparams: tuple[str, ...]
    np: int
    types: list[IndType]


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
    quotNoReduce = auto()     # Quot.lift・Quot.ind を計算しない
    opaqueUnfold = auto()     # opaque を、ふつうの定義のように展開する
    mutualOwnOnly = auto()    # 相互の帰納型で、自分の型だけを再帰と見る（ほかの型への再帰に帰納法の仮定を作らず、正値性も見ない）
    nestedNoAux = auto()      # 入れ子を補助の型に置き換えない
    nestedNoUnNest = auto()   # 入れ子の再帰子の型を、元の形（List Rose など）に戻さない


(correct, quotNoReduce, opaqueUnfold, mutualOwnOnly, nestedNoAux, nestedNoUnNest) = Mutant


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


def lbr(t: Term) -> int:
    """束縛されていない番号のうち、いちばん大きいもの + 1（本物のカーネルの loose bvar range）。0 なら閉じた項。
    一度求めたら項に覚えておく（本物のカーネルは、項を作るときに求めて項に持たせる）"""
    v = t.__dict__.get("_lbr")
    if v is not None:
        return v
    match t:
        case Var(i):
            v = i + 1
        case Pi(a, b) | Lam(a, b):
            v = max(lbr(a), lbr(b) - 1)
        case App(f, x):
            v = max(lbr(f), lbr(x))
        case Let(ty, x, b):
            v = max(lbr(ty), lbr(x), lbr(b) - 1)
        case Proj(_, _, x):
            v = lbr(x)
        case _:
            v = 0
    object.__setattr__(t, "_lbr", v)
    return v


def shift(d: int, c: int, t: Term) -> Term:
    if lbr(t) <= c:
        return t    # c 以上の番号を持たないので、ずらしても同じ項（たどらない）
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
    if lbr(t) <= j:
        return t    # 番号 j を持たないので、代入しても同じ項（たどらない）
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


def mentionsVar(i: int, t: Term) -> bool:
    """t に i 番の変数が出てくるか（i は t の外側から数えた番号）"""
    match t:
        case Var(j):
            return i == j
        case Pi(a, b) | Lam(a, b):
            return mentionsVar(i, a) or mentionsVar(i + 1, b)
        case App(f, x):
            return mentionsVar(i, f) or mentionsVar(i, x)
        case Let(ty, v, b):
            return mentionsVar(i, ty) or mentionsVar(i, v) or mentionsVar(i + 1, b)
        case Proj(_, _, s):
            return mentionsVar(i, s)
        case _:
            return False


# ## 5. 構成子の引数の分類と、厳密正値性
#
# 構成子の引数の型は次のどれか。block は、いっしょに定義する帰納型の名前の並び（相互の帰納型、入れ子の補助の型を含む）。
#   - plain: block の型を含まない
#   - direct: block の k 番目の型そのもの（`cons : α → List α → List α` の 2 つめの引数 `List α`）
#   - func: `Π (x1 : B1) … (xn : Bn), I_k …` で、B に block の型を含まない（無限に枝分かれする木）
#   - bad: それ以外で block の型を含む。厳密正値性を破る


class ArgKind(Enum):
    plain = auto()
    direct = auto()
    func = auto()
    bad = auto()


def mentionsAny(names: tuple, t: Term) -> bool:
    return any(mentions(n, t) for n in names)


def classify(block: tuple, a: Term) -> tuple[ArgKind, int]:
    """引数の型 a の分類と、再帰するなら block の何番目の型か"""
    if not mentionsAny(block, a):
        return ArgKind.plain, -1
    bs, r = unpi(a)
    h, xs = spine(r)
    if isinstance(h, Const) and h.n in block and not any(mentionsAny(block, x) for x in xs) \
            and not any(mentionsAny(block, b) for b in bs):
        return (ArgKind.direct if not bs else ArgKind.func), block.index(h.n)
    return ArgKind.bad, -1


def paramVars(np_: int, depth: int) -> list[Term]:
    """型の引数 p_0 … p_{np-1} を、その内側に depth 個の束縛がある所から指す番号"""
    return [Var(depth + np_ - 1 - j) for j in range(np_)]


def uniformAt(block: tuple, np_: int, depth: int, a: Term) -> bool:
    """a の中の block の型が、型の引数をそのまま当てた形 `I p_0 … p_{np-1} …` で出ているか（後ろの添字は何でもよい）"""
    bs, r = unpi(a)
    h, xs = spine(r)
    if not (isinstance(h, Const) and h.n in block):
        return True
    return xs[:np_] == paramVars(np_, depth + len(bs))


# ## 6. 再帰子の型を作る
#
# block の型 I_0 … I_{T-1}（型の引数 ps は共通、添字 is_j は型ごと）の、I_t の再帰子（Lean と同じ並び）:
# `I_t.rec.{w, us} : Π (ps…), Π (motive_0 : Π (is_0…), I_0 ps is_0 → Sort w) … (motive_{T-1} : …),
#                     minor_0 → … → minor_{N-1} → Π (is_t…), Π (x : I_t ps is_t), motive_t is_t x`
# 場合（minor）は block の全部の型の構成子の分を、型の順・構成子の順に並べる（N 個）。
# 構成子 c（I_j の構成子、全体で g 番目）の場合は
# `Π (a1 : A1) … (ak : Ak), Π (帰納法の仮定 …), motive_j e1 … e_ni (c ps a1 … ak)`。
# 再帰するフィールド a : I_k ps e' の帰納法の仮定は `motive_k e' a`。
# 型が 1 つなら（T = 1）、step10 までの再帰子と同じ形になる。


def keepPis(n: int, t: Term, body: Term) -> Term:
    """t の外側の Π を n 個そのまま残し、その中身を body にする（Π が n 個ないときは t のまま）。12.7 で足した"""
    match t:
        case _ if n == 0:
            return body
        case Pi(a, b):
            return Pi(a, keepPis(n - 1, b, body))
        case _:
            return t


def stripPis(n: int, t: Term) -> Term:
    """外側の Π を n 個はがした中身（はがした束縛は、中身の 0 … n-1 番として残る）"""
    for _ in range(n):
        match t:
            case Pi(_, b):
                t = b
            case _:
                return t
    return t


# Lean は再帰子を作るとき、型の引数とフィールドの型の外側にある印を外す。`outParam T`・`semiOutParam T` は T に、
# 既定値つきの引数の印 `optParam T d`・`autoParam T s` も T にする
# （step9 で型の引数の 29 個、step11 でフィールドの `optParam`（Lean.SourceInfo・Lean.ParserDescr）を確かめた）
ANNOTATIONS = {"outParam": 1, "semiOutParam": 1, "optParam": 2, "autoParam": 2}


def stripAnnotation(t: Term) -> Term:
    h, xs = spine(t)
    if isinstance(h, Const) and ANNOTATIONS.get(h.n) == len(xs):
        return stripAnnotation(xs[0])
    return t


def minorType(m: Mutant, block: tuple, j: int, c: str, fields: Term, rfields: Term, g: int, indUs: tuple,
              np_: int) -> Term:
    """block の j 番目の型の構成子 c（全体で g 番目）の場合の型。fields は構成子の型から型の引数の Π をはがしたもの。
    rfields は、そのフィールドの型を計算した形（ctorType の reduced）。束縛に書く型は fields のまま、
    再帰するフィールドと帰納法の仮定は rfields で決める。外側に（型の引数、）motive T 個、前の場合 g 個が束縛されている"""
    T = len(block)
    args, res = unpi(fields)
    args = [stripAnnotation(a) for a in args]
    rargs = [stripAnnotation(a) for a in unpi(rfields)[0]]
    k = len(args)
    resIdx = spine(res)[1][np_:]   # 構成子の結果の添字 e1 … e_ni（k 個のフィールドの内側）
    recs = []
    for p in range(k):
        kind, kk = classify(block, rargs[p])
        if m == mutualOwnOnly and kk != j:
            continue
        if kind in (ArgKind.direct, ArgKind.func):
            recs.append((p, kk))
    R = len(recs)

    # 帰納法の仮定の型（r 個目。k 個の引数と r 個の仮定の内側で書く）
    def ihType(r: int, p: int, kk: int) -> Term:
        bs, ar = unpi(shift(max(0, k - p) + r, 0, rargs[p]))
        n = len(bs)
        idx = spine(ar)[1][np_:]
        return piAll(bs, ap(Var(g + (T - 1 - kk) + k + r + n), idx + [ap(Var(max(0, k - 1 - p) + r + n), vars_(n))]))

    ihs = [ihType(r, p, kk) for r, (p, kk) in enumerate(recs)]
    ps = paramVars(np_, k + R + g + T)
    idx = [shift(R, 0, e) for e in resIdx]
    result = ap(Var(g + (T - 1 - j) + k + R), idx + [ap(Const(c, indUs), ps + vars_(k + R)[:k])])
    return piAll(args, piAll(ihs, result))


def indKind(env: Env, I: str) -> Ind | None:
    d = env_get(env, I)
    return d.kind if d is not None and isinstance(d.kind, Ind) else None


def ctorsOf(env: Env, I: str) -> list[str]:
    k = indKind(env, I)
    return list(k.ctors) if k is not None else []


def numParams(env: Env, I: str) -> int:
    k = indKind(env, I)
    return k.np if k is not None else 0


def numIndices(env: Env, I: str) -> int:
    k = indKind(env, I)
    return k.ni if k is not None else 0


def blockOf(env: Env, I: str) -> tuple:
    k = indKind(env, I)
    return k.block if k is not None else (I,)


def ctorType(env: Env, c: str, indUs: tuple, reduced: bool = False) -> Term:
    """構成子の型に、帰納型の宇宙を当てはめたもの。入れ子の帰納型なら、補助の型に置き換えた型。
    reduced なら、フィールドの型を計算した形（無ければ同じ型）。再帰するフィールドと帰納法の仮定は、この形で決める"""
    d = env_get(env, c)
    if d is None:
        return Sort(LZero())
    ty = d.type
    if isinstance(d.kind, Ctor):
        if reduced and d.kind.reduced is not None:
            ty = d.kind.reduced
        elif d.kind.inner is not None:
            ty = d.kind.inner
    return instUniv(d.lparams, indUs, ty)


def recDecl(env: Env, I: str) -> Recur | None:
    k = indKind(env, I)
    if k is None:
        return None
    r = env_get(env, k.recName)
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


def instParamsTerm(e: Term, ps: list[Term]) -> Term:
    """型の引数の文脈（np 個の束縛の内側）で書いた e の、型の引数を ps に置き換える"""
    np_ = len(ps)

    def go(t: Term, depth: int) -> Term:
        match t:
            case Var(i):
                if i < depth:
                    return t
                k = i - depth
                return shift(depth, 0, ps[np_ - 1 - k]) if k < np_ else Var(i - np_)
            case Pi(a, b):
                return Pi(go(a, depth), go(b, depth + 1))
            case Lam(a, b):
                return Lam(go(a, depth), go(b, depth + 1))
            case App(f, x):
                return App(go(f, depth), go(x, depth))
            case Let(ty, v, b):
                return Let(go(ty, depth), go(v, depth), go(b, depth + 1))
            case Proj(I, k, s):
                return Proj(I, k, go(s, depth))
            case _:
                return t
    return go(e, 0)


def unNest(m: Mutant, env: Env, block: tuple, lparams: tuple, indUs: tuple, t: Term) -> Term:
    """入れ子の補助の型と補助の構成子を、元の帰納型（List Rose など）の形に戻す"""
    aux = {}
    for A in block:
        k = indKind(env, A)
        if k is not None and k.auxOf is not None:
            aux[A] = k.auxOf
            for cJ, cA in k.auxOf[3]:
                aux[cA] = (cJ, k.auxOf[1], k.auxOf[2], None)
    if not aux or m == nestedNoUnNest:
        return t
    np_ = numParams(env, block[0])

    def go(t: Term) -> Term:
        h, args = spine(t)
        if isinstance(h, Const) and h.n in aux and len(args) >= np_:
            J, Jus, asP, _ = aux[h.n]
            ps = [go(a) for a in args[:np_]]
            head = Const(J, tuple(instUniv(lparams, indUs, Sort(u)).u for u in Jus))
            return ap(head, [instParamsTerm(a, ps) for a in asP] + [go(a) for a in args[np_:]])
        match t:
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
            case _:
                return t
    return go(t)


def recType(m: Mutant, env: Env, I: str, us: tuple) -> Term:
    w, indUs = recLevels(env, I, us)
    block = blockOf(env, I)
    T = len(block)
    t = block.index(I)
    d0 = env_get(env, block[0])
    np_ = numParams(env, I)
    pts = [stripAnnotation(a) for a in unpi(instUniv(d0.lparams, indUs, d0.type))[0][:np_]]
    motives = []
    for j, Ij in enumerate(block):
        dj = env_get(env, Ij)
        nij = numIndices(env, Ij)
        its = unpi(instUniv(dj.lparams, indUs, dj.type))[0][np_:np_ + nij]
        mot = piAll(its, Pi(ap(Const(Ij, indUs), paramVars(np_, nij) + vars_(nij)), Sort(w)))
        motives.append(shift(j, 0, mot))
    minors = []
    g = 0
    for j, Ij in enumerate(block):
        for c in ctorsOf(env, Ij):
            fields = shift(T + g, 0, stripPis(np_, ctorType(env, c, indUs)))
            rfields = shift(T + g, 0, stripPis(np_, ctorType(env, c, indUs, True)))
            minors.append(minorType(m, block, j, c, fields, rfields, g, indUs, np_))
            g += 1
    N = g
    ni = numIndices(env, I)
    dt = env_get(env, I)
    its = unpi(instUniv(dt.lparams, indUs, dt.type))[0][np_:np_ + ni]
    its2 = [shift(T + N, jj, a) for jj, a in enumerate(its)]
    major = piAll(its2, Pi(ap(Const(I, indUs), paramVars(np_, T + N + ni) + vars_(ni)),
                           ap(Var(ni + N + (T - 1 - t) + 1), vars_(ni + 1))))
    raw = piAll(pts, piAll(motives, piAll(minors, major)))
    return unNest(m, env, block, d0.lparams, indUs, raw)


# ## 7. ι 簡約と、K のような簡約
#
# `I_t.rec ps motives minors is (c ps' a1 … ak)` を `minor_g a1 … ak (帰納法の仮定 …)` に置き換える（g は c の通し番号）。
# 帰納法の仮定は、フィールドの型 I_k の再帰子を、同じ ps・motives・minors と、フィールドの添字 e' で呼んだもの。
# 入れ子の補助の型の再帰子（Rose.rec_1 など）には、元の帰納型の構成子（List.cons など）が来るので、補助の構成子に読み替える。


def instArgs(t: Term, as_: list[Term]) -> Term:
    """構成子の i 番目の引数の型に、実際の引数 a_0 … a_{i-1} を入れる"""
    for j in reversed(range(len(as_))):
        t = inst(t, shift(j, 0, getD(as_, j, Sort(LZero()))))
    return t


def iotaStep(m: Mutant, env: Env, I: str, us: tuple, args: list[Term], major: Term) -> Term | None:
    block = blockOf(env, I)
    T = len(block)
    N = sum(len(ctorsOf(env, Ij)) for Ij in block)
    np_ = numParams(env, I)
    ps = args[:np_]
    rest = args[np_:]
    motives, minors = rest[:T], rest[T:T + N]
    _, indUs = recLevels(env, I, us)
    h, cargs = spine(major)
    if not isinstance(h, Const):
        return None
    c = h.n
    k = indKind(env, I)
    if k is not None and k.auxOf is not None:
        # 補助の型: 元の帰納型 J の構成子を、補助の構成子に読み替える。J の型の引数を、block の型の引数に置き換える
        cmap = dict(k.auxOf[3])
        if c not in cmap:
            return None
        npJ = numParams(env, k.auxOf[0])
        c = cmap[c]
        cargs = ps + cargs[npJ:]
    d = env_get(env, c)
    if d is None or not isinstance(d.kind, Ctor) or d.kind.ind != I:
        return None
    g = sum(len(ctorsOf(env, Ij)) for Ij in block[:block.index(I)]) + d.kind.idx
    atys, _ = unpi(ctorType(env, c, indUs, True))   # フィールドの型を計算した形で、再帰するフィールドを決める
    if len(cargs) != len(atys):
        return None
    minor = getD(minors, g, Sort(LZero()))

    def recApp(kk: int, shiftBy: int, idx: list[Term], x: Term) -> Term:
        rn = indKind(env, block[kk]).recName
        return ap(Const(rn, us), [shift(shiftBy, 0, t) for t in [*ps, *motives, *minors]] + idx + [x])

    ihs = []
    for p in range(np_, len(atys)):
        a = stripAnnotation(getD(atys, p, Sort(LZero())))
        x = getD(cargs, p, Sort(LZero()))
        kind, kk = classify(block, a)
        if m == mutualOwnOnly and kk != block.index(I):
            continue
        match kind:
            case ArgKind.direct:
                idx = spine(instArgs(a, cargs[:p]))[1][np_:]
                ihs.append(recApp(kk, 0, idx, x))
            case ArgKind.func:
                bs, ar = unpi(instArgs(a, cargs[:p]))
                n = len(bs)
                idx = spine(ar)[1][np_:]
                ihs.append(lamAll(bs, recApp(kk, n, idx, ap(shift(n, 0, x), vars_(n)))))
            case _:
                pass
    return unNest(m, env, block, env_get(env, block[0]).lparams, indUs, ap(minor, cargs[np_:] + ihs))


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
    return App(Const("Nat.succ", ()), NatLit(t.n - 1))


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


def isNatOp(n: str) -> bool:
    """reduceNat で計算する関数か"""
    return n in NAT_BINOPS or n in NAT_PREDS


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
    if not structLike(env, I):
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
                    if isinstance(h, Const) and isNatOp(h.n):
                        return whnfNatOp(m, env, f1, ctx, t, t2, h, args)
                    q = quotReduce(m, env, f1, ctx, h, args)
                    if q is not None:
                        return whnf(m, env, f1, ctx, q)
                    info = recInfo(env, h)
                    if info is None:
                        return t2
                    I, us = info
                    block = blockOf(env, I)
                    N = sum(len(ctorsOf(env, Ij)) for Ij in block)
                    if len(args) != numParams(env, I) + len(block) + N + numIndices(env, I) + 1:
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
            if isNatOp(n):
                return t            # 引数がそろうまで展開しない（whnfNatOp で展開する）
            d = env_get(env, n)
            if d is not None and (d.kind == Kind.defn or (m == opaqueUnfold and d.kind == Kind.opq)) \
                    and d.value is not None:
                v = instUniv(d.lparams, us, d.value)
                return whnf(m, env, f1, ctx, v)
            return t
        case _:
            return t


def whnfNatOp(m: Mutant, env: Env, fuel: int, ctx: list[Term], t: Term, t2: Term, h: Const, args: list[Term]) -> Term:
    """whnf で、関数の側を計算したら頭が Nat.add などになったとき。引数が 2 つそろってから、多倍長整数で計算できるかを見る。
    計算できないときだけ定義を展開する（引数がそろう前に展開すると、1 ずつ数えることになる）。fuel は 1 減らしたもの"""
    if len(args) < 2:
        return t2
    h0 = spine(t)[0]
    if not (isinstance(h0, Const) and h0.n == h.n):    # t の頭が同じなら、reduceNat はもう試した
        r = reduceNat(m, env, fuel, ctx, t2)
        if r is not None:
            return r
    d = env_get(env, h.n)
    if d is None or d.value is None:
        return t2
    return whnf(m, env, fuel, ctx, ap(instUniv(d.lparams, h.us, d.value), args))


def quotReduce(m: Mutant, env: Env, fuel: int, ctx: list[Term], h: Term, args: list[Term]) -> Term | None:
    """商型の計算: Quot.lift f h (Quot.mk r a) は f a、Quot.ind h (Quot.mk r a) は h a"""
    if m == quotNoReduce or not isinstance(h, Const):
        return None
    d = env_get(env, h.n)
    if d is None or not isinstance(d.kind, QuotK) or d.kind.kind not in ("lift", "ind"):
        return None
    pos = 5 if d.kind.kind == "lift" else 4   # 商型の値が何番目の引数か
    if len(args) <= pos:
        return None
    qh, qargs = spine(whnf(m, env, fuel, ctx, args[pos]))
    if not isinstance(qh, Const):
        return None
    qd = env_get(env, qh.n)
    if qd is None or qd.kind != QuotK("ctor") or len(qargs) != 3:
        return None
    return ap(args[3], [qargs[2]] + args[pos + 1:])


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


def isPropType(m: Mutant, env: Env, fuel: int, ctx: list[Term], a: Term) -> bool:
    """型 a が命題か（a の型が Prop か）。本物の Lean のカーネルの is_prop（src/kernel/type_checker.cpp）にあたる"""
    match whnf(m, env, fuel, ctx, inferOnly(m, env, fuel, ctx, a)):
        case Sort(u):
            return isZero(m, u)
        case _:
            return False


def projType(m: Mutant, env: Env, fuel: int, ctx: list[Term], I: str, k: int, s: Term, ts: Term,
             check: bool) -> Term:
    """s : ts のとき、構造体 I の k 番目のフィールドの型。前のフィールドは射影で置き換える。
    check なら、命題の構造体からの射影を確かめる（本物のカーネルの infer_proj と同じ規則）:
    取り出すフィールドも、それより前にあって後ろのフィールドの型に出てくるフィールドも、命題でなければならない"""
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
    propStruct = False   # 命題の構造体からの射影を確かめるか
    if check:
        d = env_get(env, I)
        body = unpi(instUniv(d.lparams, h.us, d.type))[1]
        propStruct = isinstance(body, Sort) and isZero(m, body.u)
    for j in range(k):
        match whnf(m, env, fuel, ctx, cty):
            case Pi(a, b):
                # 後ろのフィールドの型が j 番目のフィールドに依存していて、そのフィールドが命題でないなら、ここより後ろは取り出せない
                if propStruct and mentionsVar(0, b) and not isPropType(m, env, fuel, ctx, a):
                    raise TypeCheckError(f"命題 {I} から、命題でないフィールドに依存するフィールドより後ろを射影した")
                cty = inst(b, Proj(I, j, s))
            case _:
                raise TypeCheckError(f"{I} の射影の番号が大きすぎる")
    match whnf(m, env, fuel, ctx, cty):
        case Pi(a, _):
            fieldTy = a
        case _:
            raise TypeCheckError(f"{I} の射影の番号が大きすぎる")
    if propStruct and not isPropType(m, env, fuel, ctx, fieldTy):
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
    if isinstance(s, App) and isinstance(t, App) and sameHeadArgs(m, env, f, ctx, s, t):
        return True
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


def sameHeadArgs(m: Mutant, env: Env, f: int, ctx: list[Term], s: Term, t: Term) -> bool:
    """両側が、同じ定義の定数を頭にした関数適用なら、展開する前に引数どうしを比べる。等しければ両側は等しい。
    等しくなくても、まだ等しくないとは言えない（展開すれば等しくなることがある）ので、False は「この近道では決まらない」"""
    hs, xs = spine(s)
    ht, ys = spine(t)
    if not (isinstance(hs, Const) and isinstance(ht, Const) and hs.n == ht.n and len(xs) == len(ys)
            and len(hs.us) == len(ht.us)):
        return False
    d = env_get(env, hs.n)
    if d is None or d.kind != Kind.defn or d.value is None:
        return False
    return all(eqL(m, u, v) for u, v in zip(hs.us, ht.us)) and all(isDefEq(m, env, f, ctx, x, y) for x, y in zip(xs, ys))


def defEqFallback(m: Mutant, env: Env, f: int, ctx: list[Term], s: Term, t: Term) -> bool:
    """形がそろわないときに試す: 数と文字列の値をほどく、関数の η、構造体の η"""
    if isinstance(s, NatLit) and not isinstance(t, NatLit):
        return isDefEq(m, env, f, ctx, natLitToCtor(m, s), t)
    if isinstance(s, StrLit) and not isinstance(t, StrLit):
        return isDefEq(m, env, f, ctx, strLitToCtor(s), t)
    # 関数の η: λ x, b と t は、b と t x が等しければ等しい
    if isinstance(s, Lam) and not isinstance(t, Lam):
        return isDefEq(m, env, f, [s.a, *ctx], s.b, App(shift(1, 0, t), Var(0)))
    # 構造体の η: c ps a1 … ak と t は、各 aj と「t の j 番目の射影」が等しければ等しい
    if True:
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
    return unitLike(m, env, f, ctx, s, t)


def unitLike(m: Mutant, env: Env, f: int, ctx: list[Term], s: Term, t: Term) -> bool:
    """フィールドの無い構造体（Unit など）の値は、型が等しければどれも等しい。
    本物の Lean のカーネルの is_def_eq_unit_like（src/kernel/type_checker.cpp）にあたる。12.7 で足した"""
    try:
        ts = whnf(m, env, f, ctx, inferOnly(m, env, f, ctx, s))
    except TypeCheckError:
        return False
    h, _ = spine(ts)
    if not isinstance(h, Const) or not structLike(env, h.n):
        return False
    c = env_get(env, indKind(env, h.n).ctors[0])
    if c is None or len(unpi(c.type)[0]) != numParams(env, h.n):
        return False
    try:
        return isDefEq(m, env, f, ctx, ts, inferOnly(m, env, f, ctx, t))
    except TypeCheckError:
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
    """Prop に入りうる帰納型は、型が 1 つで、構成子が無いか、構成子が 1 つでフィールドがどれも
    証明か結果の添字にそのまま出てくるときだけ、どこへでも除去できる。相互の帰納型は Prop にしか除去できない"""
    if isNotZero(m, univ):
        return True
    if len(i.types) > 1:
        return False
    match i.types[0].ctors:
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


def hasLooseBelow(t: Term, k: int, depth: int = 0) -> bool:
    """t に、内側から数えて depth 以上 depth + k 未満の番号の束縛（フィールドなど）が出てくるか"""
    match t:
        case Var(i):
            return depth <= i < depth + k
        case Pi(a, b) | Lam(a, b):
            return hasLooseBelow(a, k, depth) or hasLooseBelow(b, k, depth + 1)
        case App(f, x):
            return hasLooseBelow(f, k, depth) or hasLooseBelow(x, k, depth)
        case Let(ty, v, b):
            return hasLooseBelow(ty, k, depth) or hasLooseBelow(v, k, depth) or hasLooseBelow(b, k, depth + 1)
        case Proj(_, _, s):
            return hasLooseBelow(s, k, depth)
        case _:
            return False


# ## 11b. 入れ子の帰納型を、補助の型を足した相互の帰納型に直す
#
# 構成子のフィールドに `List Rose` のように、別の帰納型 J の型の引数に block の型が入った形（入れ子）があれば、
# `List Rose` の代わりの補助の型 A を block に足す。A の構成子は J の構成子に Rose を当てたもの（List.nil・List.cons の写し）で、
# その中にさらに入れ子があれば、また補助の型を足す。できた block を相互の帰納型として検査し、再帰子の型は元の形に戻す（unNest）。


def elimNested(m: Mutant, env: Env, i: IndDecl) -> tuple[IndDecl, list]:
    """入れ子を補助の型に置き換えた block と、補助の型の情報（名前、J、J の宇宙、型の引数の式、構成子の対応）を返す"""
    names = [t.name for t in i.types]
    selfUs = tuple(LParam(p) for p in i.lparams)
    auxes: list = []   # (A, J, Jus, asP, ctorMap)
    np_ = i.np

    def blockNames() -> tuple:
        return tuple(names + [a[0] for a in auxes])

    def replace(t: Term, depth: int) -> Term:
        """depth は t の外側の束縛の数（型の引数の np 個を含む）"""
        h, args = spine(t)
        if isinstance(h, Const) and h.n not in blockNames():
            kJ = indKind(env, h.n)
            if kJ is not None:
                npJ = kJ.np
                if len(args) >= npJ and any(mentionsAny(blockNames(), a) for a in args[:npJ]):
                    asJ = [replace(a, depth) for a in args[:npJ]]
                    if any(hasLooseBelow(a, depth - np_) for a in asJ):
                        raise TypeCheckError(f"入れ子の {h.n} の型の引数に、フィールドの変数が出てくる")
                    asP = tuple(shift(-(depth - np_), 0, a) for a in asJ)
                    key = (h.n, h.us, asP)
                    A = next((a[0] for a in auxes if (a[1], a[2], a[3]) == key), None)
                    if A is None:
                        A = f"{names[0]}._nested.{h.n}_{len(auxes) + 1}"
                        auxes.append((A, h.n, h.us, asP, None))
                    return ap(Const(A, selfUs), paramVars(np_, depth - np_) + [replace(a, depth) for a in args[npJ:]])
        match t:
            case Pi(a, b):
                return Pi(replace(a, depth), replace(b, depth + 1))
            case Lam(a, b):
                return Lam(replace(a, depth), replace(b, depth + 1))
            case App(f, x):
                return App(replace(f, depth), replace(x, depth))
            case _:
                return t

    if m == nestedNoAux:
        return i, []
    pts = unpi(i.types[0].type)[0][:np_]
    newTypes = []
    for t in i.types:
        newTypes.append(IndType(t.name, t.ni, t.type,
                                # 構成子の型の引数は、構成子の型のものを残す（帰納型の型の引数と同じかは addInd が確かめる）
                                [(c, keepPis(np_, cty, replace(stripPis(np_, cty), np_))) for c, cty in t.ctors]))
    k = 0
    while k < len(auxes):
        A, J, Jus, asP, _ = auxes[k]
        dJ = env_get(env, J)
        kJ = indKind(env, J)
        # A の型: Π ps, （J の型の、型の引数に asP を入れた残り）
        jt = instUniv(dJ.lparams, Jus, dJ.type)
        for a in asP:
            match jt:
                case Pi(_, b):
                    jt = inst(b, a)
        ctors = []
        cmap = []
        for cJ in kJ.ctors:
            ct = instUniv(env_get(env, cJ).lparams, Jus, env_get(env, cJ).type)
            for a in asP:
                match ct:
                    case Pi(_, b):
                        ct = inst(b, a)
            cA = f"{A}.{cJ.split('.')[-1]}"
            ctors.append((cA, piAll(pts, replace(ct, np_))))
            cmap.append((cJ, cA))
        auxes[k] = (A, J, Jus, asP, tuple(cmap))
        newTypes.append(IndType(A, kJ.ni, piAll(pts, jt), ctors))
        k += 1
    return IndDecl(i.lparams, np_, newTypes), auxes


def checkUniformOccs(i: IndDecl) -> None:
    """構成子の型に出てくる block の型は、どれも、宣言の宇宙変数と型の引数をそのまま当てた形 `I.{us} p_0 … p_{np-1}` でなければならない。
    計算すると消える所に出ていても拒む（字面で見る）。本物の Lean のカーネルの check_uniform_ind_occs（src/kernel/inductive.cpp）にあたる"""
    names = [t.name for t in i.types]
    selfUs = tuple(LParam(p) for p in i.lparams)

    def go(c: str, depth: int, t: Term) -> None:
        """depth は t の外側の束縛の数（構成子の型の先頭から数える）"""
        h, args = spine(t)
        if isinstance(h, Const) and h.n in names and len(args) <= i.np:
            if not (len(args) == i.np and depth >= i.np and h.us == selfUs and args == paramVars(i.np, depth - i.np)):
                raise TypeCheckError(f"{c} の型で、{h.n} に宣言の宇宙変数と型の引数をそのまま当てていない")
            return
        match t:
            case Pi(a, b) | Lam(a, b):
                go(c, depth, a)
                go(c, depth + 1, b)
            case App(f, x):
                go(c, depth, f)
                go(c, depth, x)
            case Let(ty, v, b):
                go(c, depth, ty)
                go(c, depth, v)
                go(c, depth + 1, b)
            case Proj(_, _, x):
                go(c, depth, x)
            case _:
                pass

    for t in i.types:
        for c, cty in t.ctors:
            go(c, 0, cty)


def whnfPis(m: Mutant, env: Env, fuel: int, ctx: list[Term], a: Term) -> Term:
    """a を計算し、Π になったら、その中身も同じように計算する（Π の左の型はそのまま）。
    本物の Lean のカーネルは、構成子の引数の型をこうして計算しながら Π をほどき、再帰する引数かを決める
    （src/kernel/inductive.cpp の check_positivity・is_rec_argument）"""
    match whnf(m, env, fuel, ctx, a):
        case Pi(d, b):
            return Pi(d, whnfPis(m, env, fuel, [d, *ctx], b))
        case t:
            return t


def paramMismatch(m: Mutant, env: Env, bs: list[Term], pts: list[Term]) -> int | None:
    """型の引数の型 bs を、帰納型の型の引数の型 pts と（計算して）比べ、最初に違う番号を返す。
    本物の Lean のカーネルは is_def_eq で比べる（src/kernel/inductive.cpp）。12.7 で字面の比べから変えた"""
    for j, p in enumerate(pts):
        if j >= len(bs) or not isDefEq(m, env, fuel, list(reversed(pts[:j])), bs[j], p):
            return j
    return None


def addInd(m: Mutant, env: Env, i0: IndDecl) -> Env:
    checkUniformOccs(i0)
    i, auxes = elimNested(m, env, i0)
    block = tuple(t.name for t in i.types)
    auxInfo = {a[0]: (a[1], a[2], a[3], a[4]) for a in auxes}
    nOrig = len(i0.types)
    checkDupUnivParams(i.lparams, block[0])
    recNames = [(t.name + ".rec") if jdx < nOrig else f"{block[0]}.rec_{jdx - nOrig + 1}" for jdx, t in enumerate(i.types)]
    # 足す名前（型・構成子・再帰子）は、環境にまだ無く、互いにも違わなければならない
    # （本物のカーネルは、型・構成子・再帰子を環境に足すたびに check_name で確かめる。src/kernel/inductive.cpp）
    newNames = [n for t in i.types for n in [t.name] + [c for c, _ in t.ctors]] + recNames
    for k, n in enumerate(newNames):
        if env_get(env, n) is not None or n in newNames[:k]:
            raise TypeCheckError(f"{n} はもうある")
    checkUnivParams(i.lparams, [t.type for t in i.types] + [cty for t in i.types for _, cty in t.ctors], block[0])
    univ = None
    pts = None
    indDecls = []
    for jdx, t in enumerate(i.types):
        asSortW(m, env, fuel, [], infer(m, env, fuel, [], t.type))
        allBs, body = unpi(t.type)
        if len(allBs) != i.np + t.ni or not isinstance(body, Sort):
            raise TypeCheckError(f"{t.name} の型が、型の引数と添字の後で Sort になっていない")
        if pts is None:
            pts, univ = allBs[:i.np], body.u
        elif paramMismatch(m, env, allBs[:i.np], pts) is not None or not eqL(m, body.u, univ):
            raise TypeCheckError(f"{t.name} の型の引数か入る宇宙が、{block[0]} と違う")
        indDecls.append(Decl(t.name, Ind(tuple(c for c, _ in t.ctors), i.np, t.ni, block, recNames[jdx],
                                         auxInfo.get(t.name)), t.type, None, i.lparams))
    selfUs = tuple(LParam(p) for p in i.lparams)
    env1 = [*reversed(indDecls), *env]
    reducedOf = {}   # 構成子の名前 ↦ フィールドの型を計算した形にした型（計算しても変わらない構成子は入れない）
    for t in i.types:
        for c, cty in t.ctors:
            asSortW(m, env1, fuel, [], infer(m, env1, fuel, [], cty))
            bs, r = unpi(cty)
            if len(bs) < i.np:
                raise TypeCheckError(f"{c} が型の引数を受け取らない")
            j = paramMismatch(m, env1, bs, pts)
            if j is not None:
                raise TypeCheckError(f"{c} の {j} 番目の型の引数が {t.name} と違う")
            fields = bs[i.np:]
            k = len(fields)
            h, xs = spine(r)
            if not (isConst(t.name, h) and h.us == selfUs and len(xs) == i.np + t.ni
                    and xs[:i.np] == paramVars(i.np, k) and not any(mentionsAny(block, e) for e in xs[i.np:])):
                raise TypeCheckError(f"{c} の結果が {t.name} に型の引数と添字を当てたものでない")
            ctx = list(reversed(pts))
            rfields = []   # フィールドの型を計算した形
            for p, a in enumerate(fields):
                # block の型がどこに出るかは、引数の型を計算してから見る（2026-12-16 に、字面で見るのから変えた）。
                # block の型が出てこない型は、計算しても出てこないので、そのまま
                ar = whnfPis(m, env1, fuel, ctx, a) if mentionsAny(block, a) else a
                kind, _ = classify(block, ar)
                if kind == ArgKind.bad and not (m == mutualOwnOnly and not mentions(t.name, ar)):
                    raise TypeCheckError(f"{c} の引数に {block[0]} が正でない位置に出る")
                if not uniformAt(block, i.np, p, ar):
                    raise TypeCheckError(f"{c} の引数で型の引数が変わっている")
                if not isZero(m, univ):
                    s = asSortW(m, env1, fuel, ctx, infer(m, env1, fuel, ctx, a))
                    if not leqL(m, s, univ):
                        raise TypeCheckError(f"{c} の引数が {t.name} の宇宙に収まらない")
                ctx = [a, *ctx]
                rfields.append(ar)
            if rfields != fields:
                reducedOf[c] = piAll(bs[:i.np] + rfields, r)
    ctorDecls = []
    for jdx, t in enumerate(i.types):
        for j, (c, cty) in enumerate(t.ctors):
            if jdx < nOrig and auxes:
                # 環境には元の型（List Rose → Rose）をしまい、置き換えた型は再帰子を作るときだけ使う
                orig = i0.types[jdx].ctors[j][1]
                ctorDecls.append(Decl(c, Ctor(t.name, j, cty, reducedOf.get(c)), orig, None, i.lparams))
            else:
                ctorDecls.append(Decl(c, Ctor(t.name, j, None, reducedOf.get(c)), cty, None, i.lparams))
    large = largeElim(m, env1, fuel, i, univ, pts)
    # K のような簡約をしてよい: 型が 1 つ、Prop に入り、構成子が 1 つで、フィールドが無い
    t0 = i.types[0]
    kk = len(i.types) == 1 and isZero(m, univ) and len(t0.ctors) == 1 and len(unpi(t0.ctors[0][1])[0]) == i.np
    recDecls = [Decl(indKind(env1, t.name).recName, Recur(t.name, large, kk), Sort(LZero()), None) for t in i.types]
    return [*reversed(recDecls), *reversed(ctorDecls), *env1]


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
            if not fits(m, env, fuel, ctx, tv, ty):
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


def checkDupUnivParams(lparams: tuple, name: str) -> None:
    """同じ宇宙変数を 2 度宣言していないか。本物の Lean のカーネルの check_duplicated_univ_params（src/kernel/environment.cpp）にあたる"""
    for k, p in enumerate(lparams):
        if p in lparams[:k]:
            raise TypeCheckError(f"{name} の宇宙変数 {p} が重なっている")


def checkUnivParams(lparams: tuple, ts: list[Term], name: str) -> None:
    used: list[str] = []
    for t in ts:
        univParamsOf(t, used)
    for p in used:
        if p not in lparams:
            raise TypeCheckError(f"{name} に宣言していない宇宙変数 {p} がある")


def quotType(kind: str) -> tuple[tuple, Term]:
    """商型の 4 つの定数の宇宙変数と型。本物の Lean のカーネルは、これを自分で組み立て、書き出しの型は使わない
    （Lean 4.36.0 の src/kernel/quot.cpp の add_quot）。12.7 で足した"""
    u, v, prop = LParam("u"), LParam("v"), Sort(LZero())
    rel = Pi(Var(0), Pi(Var(1), prop))                      # α → α → Prop（α は 0 番）
    quot = lambda a, r: App(App(Const("Quot", (u,)), a), r)
    if kind == "type":   # Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u
        return ("u",), Pi(Sort(u), Pi(rel, Sort(u)))
    if kind == "ctor":   # Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → Quot r
        return ("u",), Pi(Sort(u), Pi(rel, Pi(Var(1), quot(Var(2), Var(1)))))
    if kind == "lift":   # Quot.lift.{u, v} : {α} → {r} → {β : Sort v} → (f : α → β) → (∀ a b, r a b → f a = f b) → Quot r → β
        h = Pi(Var(3), Pi(Var(4), Pi(App(App(Var(4), Var(1)), Var(0)),
                                     App(App(App(Const("Eq", (v,)), Var(4)), App(Var(3), Var(2))), App(Var(3), Var(1))))))
        return ("u", "v"), Pi(Sort(u), Pi(rel, Pi(Sort(v), Pi(Pi(Var(2), Var(1)), Pi(h, Pi(quot(Var(4), Var(3)), Var(3)))))))
    if kind == "ind":    # Quot.ind.{u} : {α} → {r} → {β : Quot r → Prop} → (∀ a, β (Quot.mk r a)) → ∀ q, β q
        mk = Pi(Var(2), App(Var(1), App(App(App(Const("Quot.mk", (u,)), Var(3)), Var(2)), Var(0))))
        return ("u",), Pi(Sort(u), Pi(rel, Pi(Pi(quot(Var(1), Var(0)), prop), Pi(mk, Pi(quot(Var(3), Var(2)), App(Var(2), Var(0)))))))
    raise TypeCheckError(f"商型の組み込みに {kind} は無い")


def addDecl(m: Mutant, env: Env, d: Decl) -> Env:
    if isinstance(d.kind, QuotK):
        # 商型の 4 つは、書き出しの型を使わず、本物の Lean のカーネルと同じ型を自分で組み立てる。Eq が先に要る
        if env_get(env, "Eq") is None:
            raise TypeCheckError("商型を足す前に Eq が要る")
        ps, ty = quotType(d.kind.kind)
        d = Decl(d.name, d.kind, ty, None, ps)
    if env_get(env, d.name) is not None:
        raise TypeCheckError(f"{d.name} はもうある")
    checkDupUnivParams(d.lparams, d.name)
    checkUnivParams(d.lparams, [d.type] + ([d.value] if d.value is not None else []), d.name)
    u = asSortW(m, env, fuel, [], infer(m, env, fuel, [], d.type))
    # 定理の型は命題でなければならない（本物のカーネルの add_theorem の is_prop。src/kernel/environment.cpp）
    if d.kind == Kind.thm and not isZero(m, u):
        raise TypeCheckError(f"定理 {d.name} の型が命題でない")
    match d.kind, d.value:
        case (Kind.ax, None) | (QuotK(), None):
            pass
        case _, v if v is not None:
            tv = infer(m, env, fuel, [], v)
            if not fits(m, env, fuel, [], tv, d.type):
                raise TypeCheckError(f"{d.name} の値の型が合わない")
        case _:
            raise TypeCheckError("宣言の形がおかしい")
    return [d, *env]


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

# 落ちた理由（step12 で、読めない形は無くなった）
REASONS: list[str] = []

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
        v = o["opaque"]
        name = t.names[v["name"]]
        ps = tuple(t.names[x] for x in v["levelParams"])
        ty, val = e[v["type"]], e[v["value"]]
        settle(m, st, "opaque", [name], None, [ty, val], lambda: Decl(name, Kind.opq, ty, val, ps))
        return
    if "quot" in o:
        v = o["quot"]
        name = t.names[v["name"]]
        ps = tuple(t.names[x] for x in v["levelParams"])
        ty = e[v["type"]]
        # 型は addDecl が組み立てるので、書き出しの型の中の定数には依存しない（12.7 で [ty] から変えた）
        settle(m, st, "商型", [name], None, [], lambda: Decl(name, QuotK(v["kind"]), ty, None, ps))
        return
    if "inductive" in o:
        v = o["inductive"]
        ty0 = v["types"][0]
        I = t.names[ty0["name"]]
        names = [t.names[x["name"]] for x in v["types"]] + [t.names[c["name"]] for c in v["ctors"]] + \
                [t.names[x["name"]] for x in v["recs"]]
        ps = tuple(t.names[x] for x in ty0["levelParams"])
        tys = [(t.names[x["name"]], x["numIndices"], e[x["type"]], x["name"]) for x in v["types"]]
        ctorsBy = {x[3]: [(t.names[c["name"]], e[c["type"]]) for c in v["ctors"] if c["induct"] == x[3]] for x in tys}
        terms = [x[2] for x in tys] + [cty for c in ctorsBy.values() for _, cty in c]
        settle(m, st, "帰納型", names, None, terms,
               lambda: IndDecl(ps, ty0["numParams"], [IndType(n, ni, ty, ctorsBy[k]) for n, ni, ty, k in tys]))
        if passed(st, I):
            compareRecs(m, st, I, v["recs"])
        return
    raise ValueError(o)


def compareRecs(m: Mutant, st: State, I: str, recs: list[dict]) -> None:
    """自分で作った再帰子を、書き出しの再帰子と比べる（型が一字一句同じか、k の印が同じか）"""
    t = st.tables
    for r in recs:
        rn = t.names[r["name"]]
        us = tuple(LParam(t.names[x]) for x in r["levelParams"])
        theirs = t.exprs[r["type"]]
        Ik = next((Ij for Ij in blockOf(st.env, I) if indKind(st.env, Ij).recName == rn), None)
        same = Ik is not None and len(us) == recArity(st.env, Ik) and recType(m, st.env, Ik, us) == theirs
        # K のような簡約をしてよいかの印も比べる（本物の Lean は再帰子を丸ごと比べる。12.7 で足した）
        d = env_get(st.env, rn)
        same = same and d is not None and isinstance(d.kind, Recur) and d.kind.k == r["k"]
        st.recChecks.append((rn, same))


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
    ("構成子の引数の型を計算すると、再帰する引数になる帰納型", "finish-fixtures/fxarena-reducector.ndjson",
     ["constType", "RedCtor", "redDepth", "redDepth_node", "redDepth_fn"]),
    ("インスタンスを通した 2 ^ 64 などの数の計算", "finish-fixtures/fx13-natpow.ndjson", ["pow64", "sub_add_pow32"]),
    ("商型・opaque・相互・入れ子を使う定義と定理", "finish-fixtures/fx12.ndjson",
     ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "isOdd", "isOdd_mk", "quot_ind_ex", "secret", "secret_refl",
      "IsEven", "IsOdd", "even_two", "Tree", "Forest", "treeSize", "treeSize_ex", "Rose", "roseSize", "roseSize_ex",
      "IsEven.casesOn", "Tree.casesOn", "Rose.casesOn"]),
    ("step11 の let・射影・数と文字列の値・η", "detail-fixtures/fx11.ndjson",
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
    ("opaque を展開しないと示せない定理", "finish-fixtures/fx12-opaque.ndjson", "secret_refl"),
    ("相互の帰納型で、別の型が正でない位置に出る", "finish-fixtures/fx12-mutualneg.ndjson", "Tree"),
    ("入れ子の所が正でない位置に出る", "finish-fixtures/fx12-nestedneg.ndjson", "Rose"),
    ("構成子の型の引数が、帰納型の型の引数と違う", "finish-fixtures/fx12-ctorparam.ndjson", "List"),
    # ここから 8 つは、Lean Kernel Arena のテストが見つけた抜け（2026-12-16 に直した）。観察には、上の 4 つとこの 8 つを出す
    ("定理の型が命題でない", "finish-fixtures/fxarena-nonpropthm.ndjson", "notProp"),
    ("定義の宇宙変数が重なっている", "finish-fixtures/fxarena-duplevel-def.ndjson", "dupLevel"),
    ("帰納型の宇宙変数が重なっている", "finish-fixtures/fxarena-duplevel-ind.ndjson", "DupLevelInd"),
    ("再帰子と同じ名前の定義が先にある", "finish-fixtures/fxarena-duprec.ndjson", "DupRec"),
    ("構成子の名前が、自分の再帰子と同じ", "finish-fixtures/fxarena-ctorrec.ndjson", "CtorRec"),
    ("同じ名前の構成子が 2 つある", "finish-fixtures/fxarena-dupctor.ndjson", "DupCtor"),
    ("命題の構造体で、命題でないフィールドに依存するフィールドより後ろを射影する", "finish-fixtures/fxarena-projafter.ndjson", "projAfter"),
    ("計算すると消える所に、型の引数を変えた自分が出てくる", "finish-fixtures/fxarena-erasedocc.ndjson", "ErasedOcc"),
    ("step11: let の値の型が合わない", "detail-fixtures/fx11-letbad.ndjson", "letUnused"),
    ("step11: 命題の構造体から数を射影する", "detail-fixtures/fx11-propproj.ndjson", "MyBox.n"),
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
    recFixtures = ["finish-fixtures/fx12.ndjson", "finish-fixtures/fxarena-reducector.ndjson"]
    if not all(same for f in recFixtures for _, same in readExport(m, fixture(f)).recChecks):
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
        st = readExport(m, prelude)
        same = len([1 for _, s in st.recChecks if s])
        print(f"  Init.Prelude で通った宣言: {len([x for x in st.results if x.root is None])}"
              f"、書き出しと同じ再帰子: {same}/{len(st.recChecks)}")
    print("観察")
    for f, x in [(f, x) for _, f, x in negatives[:12]]:
        print(f"  正しいカーネルで {f} の {x}: {describe(readExport(correct, fixture(f)), x)}")
    print(f"Init.Prelude（{path.name}、{len(prelude)} 行）を正しいカーネルで")
    for line in report(readExport(correct, prelude)):
        print(line)


if __name__ == "__main__":
    main()
