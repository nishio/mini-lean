"""
Dep.lean を Python で書き写したもの（2026-12-07）。節の番号・名前・テストの順を Lean にそろえた。
実行: python3 dep.py
出力は Lean の #eval と同じになるはず（`#print axioms` の行を除く）。

Python では燃料（最大の歩数）が無くても書ける。ただ、Lean と同じ動きにして出力を突き合わせるため、
同じ所に燃料を渡した。燃料を外した形は、ファイルの最後の whnf_nofuel に置いた。
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, auto


# ## 1. 項（型も項）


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
    a: Term  # λ (x : a), b
    b: Term


@dataclass(frozen=True)
class App:
    f: Term
    x: Term


Term = Var | Sort | Pi | Lam | App


# ## 2. わざと壊す場所（変異）


class Mutant(Enum):
    correct = auto()
    typeInType = auto()      # Type u : Type u にする
    piNoMax = auto()         # Π の宇宙を max u v にせず、中身の宇宙 v にする
    noArgCheck = auto()      # 適用で引数の型を確かめない
    syntacticEq = auto()     # 型の等しさを、計算せずに字面で比べる
    varNoShift = auto()      # 文脈から引いた型の番号をずらさない
    domNoSortCheck = auto()  # λ と Π の引数の型が「型」かを確かめない
    substNoShift = auto()    # 代入で束縛の下に入るとき、入れる項の番号をずらさない


(correct, typeInType, piNoMax, noArgCheck, syntacticEq,
 varNoShift, domNoSortCheck, substNoShift) = Mutant


# ## 3. 番号のずらしと代入


def shift(d: int, c: int, t: Term) -> Term:
    """番号が c 以上の自由変数を d ずらす"""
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
    raise AssertionError(t)


def subst(m: Mutant, j: int, s: Term, t: Term) -> Term:
    """番号 j の変数を s で置き換える"""
    match t:
        case Var(i):
            return s if i == j else Var(i)
        case Sort(u):
            return Sort(u)
        case Pi(a, b):
            s2 = s if m == substNoShift else shift(1, 0, s)
            return Pi(subst(m, j, s, a), subst(m, j + 1, s2, b))
        case Lam(a, b):
            s2 = s if m == substNoShift else shift(1, 0, s)
            return Lam(subst(m, j, s, a), subst(m, j + 1, s2, b))
        case App(f, x):
            return App(subst(m, j, s, f), subst(m, j, s, x))
    raise AssertionError(t)


def inst(m: Mutant, body: Term, arg: Term) -> Term:
    """束縛を 1 つ外す: body[0 := arg]"""
    return shift(-1, 0, subst(m, 0, shift(1, 0, arg), body))


# ## 4. 計算と等しさ


def whnf(m: Mutant, fuel: int, t: Term) -> Term:
    """先頭だけ計算する（弱頭部正規形）"""
    if fuel == 0:
        return t
    match t:
        case App(f, x):
            match whnf(m, fuel - 1, f):
                case Lam(_, b):
                    return whnf(m, fuel - 1, inst(m, b, x))
                case f2:
                    return App(f2, x)
        case _:
            return t


def isDefEq(m: Mutant, fuel: int, s: Term, t: Term) -> bool:
    """2 つの項が、計算すると同じになるか"""
    if fuel == 0:
        return False
    if s == t:
        return True
    if m == syntacticEq:
        return False
    f = fuel - 1
    match whnf(m, f, s), whnf(m, f, t):
        case Var(i), Var(j):
            return i == j
        case Sort(u), Sort(v):
            return u == v
        case Pi(a, b), Pi(a2, b2):
            return isDefEq(m, f, a, a2) and isDefEq(m, f, b, b2)
        case Lam(a, b), Lam(a2, b2):
            return isDefEq(m, f, a, a2) and isDefEq(m, f, b, b2)
        case App(g, x), App(g2, x2):
            return isDefEq(m, f, g, g2) and isDefEq(m, f, x, x2)
        case _:
            return False


class TypeCheckError(Exception):
    pass


def asSort(m: Mutant, fuel: int, t: Term) -> int:
    """型を計算して、Type u の形なら u を返す"""
    match whnf(m, fuel, t):
        case Sort(u):
            return u
        case _:
            raise TypeCheckError("型でないもの")


# ## 5. 型検査


def infer(m: Mutant, fuel: int, ctx: list[Term], t: Term) -> Term:
    match t:
        case Var(i):
            if i < len(ctx):
                ty = ctx[i]
                return ty if m == varNoShift else shift(i + 1, 0, ty)
            raise TypeCheckError("束縛されていない変数")
        case Sort(u):
            return Sort(u if m == typeInType else u + 1)
        case Pi(a, b):
            if m == domNoSortCheck:
                u = 0
            else:
                u = asSort(m, fuel, infer(m, fuel, ctx, a))
            tb = infer(m, fuel, [a, *ctx], b)
            v = asSort(m, fuel, tb)
            return Sort(v if m == piNoMax else max(u, v))
        case Lam(a, b):
            if m != domNoSortCheck:
                asSort(m, fuel, infer(m, fuel, ctx, a))
            tb = infer(m, fuel, [a, *ctx], b)
            return Pi(a, tb)
        case App(f, x):
            tf = infer(m, fuel, ctx, f)
            tx = infer(m, fuel, ctx, x)
            match whnf(m, fuel, tf):
                case Pi(a, b):
                    if m == noArgCheck or isDefEq(m, fuel, a, tx):
                        return inst(m, b, x)
                    raise TypeCheckError("引数の型が合わない")
                case _:
                    raise TypeCheckError("関数でないものに適用した")
    raise AssertionError(t)


# ## 6. 正規形


def nf(m: Mutant, fuel: int, t: Term) -> Term:
    if fuel == 0:
        return t
    f = fuel - 1
    match whnf(m, f, t):
        case Pi(a, b):
            return Pi(nf(m, f, a), nf(m, f, b))
        case Lam(a, b):
            return Lam(nf(m, f, a), nf(m, f, b))
        case App(g, x):
            return App(nf(m, f, g), nf(m, f, x))
        case t2:
            return t2


# ## 7. テストに使う項

T0 = Sort(0)
T1 = Sort(1)


def arr(a: Term, b: Term) -> Term:
    """依存しない関数の型 a → b"""
    return Pi(a, shift(1, 0, b))


idT = Lam(T0, Lam(Var(0), Var(0)))
CNat = Pi(T0, arr(arr(Var(0), Var(0)), arr(Var(0), Var(0))))
czero = Lam(T0, Lam(arr(Var(0), Var(0)), Lam(Var(1), Var(0))))
cone = Lam(T0, Lam(arr(Var(0), Var(0)), Lam(Var(1), App(Var(1), Var(0)))))
ctwo = Lam(T0, Lam(arr(Var(0), Var(0)), Lam(Var(1), App(Var(1), App(Var(1), Var(0))))))
csucc = Lam(CNat, Lam(T0, Lam(arr(Var(0), Var(0)), Lam(Var(1),
        App(Var(1), App(App(App(Var(3), Var(2)), Var(1)), Var(0)))))))

positives: list[tuple[str, Term, Term]] = [
    ("Type 0", T0, T1),
    ("Π の宇宙", Pi(T0, Var(0)), T1),
    ("多相の恒等", idT, Pi(T0, Pi(Var(0), Var(1)))),
    ("Church 数の型", CNat, T1),
    ("Church の 0", czero, CNat),
    ("Church の後者", csucc, arr(CNat, CNat)),
    ("恒等を CNat に", App(App(Lam(T1, Lam(Var(0), Var(0))), CNat), czero), CNat),
    ("依存する適用", Lam(T0, Lam(Var(0), App(App(idT, Var(1)), Var(0)))),
     Pi(T0, Pi(Var(0), Var(1)))),
    ("計算してから比べる",
     Lam(T0, Lam(arr(Var(0), Var(0)), Lam(App(Lam(T0, Var(0)), Var(1)),
                                          App(Var(1), Var(0))))),
     Pi(T0, Pi(arr(Var(0), Var(0)), Pi(App(Lam(T0, Var(0)), Var(1)), Var(2))))),
]

negatives: list[tuple[str, Term]] = [
    ("自由変数", Var(0)),
    ("Type 0 を Type 0 の恒等に", App(idT, T0)),
    ("Π 型を Type 0 の恒等に", App(idT, Pi(T0, Var(0)))),
    ("関数でないものへの適用", Lam(T0, Lam(Var(0), App(Var(0), Var(0))))),
    ("引数の型違い",
     Lam(T0, Lam(T0, Lam(arr(Var(1), Var(1)), Lam(Var(1), App(Var(1), Var(0))))))),
    ("型でないものを引数の型に", Lam(T0, Lam(Var(0), Lam(Var(0), Var(0))))),
    ("Π の中身が型でない", Pi(T0, Lam(T0, Var(0)))),
]

normalForms: list[tuple[str, Term, Term]] = [
    ("後者 0", App(csucc, czero), cone),
    ("後者 後者 0", App(csucc, App(csucc, czero)), ctwo),
    ("恒等を CNat に", App(App(Lam(T1, Lam(Var(0), Var(0))), CNat), czero), czero),
]

fuel = 1000


def check(m: Mutant, t: Term) -> Term | None:
    try:
        return infer(m, fuel, [], t)
    except TypeCheckError:
        return None


def posFailures(m: Mutant) -> list[str]:
    return [n for n, t, ty in positives if check(m, t) != ty]


def negFailures(m: Mutant) -> list[str]:
    return [n for n, t in negatives if check(m, t) is not None]


def sameType(a: Term | None, b: Term | None) -> bool:
    """型が計算すると等しいか（型が付かなかったもの同士も等しいとする）"""
    if a is None or b is None:
        return a is None and b is None
    return isDefEq(correct, fuel, a, b)


def presFailures(m: Mutant) -> list[str]:
    return [n for n, t, _ in positives
            if not sameType(check(correct, nf(m, fuel, t)), check(correct, t))]


def nfFailures(m: Mutant) -> list[str]:
    return [n for n, t, v in normalForms if nf(m, fuel, t) != v]


allMutants = list(Mutant)


def showList(l: list[str]) -> str:
    return "-" if not l else ", ".join(l)


# 燃料なしの whnf。Python ではこれで書ける。止まらない項では RecursionError で落ちる
def whnf_nofuel(t: Term) -> Term:
    match t:
        case App(f, x):
            match whnf_nofuel(f):
                case Lam(_, b):
                    return whnf_nofuel(inst(correct, b, x))
                case f2:
                    return App(f2, x)
        case _:
            return t


def main() -> None:
    for m in allMutants:
        print(f"MiniLean.Dep.Mutant.{m.name}")
        print(f"  合格させるテストで落ちた: {showList(posFailures(m))}")
        print(f"  落とさせるテストで通った: {showList(negFailures(m))}")
        print(f"  計算で型が変わった:       {showList(presFailures(m))}")
        print(f"  正規形が違った:           {showList(nfFailures(m))}")

    # ## 8. Lean の theorem に当たるもの
    assert (posFailures(correct) == [] and negFailures(correct) == []
            and presFailures(correct) == [] and nfFailures(correct) == [])
    assert posFailures(substNoShift) != []
    assert posFailures(noArgCheck) == [] and negFailures(noArgCheck) != []
    assert posFailures(syntacticEq) != [] and negFailures(syntacticEq) == []


if __name__ == "__main__":
    main()
