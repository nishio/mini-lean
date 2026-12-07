"""
Stlc.lean を Python で書き写したもの（2026-12-07）。並べて読むため、節の番号・名前・順番を Lean にそろえた。
実行: python3 stlc.py
出力は Lean の #eval と同じになるはず（`#print axioms` の 2 行を除く）。読み比べの注は compare.md。

Lean との違いのうち、書き方で埋めたもの:
  - inductive → frozen な dataclass の和（`Term = Var | Lam | ...`）。== と hash は dataclass が作る
  - match 式 → Python 3.10 の match 文
  - Except String Ty → 例外 TypeCheckError（do 記法の ← は「失敗したらそのまま外へ」なので、例外の素通りと同じ）
  - Option Term → Term | None
  - 構造的な再帰で止まること → Python は確かめない
  - theorem ... := by decide → 最後の assert（動かして確かめるだけで、証明ではない）
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, auto


# ## 1. 型と項


@dataclass(frozen=True)
class TyNat:
    pass


@dataclass(frozen=True)
class Arr:
    a: Ty
    b: Ty


Ty = TyNat | Arr


@dataclass(frozen=True)
class Var:
    """変数は de Bruijn 添字: Var(0) はいちばん内側の λ が束縛したもの"""
    i: int


@dataclass(frozen=True)
class Lam:
    a: Ty
    body: Term


@dataclass(frozen=True)
class App:
    f: Term
    x: Term


@dataclass(frozen=True)
class Zero:
    pass


@dataclass(frozen=True)
class Succ:
    n: Term


Term = Var | Lam | App | Zero | Succ

NAT = TyNat()


# ## 2. わざと壊す場所（変異）
# correct 以外は、カーネルを 1 か所だけ壊した版。


class Mutant(Enum):
    correct = auto()
    noArgCheck = auto()    # 適用で引数の型を確かめない
    appAnyFun = auto()     # 関数でないものへの適用を nat として通す
    succNoCheck = auto()   # succ の中身が nat かを確かめない
    lamNoExtend = auto()   # λ の中で文脈を伸ばさない
    varOffByOne = auto()   # 変数を 1 つずれて引く
    substNoShift = auto()  # 代入で λ の下に入るとき、入れる項の番号をずらさない


correct, noArgCheck, appAnyFun, succNoCheck, lamNoExtend, varOffByOne, substNoShift = Mutant


# ## 3. 型検査
# 文脈 ctx は、内側の束縛から順に並べた型のリスト。ctx[i] が Var(i) の型。
# Lean は ctx を先頭に足す（a :: ctx）。Python でも同じ向きにそろえた（[a, *ctx]）。


class TypeCheckError(Exception):
    pass


def infer(m: Mutant, ctx: list[Ty], t: Term) -> Ty:
    match t:
        case Var(i):
            j = i + 1 if m == varOffByOne else i
            if j < len(ctx):
                return ctx[j]
            raise TypeCheckError("束縛されていない変数")
        case Lam(a, b):
            ctx2 = ctx if m == lamNoExtend else [a, *ctx]
            tb = infer(m, ctx2, b)
            return Arr(a, tb)
        case App(f, x):
            tf = infer(m, ctx, f)
            tx = infer(m, ctx, x)
            match tf:
                case Arr(a, b):
                    if m == noArgCheck or a == tx:
                        return b
                    raise TypeCheckError("引数の型が合わない")
                case TyNat():
                    if m == appAnyFun:
                        return NAT
                    raise TypeCheckError("関数でないものに適用した")
        case Zero():
            return NAT
        case Succ(n):
            tn = infer(m, ctx, n)
            if m == succNoCheck or tn == NAT:
                return NAT
            raise TypeCheckError("succ の中身が nat でない")
    raise AssertionError(t)  # Lean では全部の場合を書いたことを Lean が確かめるので、この行は要らない


# ## 4. 計算: shift と subst（TAPL 6.2 の形）


def shift(d: int, c: int, t: Term) -> Term:
    """番号が c 以上の自由変数を d ずらす"""
    match t:
        case Var(i):
            # Lean の Int.toNat は負の数を 0 にする。同じにした
            return Var(i) if i < c else Var(max(0, i + d))
        case Lam(a, b):
            return Lam(a, shift(d, c + 1, b))
        case App(f, x):
            return App(shift(d, c, f), shift(d, c, x))
        case Zero():
            return Zero()
        case Succ(n):
            return Succ(shift(d, c, n))
    raise AssertionError(t)


def subst(m: Mutant, j: int, s: Term, t: Term) -> Term:
    """番号 j の変数を s で置き換える。λ の下に入るたびに j と s の番号を 1 ずらす"""
    match t:
        case Var(i):
            return s if i == j else Var(i)
        case Lam(a, b):
            s2 = s if m == substNoShift else shift(1, 0, s)
            return Lam(a, subst(m, j + 1, s2, b))
        case App(f, x):
            return App(subst(m, j, s, f), subst(m, j, s, x))
        case Zero():
            return Zero()
        case Succ(n):
            return Succ(subst(m, j, s, n))
    raise AssertionError(t)


def beta(m: Mutant, body: Term, arg: Term) -> Term:
    """(λ. body) arg → body[0 := arg]。外した λ のぶん、残りの番号を 1 減らす"""
    return shift(-1, 0, subst(m, 0, shift(1, 0, arg), body))


def step(m: Mutant, t: Term) -> Term | None:
    """左端・外側から 1 歩。λ の下も簡約する（正規形まで行くため）"""
    match t:
        case App(Lam(_, b), x):
            return beta(m, b, x)
        case App(f, x):
            f2 = step(m, f)
            if f2 is not None:
                return App(f2, x)
            x2 = step(m, x)
            return None if x2 is None else App(f, x2)
        case Lam(a, b):
            b2 = step(m, b)
            return None if b2 is None else Lam(a, b2)
        case Succ(n):
            n2 = step(m, n)
            return None if n2 is None else Succ(n2)
        case _:
            return None


def normalize(m: Mutant, fuel: int, t: Term) -> Term:
    # Lean は燃料で構造的な再帰にしている。Python ではループで同じことをする
    for _ in range(fuel):
        t2 = step(m, t)
        if t2 is None:
            return t
        t = t2
    return t


# ## 5. テスト

natToNat = Arr(NAT, NAT)

# 合格させるテスト: (名前, 項, 期待する型)
positives: list[tuple[str, Term, Ty]] = [
    ("恒等", Lam(NAT, Var(0)), natToNat),
    ("定数", Lam(NAT, Lam(natToNat, Var(1))), Arr(NAT, Arr(natToNat, NAT))),
    ("2 回適用", Lam(natToNat, Lam(NAT, App(Var(1), App(Var(1), Var(0))))),
     Arr(natToNat, natToNat)),
    ("2", Succ(Succ(Zero())), NAT),
    ("succ を適用", App(Lam(NAT, Succ(Var(0))), Zero()), NAT),
    ("K を 2 回適用", App(App(Lam(NAT, Lam(NAT, Var(1))), Succ(Zero())), Zero()), NAT),
    # λz. (λx. λy. x) z  → λz. λy. z 。λ の下での代入で番号をずらすかが効く
    ("λ の下の代入", Lam(NAT, App(Lam(NAT, Lam(natToNat, Var(1))), Var(0))),
     Arr(NAT, Arr(natToNat, NAT))),
]

# 落とさせるテスト: (名前, 項)。どれも型が付いてはいけない
negatives: list[tuple[str, Term]] = [
    ("自由変数", Var(0)),
    ("λ の外を指す", Lam(NAT, Var(1))),
    ("0 に適用", App(Zero(), Zero())),
    ("引数の型違い", App(Lam(NAT, Var(0)), Lam(NAT, Var(0)))),
    ("自己適用", Lam(natToNat, App(Var(0), Var(0)))),
    ("関数の succ", Succ(Lam(NAT, Var(0)))),
]

# 正規形が分かっている例: (名前, 項, 正規形)
normalForms: list[tuple[str, Term, Term]] = [
    ("succ を適用", App(Lam(NAT, Succ(Var(0))), Zero()), Succ(Zero())),
    ("K を 2 回適用", App(App(Lam(NAT, Lam(NAT, Var(1))), Succ(Zero())), Zero()), Succ(Zero())),
    ("λ の下の代入", Lam(NAT, App(Lam(NAT, Lam(natToNat, Var(1))), Var(0))),
     Lam(NAT, Lam(natToNat, Var(1)))),
]

fuel = 50


def tryInfer(m: Mutant, ctx: list[Ty], t: Term) -> Ty | None:
    """Lean の Except の .ok / .error に当たるものを、型 / None で返す"""
    try:
        return infer(m, ctx, t)
    except TypeCheckError:
        return None


def posFailures(m: Mutant) -> list[str]:
    """合格させるテストのうち、期待の型にならなかったもの"""
    return [n for n, t, ty in positives if tryInfer(m, [], t) != ty]


def negFailures(m: Mutant) -> list[str]:
    """落とさせるテストのうち、型が付いてしまったもの"""
    return [n for n, t in negatives if tryInfer(m, [], t) is not None]


def presFailures(m: Mutant) -> list[str]:
    """計算の前後で型が変わったもの（型の保存。検査器は正しい版を使い、計算だけ変異させる）
    Lean では Except に DecidableEq が無いので sameResult を書いた。Python は None 同士も == で比べられる"""
    return [n for n, t, _ in positives
            if tryInfer(correct, [], normalize(m, fuel, t)) != tryInfer(correct, [], t)]


def nfFailures(m: Mutant) -> list[str]:
    """正規形が期待と違ったもの"""
    return [n for n, t, nf in normalForms if normalize(m, fuel, t) != nf]


allMutants = [correct, noArgCheck, appAnyFun, succNoCheck, lamNoExtend, varOffByOne, substNoShift]


def showList(l: list[str]) -> str:
    return "-" if not l else ", ".join(l)


def main() -> None:
    for m in allMutants:
        print(f"MiniLean.Stlc.Mutant.{m.name}")
        print(f"  合格させるテストで落ちた: {showList(posFailures(m))}")
        print(f"  落とさせるテストで通った: {showList(negFailures(m))}")
        print(f"  計算で型が変わった:       {showList(presFailures(m))}")
        print(f"  正規形が違った:           {showList(nfFailures(m))}")

    # ## 6. Lean の theorem に当たるもの。Python では動かして確かめるだけ
    assert (posFailures(correct) == [] and negFailures(correct) == []
            and presFailures(correct) == [] and nfFailures(correct) == [])
    assert posFailures(noArgCheck) == [] and negFailures(noArgCheck) != []
    assert posFailures(appAnyFun) == [] and negFailures(appAnyFun) != []
    assert posFailures(succNoCheck) == [] and negFailures(succNoCheck) != []
    assert (posFailures(substNoShift) == [] and negFailures(substNoShift) == []
            and presFailures(substNoShift) != [])


if __name__ == "__main__":
    main()
