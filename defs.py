"""
Defs.lean を Python で書き写したもの（2026-12-07）。節の番号・名前・テストの順を Lean にそろえた。
実行: python3 defs.py
出力は Lean の #eval と同じになるはず（`#print axioms` の行を除く）。

Lean との違い
  - Except の代わりに例外（TypeCheckError）を投げる。runProgram は通れば環境を、拒まれれば None を返す
  - 環境は list[Decl]（後から足した宣言が先頭）。Env.get? は env_get で、先頭から最初に合う宣言を返す
  - reach は Lean では末尾再帰だが、燃料が 10000 あり Python の再帰の深さを超えうるので while で書いた。
    たどる順と燃料の減り方は Lean と同じ
  - 文字列の比べは == でよい。Lean の has は `#print axioms` に Classical.choice を付けないための書き方で、
    Python では同じ名前の関数として残しただけ
  - 燃料は Lean と同じ所に渡した（出力を突き合わせるため）
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, auto


# ## 1. 項と宣言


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


@dataclass(frozen=True)
class Const:
    n: str


Term = Var | Sort | Pi | Lam | App | Const


class Kind(Enum):
    defn = auto()
    thm = auto()
    ax = auto()


@dataclass(frozen=True)
class Decl:
    name: str
    kind: Kind
    type: Term
    value: Term | None  # axiom は None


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


# ## 2. わざと壊す場所（変異）


class Mutant(Enum):
    correct = auto()
    selfRef = auto()          # 値を検査するとき、宣言自身を環境に入れておく（再帰を許してしまう）
    noValueCheck = auto()     # 値の型が宣言の型と合うかを確かめない
    noTypeSortCheck = auto()  # 宣言の型が「型」かを確かめない
    dupNames = auto()         # 同じ名前の宣言を足せる
    noDelta = auto()          # whnf が def を展開しない
    axiomsShallow = auto()    # #print axioms が直接使った定数しか見ない


(correct, selfRef, noValueCheck, noTypeSortCheck, dupNames,
 noDelta, axiomsShallow) = Mutant


# ## 3. 番号のずらしと代入（step2 と同じ。const は変数を含まない）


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
        case Const(n):
            return Const(n)
    raise AssertionError(t)


def subst(j: int, s: Term, t: Term) -> Term:
    """番号 j の変数を s で置き換える"""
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
        case Const(n):
            return Const(n)
    raise AssertionError(t)


def inst(body: Term, arg: Term) -> Term:
    """束縛を 1 つ外す: body[0 := arg]"""
    return shift(-1, 0, subst(0, shift(1, 0, arg), body))


# ## 4. 計算と等しさ（δ 簡約が増えた）


def whnf(m: Mutant, env: Env, fuel: int, t: Term) -> Term:
    """先頭を計算する。先頭が def の名前なら、値に置き換えて続ける（δ 簡約）。
    theorem と axiom は展開しない"""
    if fuel == 0:
        return t
    match t:
        case App(f, x):
            match whnf(m, env, fuel - 1, f):
                case Lam(_, b):
                    return whnf(m, env, fuel - 1, inst(b, x))
                case f2:
                    return App(f2, x)
        case Const(n):
            if m == noDelta:
                return Const(n)
            d = env_get(env, n)
            if d is not None and d.kind == Kind.defn and d.value is not None:
                return whnf(m, env, fuel - 1, d.value)
            return Const(n)
        case _:
            return t


def isDefEq(m: Mutant, env: Env, fuel: int, s: Term, t: Term) -> bool:
    """2 つの項が、計算すると同じになるか"""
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
        case Const(a), Const(b):
            return a == b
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
    """型を計算して、Type u の形なら u を返す"""
    match whnf(m, env, fuel, t):
        case Sort(u):
            return u
        case _:
            raise TypeCheckError("型でないもの")


# ## 5. 型検査（const が増えた）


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
        case Const(n):
            d = env_get(env, n)
            if d is not None:
                return d.type
            raise TypeCheckError(f"知らない名前 {n}")
    raise AssertionError(t)


# ## 6. 宣言を足す

fuel = 1000


def addDecl(m: Mutant, env: Env, d: Decl) -> Env:
    if m != dupNames and env_get(env, d.name) is not None:
        raise TypeCheckError(f"{d.name} はもうある")
    if m != noTypeSortCheck:
        asSort(m, env, fuel, infer(m, env, fuel, [], d.type))
    match d.kind, d.value:
        case Kind.ax, None:
            pass
        case Kind.ax, _:
            raise TypeCheckError("axiom に値がある")
        case _, None:
            raise TypeCheckError("値が無い")
        case _, v:
            env2 = [d, *env] if m == selfRef else env
            tv = infer(m, env2, fuel, [], v)
            if m != noValueCheck and not isDefEq(m, env2, fuel, tv, d.type):
                raise TypeCheckError(f"{d.name} の値の型が合わない")
    return [d, *env]


def runProgram(m: Mutant, ds: list[Decl]) -> Env | None:
    """宣言を順に足す。どこかで拒まれたら None（Lean では .error）"""
    env: Env = []
    try:
        for d in ds:
            env = addDecl(m, env, d)
    except TypeCheckError:
        return None
    return env


# ## 7. #print axioms に当たるもの


def consts(t: Term) -> list[str]:
    match t:
        case Var(_):
            return []
        case Sort(_):
            return []
        case Pi(a, b):
            return consts(a) + consts(b)
        case Lam(a, b):
            return consts(a) + consts(b)
        case App(f, x):
            return consts(f) + consts(x)
        case Const(n):
            return [n]
    raise AssertionError(t)


def directDeps(d: Decl) -> list[str]:
    return consts(d.type) + (consts(d.value) if d.value is not None else [])


def reach(env: Env, f: int, todo: list[str], seen: list[str]) -> list[str]:
    """名前から、使っている宣言をたどって集める（燃料はたどる回数）。
    Lean の末尾再帰を while に直した"""
    while f > 0 and todo:
        n, rest = todo[0], todo[1:]
        f -= 1
        if has(seen, n):
            todo = rest
        else:
            d = env_get(env, n)
            ds = directDeps(d) if d is not None else []
            todo = ds + rest
            seen = [n, *seen]
    return seen


def axiomsOf(m: Mutant, env: Env, n: str) -> list[str]:
    """宣言 n が依っている axiom の名前を、宣言した順に返す"""
    if m == axiomsShallow:
        d = env_get(env, n)
        seen = [n, *(directDeps(d) if d is not None else [])]
    else:
        seen = reach(env, 10000, [n], [])
    return [d.name for d in reversed(env) if d.kind == Kind.ax and has(seen, d.name)]


# ## 8. テストに使う宣言

T0 = Sort(0)
T1 = Sort(1)


def arr(a: Term, b: Term) -> Term:
    """依存しない関数の型 a → b"""
    return Pi(a, shift(1, 0, b))


def c(n: str) -> Term:
    return Const(n)


def ap(f: Term, xs: list[Term]) -> Term:
    for x in xs:
        f = App(f, x)
    return f


def mkDef(n: str, ty: Term, v: Term) -> Decl:
    return Decl(n, Kind.defn, ty, v)


def mkThm(n: str, ty: Term, v: Term) -> Decl:
    return Decl(n, Kind.thm, ty, v)


def mkAx(n: str, ty: Term) -> Decl:
    return Decl(n, Kind.ax, ty, None)


# Church 数を名前付きで
churchDecls: list[Decl] = [
    mkDef("CNat", T1, Pi(T0, arr(arr(Var(0), Var(0)), arr(Var(0), Var(0))))),
    mkDef("czero", c("CNat"), Lam(T0, Lam(arr(Var(0), Var(0)), Lam(Var(1), Var(0))))),
    mkDef("csucc", arr(c("CNat"), c("CNat")),
          Lam(c("CNat"), Lam(T0, Lam(arr(Var(0), Var(0)), Lam(Var(1),
              App(Var(1), ap(Var(3), [Var(2), Var(1), Var(0)]))))))),
    mkDef("cone", c("CNat"), App(c("csucc"), c("czero"))),
    mkDef("ctwo", c("CNat"), App(c("csucc"), c("cone"))),
    # λ m n X f x, m X f (n X f x)
    mkDef("cadd", arr(c("CNat"), arr(c("CNat"), c("CNat"))),
          Lam(c("CNat"), Lam(c("CNat"), Lam(T0, Lam(arr(Var(0), Var(0)), Lam(Var(1),
              ap(Var(4), [Var(2), Var(1), ap(Var(3), [Var(2), Var(1), Var(0)])]))))))),
    # ライプニッツの等しさ: a と b が等しいとは、a について成り立つことは全部 b でも成り立つこと
    # LEq A a b := Π (P : A → Type 1), P a → P b
    mkDef("LEq", Pi(T1, arr(Var(0), arr(Var(0), Sort(2)))),
          Lam(T1, Lam(Var(0), Lam(Var(1),
              Pi(arr(Var(2), T1), arr(App(Var(0), Var(2)), App(Var(0), Var(1)))))))),
]

# LEq の反射律: Π (A : Type 1) (a : A), LEq A a a
reflDecl: Decl = mkThm(
    "refl", Pi(T1, Pi(Var(0), ap(c("LEq"), [Var(1), Var(0), Var(0)]))),
    Lam(T1, Lam(Var(0), Lam(arr(Var(1), T1), Lam(App(Var(0), Var(1)), Var(0))))))

# 合格させるプログラム: (名前, 宣言の並び, 最後の宣言が依る axiom)
positives: list[tuple[str, list[Decl], list[str]]] = [
    ("1 + 1 = 2 を計算で", churchDecls + [
        mkThm("one_add_one", ap(c("LEq"), [c("CNat"), ap(c("cadd"), [c("cone"), c("cone")]), c("ctwo")]),
              Lam(arr(c("CNat"), T1), Lam(App(Var(0), ap(c("cadd"), [c("cone"), c("cone")])), Var(0))))],
     []),
    ("等しさの反射律", churchDecls + [reflDecl], []),
    ("等しさの推移律", churchDecls + [
        # Π A a b c, LEq A a b → LEq A b c → LEq A a c := λ A a b c h1 h2 P pa, h2 P (h1 P pa)
        mkThm("trans",
              Pi(T1, Pi(Var(0), Pi(Var(1), Pi(Var(2),
                  arr(ap(c("LEq"), [Var(3), Var(2), Var(1)]),
                      arr(ap(c("LEq"), [Var(3), Var(1), Var(0)]), ap(c("LEq"), [Var(3), Var(2), Var(0)]))))))),
              Lam(T1, Lam(Var(0), Lam(Var(1), Lam(Var(2),
                  Lam(ap(c("LEq"), [Var(3), Var(2), Var(1)]), Lam(ap(c("LEq"), [Var(4), Var(2), Var(1)]),
                      Lam(arr(Var(5), T1), Lam(App(Var(0), Var(5)),
                          ap(Var(2), [Var(1), ap(Var(3), [Var(1), Var(0)])]))))))))))],
     []),
    ("axiom を使った定理", churchDecls + [
        mkAx("magic", Pi(Sort(2), Var(0))),
        mkThm("cheat", ap(c("LEq"), [c("CNat"), c("czero"), c("cone")]),
              App(c("magic"), ap(c("LEq"), [c("CNat"), c("czero"), c("cone")])))],
     ["magic"]),
    ("axiom を間接に使った定理", churchDecls + [
        mkAx("magic", Pi(Sort(2), Var(0))),
        mkThm("cheat", ap(c("LEq"), [c("CNat"), c("czero"), c("cone")]),
              App(c("magic"), ap(c("LEq"), [c("CNat"), c("czero"), c("cone")]))),
        mkThm("cheat2", ap(c("LEq"), [c("CNat"), c("czero"), c("cone")]), c("cheat"))],
     ["magic"]),
]

# 落とさせるプログラム: どれも、どこかの宣言で拒まれなければいけない
negatives: list[tuple[str, list[Decl]]] = [
    ("自分を参照する定義", churchDecls + [
        mkDef("bad", Pi(T1, Var(0)), c("bad"))]),
    ("偽の定理", churchDecls + [
        mkThm("wrong", ap(c("LEq"), [c("CNat"), c("czero"), c("cone")]),
              Lam(arr(c("CNat"), T1), Lam(App(Var(0), c("czero")), Var(0))))]),
    ("型でないものを axiom の型に", churchDecls + [
        mkAx("x", c("czero"))]),
    ("知らない名前", [mkDef("y", T1, c("nothing"))]),
    # X を「中身のある型」で定義して t : X を示し、X を「空の型」で定義し直して t を使う
    ("定義し直して偽を示す", churchDecls + [
        mkDef("X", T1, Pi(T0, arr(Var(0), Var(0)))),
        mkThm("t", c("X"), Lam(T0, Lam(Var(0), Var(0)))),
        mkDef("X", T1, Pi(T0, Var(0))),
        mkThm("boom", Pi(T0, Var(0)), c("t"))]),
]


def lastName(ds: list[Decl]) -> str:
    return ds[-1].name if ds else ""


def posFailures(m: Mutant) -> list[str]:
    out = []
    for n, ds, axs in positives:
        env = runProgram(m, ds)
        if env is None or axiomsOf(m, env, lastName(ds)) != axs:
            out.append(n)
    return out


def negFailures(m: Mutant) -> list[str]:
    return [n for n, ds in negatives if runProgram(m, ds) is not None]


allMutants = [correct, selfRef, noValueCheck, noTypeSortCheck, dupNames, noDelta, axiomsShallow]


def showList(l: list[str]) -> str:
    return "-" if not l else ", ".join(l)


def main() -> None:
    for m in allMutants:
        print(f"MiniLean.Defs.Mutant.{m.name}")
        print(f"  合格させるテストで落ちた: {showList(posFailures(m))}")
        print(f"  落とさせるテストで通った: {showList(negFailures(m))}")

    # ## 9. Lean の theorem に当たるもの
    assert posFailures(correct) == [] and negFailures(correct) == []
    # #print axioms の誤りは、合格させるテスト（axiom の一覧を期待と比べる）でしか捕まらない
    assert posFailures(axiomsShallow) != [] and negFailures(axiomsShallow) == []


if __name__ == "__main__":
    main()
