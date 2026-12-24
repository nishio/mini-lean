"""
grind_mini.py の黒板を、別の素朴な方法と突き合わせる（2026-12-24）。
実行: python3 grind_fuzz.py（約 30 秒。出力は results-grind-fuzz.txt）

1. 合同閉包: でたらめな項と仮定で、「同じ組か」を、全部の対の表を変わらなくなるまで埋める素朴な方法と比べる
2. 証明の取り出し: 同じ組になった対の項をカーネルに検査させ、型が「その対が等しい」かも見る
3. E-matching: 見つけた当て方を、変数に全部の組を入れてみる素朴な方法と比べる
4. 通し例から、仕組みを 1 つずつ外して動かす
"""
import itertools
import random
from collections import Counter

import grind_mini as G
from grind_mini import Board, GrindMutant, Level, M, Rule, matchApp, startSt
from surface import App, Const, N, Term, TypeCheckError, Var, ap, arr, correct, fuel, infer, isDefEq, shift

SEED, CORRECT, MUTANT, PATTERNS = 20261224, 1500, 300, 1500

# 文脈: 外側から a b c d : Nat、f g : Nat → Nat、k : Nat → Nat → Nat、その内側に仮定 h1, h2, …
F1, F2 = arr(N, N), arr(N, arr(N, N))
BASE = [N, N, N, N, F1, F1, F2]


def term(rnd, depth: int, off: int = 0) -> Term:
    """番号は、仮定がまだ無い文脈での番号に off を足したもの"""
    v = lambda i: Var(len(BASE) - 1 - i + off)
    if depth == 0 or rnd.randrange(3) == 0:
        return v(rnd.randrange(4))
    if rnd.randrange(3) < 2:
        return App(v(rnd.choice([4, 5])), term(rnd, depth - 1, off))
    return ap(v(6), [term(rnd, depth - 1, off), term(rnd, depth - 1, off)])


def leq(A: Term, a: Term, b: Term) -> Term:
    return ap(Const("LEq", 0), [A, a, b])


def problem(rnd):
    """(文脈, [(a, b, 仮定の変数)], 仮定に出ない項)。番号は全部の仮定を入れた文脈のもの"""
    n = rnd.randrange(1, 6)
    ctx, eqs = list(reversed(BASE)), []
    for i in range(n):
        if rnd.randrange(8) == 0:  # ときどき、関数どうしの等式 f = g か k a = f
            fs = [Var(len(BASE) - 1 - j) for j in (4, 5)]
            a, b, A = rnd.choice([(*fs, F1), (App(Var(0), term(rnd, 1)), rnd.choice(fs), F1)])
        else:
            a, b, A = term(rnd, 3), term(rnd, 2), N
        ctx = [shift(i, 0, leq(A, a, b)), *ctx]
        eqs.append((shift(n, 0, a), shift(n, 0, b), Var(n - 1 - i)))
    return ctx, eqs, [term(rnd, 3, n) for _ in range(3)]


def board(env, ctx, eqs, extra, m: GrindMutant, rnd) -> Board:
    """項を足すのと、まとめるのを、でたらめに混ぜる"""
    b = Board(env, ctx, m)
    jobs = [("eq", e) for e in eqs] + [("add", t) for t in extra]
    rnd.shuffle(jobs)
    for kind, j in jobs:
        if kind == "eq":
            b.add(j[0])
            b.add(j[1])
            b.todo.append(j)
        else:
            b.add(j)
        if rnd.randrange(2):
            b.close()
    b.close()
    return b


def naive(terms: list[Term], eqs) -> set[tuple[int, int]]:
    """等しい対の表を、反射・対称・推移・合同で、変わらなくなるまで埋める"""
    ix = {t: i for i, t in enumerate(terms)}
    n = len(terms)
    r = [[i == j for j in range(n)] for i in range(n)]
    for a, b, _ in eqs:
        r[ix[a]][ix[b]] = True
    changed = True
    while changed:
        changed = False
        for i in range(n):
            for j in range(n):
                if r[i][j]:
                    continue
                s, t = terms[i], terms[j]
                if (r[j][i] or any(r[i][l] and r[l][j] for l in range(n))
                        or isinstance(s, App) and isinstance(t, App) and r[ix[s.f]][ix[t.f]] and r[ix[s.x]][ix[t.x]]):
                    r[i][j] = changed = True
    return {(i, j) for i in range(n) for j in range(n) if r[i][j]}


def one(rnd, env, m: GrindMutant, c: Counter) -> None:
    ctx, eqs, extra = problem(rnd)
    b = board(env, ctx, eqs, extra, m, rnd)
    terms = list(b.root)
    want = naive(terms, eqs)
    got = {(i, j) for i, s in enumerate(terms) for j, t in enumerate(terms) if b.same(s, t)}
    c["問題"] += 1
    c["項"] += len(terms)
    c["黒板だけが等しいと言った問題"] += bool(got - want)
    c["黒板が見落とした問題"] += bool(want - got)
    pairs = sorted((i, j) for i, j in got if i != j)
    for i, j in rnd.sample(pairs, min(6, len(pairs))):
        s, t = terms[i], terms[j]
        c["取り出した対"] += 1
        pa, pb = (b.up(s), b.up(t)) if m == M.correct else ([], [])
        if pa and len(set(pa) ^ set(pb)) >= 2:  # 出会う所までの矢印の数
            c["矢印を 2 本以上たどる対"] += 1
        try:
            p = b.explain(s, t)
        except TypeCheckError:
            c["取り出せない"] += 1
            continue
        try:
            ty = infer(correct, env, fuel, ctx, p)
            ok = isDefEq(correct, env, fuel, ctx, ty, leq(b.typ[s], s, t))
        except TypeCheckError:
            ok = False
        c["カーネルが通した" if ok else "カーネルが拒んだ"] += 1


# ## E-matching


def pattern(rnd, n: int, depth: int, off: int) -> Term:
    """変数 n 個の形。番号 0〜n - 1 が形の変数"""
    v = lambda i: Var(len(BASE) - 1 - i + off + n)
    k = rnd.randrange(4)
    if depth == 0 or k == 0:
        return Var(rnd.randrange(n)) if rnd.randrange(4) else v(rnd.randrange(4))
    if k < 3:
        return App(v(rnd.choice([4, 5])), pattern(rnd, n, depth - 1, off))
    return ap(v(6), [pattern(rnd, n, depth - 1, off), pattern(rnd, n, depth - 1, off)])


def evalPat(b: Board, n: int, p: Term, s: tuple):
    """変数に組の代表を入れたとき、形がどの組になるか。黒板に無ければ None"""
    if isinstance(p, Var) and p.i < n:
        return s[p.i]
    if isinstance(p, App):
        f, x = evalPat(b, n, p.f, s), evalPat(b, n, p.x, s)
        return next((b.root[t] for t in b.root if isinstance(t, App) and b.root[t.f] == f and b.root[t.x] == x),
                    None) if f is not None and x is not None else None
    return b.root.get(shift(-n, 0, p))


def oneMatch(rnd, env, m: GrindMutant, c: Counter) -> None:
    ctx, eqs, extra = problem(rnd)
    n = rnd.choice([1, 2])
    p = pattern(rnd, n, 3, len(eqs))
    if not isinstance(p, App) or not all(G.occurs(i, p) for i in range(n)):
        return
    b = board(env, ctx, eqs, extra + G.grounds(n, p), M.correct, rnd)
    b.m = m
    got = {tuple(b.root[a] for a in s) for u in b.root if isinstance(u, App) and b.plain(u.f)
           for s in matchApp(b, n, p, u, (None,) * n)}
    roots = [r for r in b.members if b.typ[r] == N]
    want = {s for s in itertools.product(roots, repeat=n) if evalPat(b, n, p, s) is not None}
    c["形"] += 1
    c["当て方"] += len(want)
    c["当て方が 1 つ以上ある形"] += bool(want)
    c["余計に見つけた形"] += bool(got - want)
    c["見落とした形"] += bool(want - got)


# ## 通し例から、仕組みを 1 つずつ外す


def without() -> None:
    print("通し例（f a = b と ∀ x, g (f x) = c から g b = c）から、仕組みを 1 つずつ外す")
    run = lambda: G.why(M.correct, Level.kernel, G.through)
    print(f"  そのまま: {run()}")
    keep = Board.check
    Board.check = lambda self, t: self.table.setdefault(self.key(t), t)
    print(f"  合同でまとめない: {run()}")
    Board.check = keep
    keep = G.ematch

    def exact(b, n, p, t, s):
        if isinstance(p, Var) and p.i < n or not isinstance(p, App) or not G.rw.hasLoose(n, 0, p):
            return keep(b, n, p, t, s)
        return matchApp(b, n, p, t, s) if isinstance(t, App) else []
    G.ematch = exact
    print(f"  E-matching で、同じ組の別の項を見ない: {run()}")
    G.ematch = keep
    print(f"  向きを直さない（noFlip）: {G.why(M.noFlip, Level.kernel, G.through)}")


def main() -> None:
    env = startSt().env
    without()
    print("素朴な方法との突き合わせ")
    for m in M:
        if m in (M.looseMatch, M.looseDirect):
            continue  # E-matching だけを壊す版
        rnd, c = random.Random(SEED), Counter()
        for _ in range(CORRECT if m == M.correct else MUTANT):
            one(rnd, env, m, c)
        print(f"  {m.name}: " + "、".join(f"{k} {v}" for k, v in c.items()))
    print("E-matching の突き合わせ")
    for m in (M.correct, M.looseMatch):
        rnd, c = random.Random(SEED), Counter()
        for _ in range(PATTERNS if m == M.correct else MUTANT):
            oneMatch(rnd, env, m, c)
        print(f"  {m.name}: " + "、".join(f"{k} {v}" for k, v in c.items()))


if __name__ == "__main__":
    main()
