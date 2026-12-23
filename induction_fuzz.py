"""
induction が作る項を、でたらめな文脈で確かめる（2026-12-24）。
実行: python3 induction_fuzz.py

変数と仮定をでたらめに並べた文脈と、でたらめなゴールを作り、その中の Nat か Tree の変数で induction を動かす。
場合ごとのゴールは「文脈の全部から、そのゴールを出す」という公理で埋める。公理の型も、できた項も、カーネルに検査させる。
motive・番号・帰納法の仮定のどれかがずれていれば、カーネルが拒む。
"""
import random
from collections import Counter

from induction import J, IndMutant, Induction, runInduction, startSt, typeAt
from surface import (
    Const, Decl, Kind, P0, Pi, SIdent, T0, Term, TypeCheckError, Var, addDecl, ap, arr, assign, c, correct, instM,
    lamAll, mvTerm, newMVar, piAll, N,
)

SEED, CORRECT, MUTANT = 20261224, 3000, 500

axioms: list[tuple[str, Term]] = [
    ("T", arr(N, T0)),
    ("F", Pi(N, Pi(ap(c("T"), [Var(0)]), P0))),  # (n : Nat) → T n → Prop
    ("R", arr(N, arr(N, P0))),
    ("S", arr(c("Tree"), arr(N, P0))),
]


def ofType(ctx: list[Term], ty: Term) -> list[int]:
    return [j for j in range(len(ctx)) if typeAt(ctx, j) == ty]


def prop(rnd, ctx: list[Term], depth: int) -> Term:
    """文脈の変数を使った命題（か、命題の →・∀）"""
    nats, trees = ofType(ctx, N), ofType(ctx, c("Tree"))
    vs = [j for j in range(len(ctx)) if isinstance(ctx[j], type(ap(N, [N]))) and ctx[j].f == c("T")]
    k = rnd.randrange(6)
    if k == 0 and depth > 0:
        a = prop(rnd, ctx, depth - 1)
        return Pi(a, prop(rnd, [a, *ctx], depth - 1))
    if k == 1 and depth > 0:
        a = rnd.choice([N, c("Tree")])
        return Pi(a, prop(rnd, [a, *ctx], depth - 1))
    if k == 2 and vs:
        j = rnd.choice(vs)
        return ap(c("F"), [typeAt(ctx, j).x, Var(j)])
    if k == 3 and trees and nats:
        return ap(c("S"), [Var(rnd.choice(trees)), Var(rnd.choice(nats))])
    return ap(c("R"), [Var(rnd.choice(nats)), Var(rnd.choice(nats))]) if nats else c("TrueP")


def case(rnd) -> tuple[list[Term], Term]:
    ctx: list[Term] = [rnd.choice([N, c("Tree")])]
    for _ in range(rnd.randrange(2, 8)):
        nats = ofType(ctx, N)
        k = rnd.randrange(5)
        if k == 0:
            ty = N
        elif k == 1:
            ty = c("Tree")
        elif k == 2 and nats:
            ty = ap(c("T"), [Var(rnd.choice(nats))])
        else:
            ty = prop(rnd, ctx, 1)
        ctx = [ty, *ctx]
    nats = ofType(ctx, N)
    if nats and rnd.randrange(5) == 0:
        return ctx, ap(c("T"), [Var(rnd.choice(nats))])  # データのゴール
    return ctx, prop(rnd, ctx, 2)


def closed(ctx: list[Term], f, t: Term) -> Term:
    return f(list(reversed(ctx)), t)


def one(rnd, base, m: IndMutant) -> str:
    ctx, G = case(rnd)
    st = startSt()
    st.env = base
    names = [f"v{len(ctx) - 1 - j}" for j in range(len(ctx))]
    i = rnd.choice(ofType(ctx, N) + ofType(ctx, c("Tree")))
    gens = [names[j] for j in range(len(ctx)) if j != i and rnd.randrange(5) == 0]
    g = newMVar(st, list(zip(names, ctx)), G)
    goals = runInduction(st, m, g, Induction(SIdent(names[i]), gens, None))
    env = base
    try:
        for q, h in enumerate(goals):
            d = dict(st.mvars)[h]
            hctx = [ty for _, ty in d.ctx]
            env = addDecl(correct, env, Decl(f"goal{q}", Kind.ax, closed(hctx, piAll, d.type), None))
            assign(st, h, ap(Const(f"goal{q}", 0), [Var(j) for j in reversed(range(len(hctx)))]))
        addDecl(correct, env, Decl("t", Kind.thm, closed(ctx, piAll, G), closed(ctx, lamAll, instM(st, mvTerm(g)))))
    except TypeCheckError:
        return "拒んだ"
    return "通した"


def main() -> None:
    base = startSt().env
    for n, ty in axioms:
        base = addDecl(correct, base, Decl(n, Kind.ax, ty, None))
    print("でたらめな文脈で、できた項をカーネルが通したか")
    for m in IndMutant:
        if m == J.dropCase or m == J.noElimCheck:
            continue  # 残した穴は埋めないので必ず拒む / Prop の帰納型を使わないので差が出ない
        rnd = random.Random(SEED)
        n = CORRECT if m == J.correct else MUTANT
        r = Counter(one(rnd, base, m) for _ in range(n))
        print(f"  {m.name}: {n} 個のうち、通した {r['通した']}、拒んだ {r['拒んだ']}")


if __name__ == "__main__":
    main()
