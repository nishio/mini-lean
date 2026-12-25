"""
戻し忘れの版（noRevert）が、でたらめな 500 個のうち 22 個で拒まれた理由を分ける（2026-12-25）。
実行: python3 induction_norevert.py

induction_fuzz.py と同じ種・同じ順で問題を作り、拒まれた問題ごとに、戻し忘れた仮定がどこに出てくるかを見る。
"""
import random
from collections import Counter

import induction_fuzz as F
from induction import J, hasLoose, typeAt
from surface import Decl, Kind, addDecl, correct

seen: dict = {}
case0, run0 = F.case, F.runInduction


def case(rnd):
    seen["case"] = case0(rnd)
    return seen["case"]


def run(st, m, g, t):
    seen["tac"] = t
    return run0(st, m, g, t)


def main() -> None:
    F.case, F.runInduction = case, run
    base = F.startSt().env
    for n, ty in F.axioms:
        base = addDecl(correct, base, Decl(n, Kind.ax, ty, None))
    rnd, count, rest = random.Random(F.SEED), Counter(), []
    for q in range(F.MUTANT):
        r = F.one(rnd, base, J.noRevert)
        ctx, goal = seen["case"]
        names = [f"v{len(ctx) - 1 - j}" for j in range(len(ctx))]
        i = next(j for j in range(len(ctx)) if F.SIdent(names[j]) == seen["tac"].target)
        gens = [j for j in range(len(ctx)) if names[j] in seen["tac"].gens]
        # 戻すべきだった仮定: 型に、帰納法の変数か、戻す変数・仮定が出てくるもの（壊していない版の決まりと同じ）
        out, lost = [i], []
        for j in reversed(range(len(ctx))):
            if j in gens:
                out.append(j)
            elif j != i and any(hasLoose(1, k, typeAt(ctx, j)) for k in out):
                out.append(j)
                lost.append(j)
        places = []
        if any(hasLoose(1, j, goal) for j in lost):
            places.append("示したいこと")
        if any(hasLoose(1, j, typeAt(ctx, k)) for j in lost for k in gens):
            places.append("generalizing で戻した仮定の型")
        count[r, "と".join(places) or "どちらにも出ない"] += 1
        if r == "拒んだ" and not places:
            rest.append((q, names[i], [names[g] for g in gens], [(names[j], str(typeAt(ctx, j))) for j in reversed(range(len(ctx)))], str(goal)))
    print("戻し忘れの版（noRevert）、500 個。戻し忘れた仮定が出てくる所")
    for (r, p), n in sorted(count.items()):
        print(f"  {r} / {p}: {n}")
    for x in rest:
        print("  どちらにも出ないのに拒まれた:", x)


if __name__ == "__main__":
    main()
