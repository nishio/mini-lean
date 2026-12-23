"""
induction を 1 歩ずつ動かして、ゴールと文脈を並べる（2026-12-24）。解説の通し例に使う。
実行: python3 induction_trace.py
"""
import induction
import simp
from induction import (
    E, J, IndMutant, Induction, accThm, allZLib, allZThm, elabDecl, mirrorLib, mirrorThm, mkMotive, natLib, negatives,
    parseDecl, sizeLib, startSt, step, toRevert, why,
)
from rw import show
from simp import S, Cfg, Simp, runSimp
from surface import St, Term, TypeCheckError, Var, App, Lam, Pi, Const, Sort, elabTerm, getMVar, instM, newMVar, spine


def goalStr(st: St, g: int) -> list[str]:
    d = getMVar(st, g)
    ns = [x for x, _ in d.ctx]
    out = []
    for j in reversed(range(len(d.ctx))):
        x, ty = d.ctx[j]
        out.append(f"{x} : {show(ns[j + 1:], instM(st, ty))}")
    return [*out, f"⊢ {show(ns, instM(st, d.type))}"]


def start(src: list[str]) -> tuple[St, list[int], list]:
    """最後の宣言の手前まで足して、最後の宣言の最初のゴールを返す"""
    st = startSt()
    for line in src[:-1]:
        elabDecl(st, J.correct, True, parseDecl(line))
    d = parseDecl(src[-1])
    g = newMVar(st, [], elabTerm(st, E, [], d.type, None)[0])
    return st, [g], d.body.ts


def trace(title: str, src: list[str], m: IndMutant = J.correct) -> None:
    print(title)
    st, goals, tacs = start(src)
    texts = [x.strip() for x in src[-1].split(":= by")[1].split(";")]
    seen = not any(isinstance(t, Induction) for t in tacs)
    for text, tac in zip(texts, tacs):
        print(f"  ▶ {text}")
        if isinstance(tac, Induction):  # induction の前の intro は、まとめて直前のゴールだけ見せる
            print("    直前のゴール: " + "、".join(goalStr(st, goals[0])))
            seen = True
        if isinstance(tac, Simp):  # simp は、中の 1 歩ずつも見せる
            saved = (st.mvars, st.next)
            for i in range(20):
                try:
                    runSimp(st, Cfg(S.correct, i), 2, goals[0], tac.rules)
                    break
                except TypeCheckError as e:
                    if not str(e).startswith("歩数の上限: "):
                        break
                    print(f"      {i + 1} 歩: {str(e)[len('歩数の上限: '):]}")
                st.mvars, st.next = saved
            st.mvars, st.next = saved
        try:
            goals = step(st, m, goals, tac)
        except TypeCheckError as e:
            print(f"    失敗: {e}")
            return
        for k, g in enumerate(goals):
            if seen and (k == 0 or isinstance(tac, Induction)):
                print(f"    ゴール {k + 1}（全部で {len(goals)}）: " + "、".join(goalStr(st, g)))
        if not goals:
            print("    ゴールは無い")
    if goals:
        print("    終わらない: ゴールが残っている")


def nums(t: Term) -> str:
    """変数を番号のまま表示する"""
    match t:
        case Var(i):
            return f"#{i}"
        case Sort(u):
            return "Prop" if u == 0 else "Type"
        case Const(n, _):
            return n
        case Pi(a, b):
            return f"({nums(a)} → {nums(b)})"
        case Lam(a, b):
            return f"(fun {nums(a)} => {nums(b)})"
        case App():
            f, xs = spine(t)
            return "(" + " ".join(nums(y) for y in [f, *xs]) + ")"
    raise AssertionError(t)


def motive(title: str, src: list[str], m: IndMutant) -> None:
    """induction の直前で止めて、motive を番号のまま見せる"""
    st, goals, tacs = start(src)
    for tac in tacs:
        if isinstance(tac, Induction):
            d = getMVar(st, goals[0])
            ns = [x for x, _ in d.ctx]
            ctx = [ty for _, ty in d.ctx]
            i = ns.index(tac.target.n)
            rev = toRevert(m, ctx, i, [ns.index(x) for x in tac.gens])
            mo = mkMotive(m, ctx, "Nat" if ctx[i] == Const("Nat", 0) else "Tree", i, rev, d.type)
            print(f"{title}（{m.name}）")
            print("  文脈の番号: " + "、".join(f"{x} {j}" for j, x in reversed(list(enumerate(ns)))))
            print("  ゴール: " + nums(d.type) + "  つまり " + show(ns, d.type))
            print("  motive: " + nums(mo) + "  つまり " + show(ns, mo))
            return
        goals = step(st, m, goals, tac)


def main() -> None:
    mirror = [*mirrorLib, mirrorThm]
    trace("1. 木を 2 回ひっくり返すと元の木", mirror)
    trace("1'. induction を使わずに、計算だけで示そうとする", [*mirrorLib, "theorem e : (t : Tree) → LEq Tree (mirror (mirror t)) t := by intro t; intro P; intro h; exact h"])
    trace("1''. 帰納法の仮定を使わない（場合分けだけ）", [*mirrorLib, mirrorThm.replace(", ihl, ihr]", "]")])
    allZ = [*mirrorLib, *allZLib, allZThm]
    trace("2. 変数に関係する仮定 h がある", allZ)
    trace("2'. 同じものを、h を戻さずに（noRevert）", allZ, J.noRevert)
    acc = [*natLib, *sizeLib]
    trace("3. generalizing x", [*acc, accThm("generalizing x ")])
    trace("3'. generalizing を付けない", [*acc, accThm("")])
    bad2 = negatives[1][1]
    motive("4. b = 0 から a = 0", bad2, J.correct)
    motive("4'. 同じゴール", bad2, J.noShift)
    motive("4''. 仮定 h を戻すとき", allZ, J.correct)
    trace("5. b = 0 から a = 0 が、番号をずらし忘れると進んでしまう", bad2, J.noShift)
    trace("6. 偽の主張。戻した仮定は、帰納法の仮定の条件になる", negatives[0][1])
    trace("6'. 同じものを、仮定の型だけ書き換える版で", negatives[0][1], J.hypChanged)
    unused = "theorem u : (P : Nat → Prop) → (Q : Nat → Prop) → Q zero → ((k : Nat) → Q k → Q (succ k)) → (n : Nat) → P n → Q n := by intro P; intro Q; intro h0; intro hs; intro n; intro h; induction n with | zero | succ k ih; exact h0; exact hs k ih"
    trace("7. 使わない仮定 h も戻されて、帰納法の仮定に条件が付く", [unused])
    print("8. step6 の apply は、穴に入れた項の番号を → の中で直さない（induction とは別の、前からあるバグ）")
    src = "theorem b : (A : Prop) → ((C : Prop) → (A → C) → C) → A := by intro A; intro h; {}"
    print("  exact で書く: " + why(J.correct, True, [src.format("exact h A (fun (a : A) => a)")]))
    print("  apply で書く: " + why(J.correct, True, [src.format("apply h; intro a; exact a")]))
    trace("  apply で書いたときのゴール", [src.format("apply h; intro a; exact a")])
    false = "theorem b2 : (A : Prop) → (B : Prop) → B → ((C : Prop) → (B → C) → C) → A := by intro A; intro B; intro hb; intro h; apply h; intro x; exact hb"
    print("  このバグで進む偽の主張: カーネルあり: " + why(J.correct, True, [false]) + " / カーネルなし: " + why(J.correct, False, [false]))
    chain = "theorem c : (T : Nat → Type) → (G : Nat → Prop) → G zero → ((k : Nat) → G k → G (succ k)) → (n : Nat) → (R : T n → Prop) → (v : T n) → R v → G n := by intro T; intro G; intro g0; intro gs; intro n; intro R; intro v; intro h; induction n with | zero | succ k ih; exact g0"
    trace("9. 仮定が芋づるで関係する。h の型 R v に n は出ない", [chain])
    good = induction.toRevert

    def direct(m, ctx, i, gens):  # 2 つ目の決まり（戻すと決めたものに関係するものも戻す）を外す
        return [j for j in good(m, ctx, i, gens) if induction.hasLoose(1, i, induction.typeAt(ctx, j))]
    induction.toRevert = direct
    trace("9'. n が型に出てくるものだけを戻すと、h が古い R と v の話のまま残る", [chain])
    induction.toRevert = good
    print("10. 番号の付け替えの 3 通り: 古い順に c 2、n 1、h : P n 0 と置き、h を戻す（P は定数、ゴールは Q c n h）")
    P = lambda *a: induction.ap(Const("P", 0), list(a))
    Q = lambda *a: induction.ap(Const("Q", 0), list(a))
    print("  motive: " + nums(mkMotive(J.correct, [P(Var(0)), Const("Nat", 0), Const("Nat", 0)], "Nat", 1, [0], Q(Var(2), Var(1), Var(0)))))


if __name__ == "__main__":
    main()
