"""
simp を 1 歩ずつ止めて、途中のゴールを並べる（2026-12-24）。解説の通し例に使う。
実行: python3 simp_trace.py
"""
from simp import ASSOC, COMM, LEFT, ZERO, Cfg, S, axioms, positives, why

MARK = "歩数の上限: "


def trace(title: str, src: list[str], m=S.correct, most: int = 12) -> None:
    print(f"{title}（{'順序を見る' if m == S.correct else '順序を見ない'}）")
    for i in range(most):
        w = why(Cfg(m, i), False, src)
        if not w.startswith(MARK):
            print(f"  終わり: {w}")
            return
        print(f"  {i + 1}: {w[len(MARK):]}")
    print("  …（ここで打ち切り）")


def ex(rules: str) -> list[str]:
    return [*axioms, f"theorem e : (a : Nat) → (b : Nat) → LEq Nat (add (add zero a) (add zero b)) (add b a) := by intro a; intro b; simp [{rules}]"]


AC3 = "(a : Nat) → (b : Nat) → (c : Nat) → "


def ac2(lhs: str, rhs: str, rules: str = "comm") -> list[str]:
    return [f"theorem e : {COMM} → {AC3}LEq Nat ({lhs}) ({rhs}) := by intro comm; intro a; intro b; intro c; simp [{rules}]"]


def confluent(rules: str) -> list[str]:
    return [f"theorem o : (f : Nat → Nat) → (g : Nat → Nat) → {AC3}LEq Nat (f a) b → ((x : Nat) → LEq Nat (g (f x)) c) → LEq Nat (g b) c → LEq Nat (g (f a)) c := by intro f; intro g; intro a; intro b; intro c; intro h1; intro h2; intro h3; simp [{rules}]"]


def main() -> None:
    trace("(0 + a) + (0 + b) = b + a、[zero_add, add_comm]", ex("zero_add, add_comm"))
    trace("同じゴール、[zero_add, add_comm]", ex("zero_add, add_comm"), S.noOrder)
    trace("同じゴール、[add_comm, zero_add]", ex("add_comm, zero_add"))
    trace("c + (b + a) = (a + b) + c、[comm]", ac2("add c (add b a)", "add (add a b) c"))
    trace("同じゴール", ac2("add c (add b a)", "add (add a b) c"), S.noOrder)
    trace("c + (b + a) = (a + b) + c、[assoc, comm, left]", positives[1][1])
    trace("同じゴール", positives[1][1], S.noOrder)
    print("h1 : f a = b、h2 : ∀ x, g (f x) = c に、h3 : g b = c を足すと、順によらず通る")
    for r in ["h1, h2, h3", "h2, h1, h3"]:
        print(f"  simp [{r}]: {why(Cfg(S.correct, 40), True, confluent(r))}")


if __name__ == "__main__":
    main()
