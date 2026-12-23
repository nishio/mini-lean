-- 本物の Lean の simp で、Simp.lean のテストと同じ形を動かす（2026-12-24）。エラーが出る所は、出るのが確かめたいこと
-- 実行: lean SimpReal.lean
set_option pp.proofs true
set_option linter.all false
set_option linter.unusedSimpArgs false

-- 1. 通し例。simp? は使った等式を並べる
theorem ex1 (f : Nat → Nat → Nat) (z : Nat) (zero_f : ∀ x, f z x = x) (comm : ∀ x y, f x y = f y x) (a b : Nat) :
    f (f z a) (f z b) = f b a := by simp only [zero_f, comm]
#print ex1
-- 1'. 本物の Nat.zero_add と Nat.add_comm を一緒に渡すと、add_comm が先に 0 + a を a + 0 にして、残る
example (a b : Nat) : (0 + a) + (0 + b) = b + a := by simp only [Nat.zero_add, Nat.add_comm]
example (a b : Nat) : (0 + a) + (0 + b) = b + a := by simp only [Nat.add_comm, Nat.zero_add]
example (a b : Nat) : (0 + a) + (0 + b) = b + a := by simp? [Nat.add_comm]
-- 2. 何も渡さなくても、@[simp] の印の付いた等式を使う
example (a : Nat) : 0 + a = a := by simp
example (a : Nat) : 0 + a = a := by simp only
-- 3. 何も進まない
example (a b c d : Nat) (h : a = b) (h2 : c = d) : c = d := by simp only [h]; exact h2
-- 4. 進んだがゴールが残る
example (f : Nat → Nat) (a b : Nat) (h : ∀ x, f x = x) (h2 : a = b) : f a = f b := by simp only [h]; exact h2
example (f : Nat → Nat) (a b : Nat) (h : ∀ x, f x = x) : f a = f b := by simp only [h]
-- 5. 交換律だけ: 並べ替えて止まる
example (a b : Nat) (P : Nat → Prop) (h : P (a + b)) : P (b + a) := by simp only [Nat.add_comm]; trace_state; exact h
example (a b : Nat) (P : Nat → Prop) (h : P (a + b)) : P (a + b) := by simp only [Nat.add_comm]; exact h
-- 5'. 並べ替え
example (a b c : Nat) : c + (b + a) = (a + b) + c := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
-- 6. 右辺が大きくなる等式
example (f : Nat → Nat) (a b : Nat) (h : ∀ x, f x = f (f x)) : f a = b := by simp only [h]
example (f : Nat → Nat) (a b : Nat) (h : ∀ x, f x = f (f x)) : f a = b := by simp (maxSteps := 50) only [h]
-- 7. 条件付き
example (Q : Prop) (a b : Nat) (h : Q → a = b) (q : Q) : a = b := by simp only [h, q]
example (Q : Prop) (a b : Nat) (h : Q → a = b) : a = b := by simp only [h]
example (f : Nat → Nat) (a b : Nat) (h : ∀ x, 0 + x = x → f x = b) : f a = b := by simp only [h, Nat.zero_add]
-- 8. 合流しない組: 当てる順
example (f g : Nat → Nat) (a b c : Nat) (h1 : f a = b) (h2 : ∀ x, g (f x) = c) : g (f a) = c := by simp only [h1, h2]
example (f g : Nat → Nat) (a b c : Nat) (h1 : f a = b) (h2 : ∀ x, g (f x) = c) : g (f a) = c := by simp only [h2, h1]
example (f g : Nat → Nat) (a b c : Nat) (h1 : f a = b) (h2 : ∀ x, g (f x) = c) : g (f a) = c := by simp only [↓h2, h1]
example (f : Nat → Nat) (a b c : Nat) (h1 : f a = b) (h2 : f a = c) : f a = b := by simp only [h1, h2]
example (f : Nat → Nat) (a b c : Nat) (h1 : f a = b) (h2 : f a = c) : f a = b := by simp only [h2, h1]
-- 9. 束縛の中（関数）。項に funext が出る
theorem ex9 (g : (Nat → Nat) → Nat) (f : Nat → Nat) (h : ∀ x, f x = x) : g (fun x => f x + 1) = g (fun x => x + 1) := by simp only [h]
#print ex9
#print axioms ex9
-- 10. ∀ の引数が左辺の fun の中に出る
example (g : (Nat → Nat) → Nat) (h : ∀ a, g (fun x => a + x) = a) (d b : Nat) : g (fun x => b + x) = b := by simp only [h]
example (g : (Nat → Nat) → Nat) (h : ∀ a, g (fun x => a + x) = a) (d b : Nat) : g (fun x => b + x) = b := by rw [h]
example (g : (Nat → Nat) → Nat) (h : ∀ a, g (fun x => a + x) = a) (d : Nat) : g (fun x => x + x) = d := by simp only [h]
