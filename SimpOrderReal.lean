-- 本物の simp only が、0 + a に zero_add と add_comm のどちらを先に当てるか（2026-12-24）。エラーが出る所は、出るのが確かめたいこと
-- 実行: lean SimpOrderReal.lean
set_option linter.all false
theorem my_zero_add (n : Nat) : 0 + n = n := Nat.zero_add n
theorem my_zero_add2 (n : Nat) : 0 + n = n := by induction n with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, ih]
theorem my_comm (m n : Nat) : m + n = n + m := Nat.add_comm m n
-- 0. 並べ替えの等式は 0 + a を a + 0 にする。逆はしない
example (a : Nat) (P : Nat → Prop) (h : P (a + 0)) : P (0 + a) := by simp only [Nat.add_comm]; trace_state; exact h
example (a : Nat) (P : Nat → Prop) (h : P (0 + a)) : P (a + 0) := by simp only [Nat.add_comm]; exact h
-- 1. ライブラリの 2 本
example (a b : Nat) : (0 + a) + (0 + b) = b + a := by simp only [Nat.zero_add, Nat.add_comm]
-- 2. 自分で名前を付け直した zero_add
example (a b : Nat) : (0 + a) + (0 + b) = b + a := by simp only [my_zero_add, Nat.add_comm]
example (a b : Nat) : (0 + a) + (0 + b) = b + a := by simp only [Nat.add_comm, my_zero_add]
example (a b : Nat) : (0 + a) + (0 + b) = b + a := by simp only [my_zero_add2, Nat.add_comm]
-- 3. 自分で名前を付け直した add_comm
example (a b : Nat) : (0 + a) + (0 + b) = b + a := by simp only [Nat.zero_add, my_comm]
example (a b : Nat) : (0 + a) + (0 + b) = b + a := by simp only [my_zero_add, my_comm]
-- 4. zero_add を仮定で渡す
example (a b : Nat) (hz : ∀ n : Nat, 0 + n = n) : (0 + a) + (0 + b) = b + a := by simp only [hz, Nat.add_comm]
-- 5. 2 回に分ける
example (a b : Nat) : (0 + a) + (0 + b) = b + a := by simp only [Nat.zero_add]; simp only [Nat.add_comm]
