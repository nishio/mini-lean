-- omega.py が書き出したもの。実行: python3 omega.py --lean（書き出して、本物の Lean に検査させる）
-- 式は係数の並びで持つ。先頭が定数、残りが変数の係数。値の並びの先頭は 1
def ev : List Int → List Int → Int
  | c :: cs, v :: vs => c * v + ev cs vs
  | _, _ => 0
def comb (p q : Int) : List Int → List Int → List Int
  | [], ys => ys.map (q * ·)
  | x :: xs, [] => p * x :: comb p q xs []
  | x :: xs, y :: ys => (p * x + q * y) :: comb p q xs ys
theorem ev_mul (d : Int) (xs v : List Int) : ev (xs.map (d * ·)) v = d * ev xs v := by
  induction xs generalizing v with
  | nil => simp [ev]
  | cons x xs ih => cases v <;> simp [ev, ih, Int.mul_add, Int.mul_assoc]
theorem ev_comb (p q : Int) (xs ys v : List Int) : ev (comb p q xs ys) v = p * ev xs v + q * ev ys v := by
  induction xs generalizing ys v with
  | nil => simp [comb, ev_mul, ev]
  | cons x xs ih =>
    cases ys <;> cases v <;> simp [ev, comb, ih, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.add_assoc, Int.add_left_comm]
-- 1 段ずつの正しさ。r は、書き出された次の式。Lean が計算した式と同じことを rfl で確かめる
theorem step_le {a b r v : List Int} (h : ev a v ≤ ev b v) (e : r = comb 1 (-1) b a) : 0 ≤ ev r v := by
  subst e; rw [ev_comb]; have := Int.sub_nonneg_of_le h; simpa [Int.sub_eq_add_neg, Int.neg_mul] using this
theorem step_lt {a b r v : List Int} (h : ev a (1 :: v) < ev b (1 :: v)) (e : r = comb 1 1 [-1] (comb 1 (-1) b a)) : 0 ≤ ev r (1 :: v) := by
  subst e; rw [ev_comb, ev_comb]; have := Int.sub_nonneg_of_le (Int.add_one_le_of_lt h)
  simpa [ev, Int.sub_eq_add_neg, Int.neg_mul, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm] using this
theorem step_add {x y r v : List Int} (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ ev x v) (hy : 0 ≤ ev y v)
    (e : r = comb p q x y) : 0 ≤ ev r v := by
  subst e; rw [ev_comb]; exact Int.add_nonneg (Int.mul_nonneg hp hx) (Int.mul_nonneg hq hy)
theorem step_div {xs r v : List Int} {c c' : Int} (d : Int) (hd : 0 < d) (h : 0 ≤ ev (c :: xs) (1 :: v))
    (e : xs = r.map (d * ·)) (e' : c' = c / d) : 0 ≤ ev (c' :: r) (1 :: v) := by
  subst e e'; simp only [ev, Int.mul_one, ev_mul] at *
  rw [← Int.add_mul_ediv_left c _ (Int.ne_of_gt hd)]; exact Int.ediv_nonneg h (Int.le_of_lt hd)
theorem step_end {v : List Int} {c : Int} (n : Nat) (h : 0 ≤ ev (c :: List.replicate n 0) (1 :: v)) (hc : c < 0) : False := by
  have z : ∀ (n : Nat) (v : List Int), ev (List.replicate n 0) v = 0 := by
    intro n; induction n with
    | zero => intro v; simp [ev]
    | succ n ih => intro v; cases v <;> simp [ev, List.replicate, ih]
  simp only [ev, z, Int.mul_one, Int.add_zero] at h; exact Int.not_le_of_gt hc h

-- 1. 正しい版の証拠。全部通るはず
-- 4*k < n, n <= 4*m |- 4*k + 4 <= 4*m
theorem ok1 (k m n : Int) (h1 : (4)*k < (1)*n) (h2 : (1)*n ≤ (4)*m) : (4)*k + (4) ≤ (4)*m := by
  apply Decidable.byContradiction; intro g
  have g : (4)*k + (4) > (4)*m := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [-1, -4, 0, 1] [1, k, m, n] := step_lt (a := [0, 4, 0, 0]) (b := [0, 0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [0, 0, 4, -1] [1, k, m, n] := step_le (a := [0, 0, 0, 1]) (b := [0, 0, 4, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h2) rfl
  have s2 : 0 ≤ ev [3, 4, -4, 0] [1, k, m, n] := step_lt (a := [0, 0, 4, 0]) (b := [4, 4, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s3 : 0 ≤ ev [0, 1, -1, 0] [1, k, m, n] := step_div 4 (by decide) s2 rfl rfl
  have s4 : 0 ≤ ev [-1, -4, 4, 0] [1, k, m, n] := step_add 1 (1) (by decide) (by decide) s0 s1 rfl
  have s5 : 0 ≤ ev [-1, -1, 1, 0] [1, k, m, n] := step_div 4 (by decide) s4 rfl rfl
  have s6 : 0 ≤ ev [-1, 0, 0, 0] [1, k, m, n] := step_add 1 (1) (by decide) (by decide) s3 s5 rfl
  exact step_end 3 s6 (by decide)
-- a <= b, b < c |- a < c
theorem ok2 (a b c : Int) (h1 : (1)*a ≤ (1)*b) (h2 : (1)*b < (1)*c) : (1)*a < (1)*c := by
  apply Decidable.byContradiction; intro g
  have g : (1)*a ≥ (1)*c := by exact Int.not_lt.mp g
  have s0 : 0 ≤ ev [0, -1, 1, 0] [1, a, b, c] := step_le (a := [0, 1, 0, 0]) (b := [0, 0, 1, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [-1, 0, -1, 1] [1, a, b, c] := step_lt (a := [0, 0, 1, 0]) (b := [0, 0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h2) rfl
  have s2 : 0 ≤ ev [0, 1, 0, -1] [1, a, b, c] := step_le (a := [0, 0, 0, 1]) (b := [0, 1, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s3 : 0 ≤ ev [-1, -1, 0, 1] [1, a, b, c] := step_add 1 (1) (by decide) (by decide) s0 s1 rfl
  have s4 : 0 ≤ ev [-1, 0, 0, 0] [1, a, b, c] := step_add 1 (1) (by decide) (by decide) s2 s3 rfl
  exact step_end 3 s4 (by decide)
-- x + y <= 5, y >= x |- 2*x <= 4
theorem ok3 (x y : Int) (h1 : (1)*x + (1)*y ≤ (5)) (h2 : (1)*y ≥ (1)*x) : (2)*x ≤ (4) := by
  apply Decidable.byContradiction; intro g
  have g : (2)*x > (4) := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [5, -1, -1] [1, x, y] := step_le (a := [0, 1, 1]) (b := [5, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [0, -1, 1] [1, x, y] := step_le (a := [0, 1, 0]) (b := [0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h2) rfl
  have s2 : 0 ≤ ev [-5, 2, 0] [1, x, y] := step_lt (a := [4, 0, 0]) (b := [0, 2, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s3 : 0 ≤ ev [-3, 1, 0] [1, x, y] := step_div 2 (by decide) s2 rfl rfl
  have s4 : 0 ≤ ev [5, -2, 0] [1, x, y] := step_add 1 (1) (by decide) (by decide) s0 s1 rfl
  have s5 : 0 ≤ ev [2, -1, 0] [1, x, y] := step_div 2 (by decide) s4 rfl rfl
  have s6 : 0 ≤ ev [-1, 0, 0] [1, x, y] := step_add 1 (1) (by decide) (by decide) s3 s5 rfl
  exact step_end 2 s6 (by decide)
-- 2*x + 2*y = 7 |- False
theorem ok4 (x y : Int) (h1 : (2)*x + (2)*y = (7)) : False := by
  have s0 : 0 ≤ ev [7, -2, -2] [1, x, y] := step_le (a := [0, 2, 2]) (b := [7, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using (Int.le_of_eq h1)) rfl
  have s1 : 0 ≤ ev [3, -1, -1] [1, x, y] := step_div 2 (by decide) s0 rfl rfl
  have s2 : 0 ≤ ev [-7, 2, 2] [1, x, y] := step_le (a := [7, 0, 0]) (b := [0, 2, 2]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using (Int.le_of_eq h1.symm)) rfl
  have s3 : 0 ≤ ev [-4, 1, 1] [1, x, y] := step_div 2 (by decide) s2 rfl rfl
  have s4 : 0 ≤ ev [-1, 0, 0] [1, x, y] := step_add 1 (1) (by decide) (by decide) s1 s3 rfl
  exact step_end 2 s4 (by decide)
-- x = 3 |- x >= 3
theorem ok5 (x : Int) (h1 : (1)*x = (3)) : (1)*x ≥ (3) := by
  apply Decidable.byContradiction; intro g
  have g : (1)*x < (3) := by exact Int.lt_of_not_ge g
  have s1 : 0 ≤ ev [-3, 1] [1, x] := step_le (a := [3, 0]) (b := [0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using (Int.le_of_eq h1.symm)) rfl
  have s2 : 0 ≤ ev [2, -1] [1, x] := step_lt (a := [0, 1]) (b := [3, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s3 : 0 ≤ ev [-1, 0] [1, x] := step_add 1 (1) (by decide) (by decide) s2 s1 rfl
  exact step_end 1 s3 (by decide)
-- x + y + z <= 4, x >= 1, y >= 2, z >= 1 |- x <= 1
theorem ok6 (x y z : Int) (h1 : (1)*x + (1)*y + (1)*z ≤ (4)) (h2 : (1)*x ≥ (1)) (h3 : (1)*y ≥ (2)) (h4 : (1)*z ≥ (1)) : (1)*x ≤ (1) := by
  apply Decidable.byContradiction; intro g
  have g : (1)*x > (1) := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [4, -1, -1, -1] [1, x, y, z] := step_le (a := [0, 1, 1, 1]) (b := [4, 0, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s2 : 0 ≤ ev [-2, 0, 1, 0] [1, x, y, z] := step_le (a := [2, 0, 0, 0]) (b := [0, 0, 1, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h3) rfl
  have s3 : 0 ≤ ev [-1, 0, 0, 1] [1, x, y, z] := step_le (a := [1, 0, 0, 0]) (b := [0, 0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h4) rfl
  have s4 : 0 ≤ ev [-2, 1, 0, 0] [1, x, y, z] := step_lt (a := [1, 0, 0, 0]) (b := [0, 1, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s5 : 0 ≤ ev [2, 0, -1, -1] [1, x, y, z] := step_add 1 (1) (by decide) (by decide) s0 s4 rfl
  have s6 : 0 ≤ ev [0, 0, 0, -1] [1, x, y, z] := step_add 1 (1) (by decide) (by decide) s2 s5 rfl
  have s7 : 0 ≤ ev [-1, 0, 0, 0] [1, x, y, z] := step_add 1 (1) (by decide) (by decide) s3 s6 rfl
  exact step_end 3 s7 (by decide)
-- 3*x <= 10, 3*y <= 10 |- x + y <= 6
theorem ok7 (x y : Int) (h1 : (3)*x ≤ (10)) (h2 : (3)*y ≤ (10)) : (1)*x + (1)*y ≤ (6) := by
  apply Decidable.byContradiction; intro g
  have g : (1)*x + (1)*y > (6) := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [10, -3, 0] [1, x, y] := step_le (a := [0, 3, 0]) (b := [10, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [3, -1, 0] [1, x, y] := step_div 3 (by decide) s0 rfl rfl
  have s2 : 0 ≤ ev [10, 0, -3] [1, x, y] := step_le (a := [0, 0, 3]) (b := [10, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h2) rfl
  have s3 : 0 ≤ ev [3, 0, -1] [1, x, y] := step_div 3 (by decide) s2 rfl rfl
  have s4 : 0 ≤ ev [-7, 1, 1] [1, x, y] := step_lt (a := [6, 0, 0]) (b := [0, 1, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s5 : 0 ≤ ev [-4, 0, 1] [1, x, y] := step_add 1 (1) (by decide) (by decide) s1 s4 rfl
  have s6 : 0 ≤ ev [-1, 0, 0] [1, x, y] := step_add 1 (1) (by decide) (by decide) s3 s5 rfl
  exact step_end 2 s6 (by decide)
-- 2*m <= a + b, a < b |- m < b
theorem ok8 (a b m : Int) (h1 : (2)*m ≤ (1)*a + (1)*b) (h2 : (1)*a < (1)*b) : (1)*m < (1)*b := by
  apply Decidable.byContradiction; intro g
  have g : (1)*m ≥ (1)*b := by exact Int.not_lt.mp g
  have s0 : 0 ≤ ev [0, 1, 1, -2] [1, a, b, m] := step_le (a := [0, 0, 0, 2]) (b := [0, 1, 1, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [-1, -1, 1, 0] [1, a, b, m] := step_lt (a := [0, 1, 0, 0]) (b := [0, 0, 1, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h2) rfl
  have s2 : 0 ≤ ev [0, 0, -1, 1] [1, a, b, m] := step_le (a := [0, 0, 1, 0]) (b := [0, 0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s3 : 0 ≤ ev [-1, 0, 2, -2] [1, a, b, m] := step_add 1 (1) (by decide) (by decide) s0 s1 rfl
  have s4 : 0 ≤ ev [-1, 0, 1, -1] [1, a, b, m] := step_div 2 (by decide) s3 rfl rfl
  have s5 : 0 ≤ ev [-1, 0, 0, 0] [1, a, b, m] := step_add 1 (1) (by decide) (by decide) s2 s4 rfl
  exact step_end 3 s5 (by decide)
-- x < y, y < z |- x + 2 <= z
theorem ok9 (x y z : Int) (h1 : (1)*x < (1)*y) (h2 : (1)*y < (1)*z) : (1)*x + (2) ≤ (1)*z := by
  apply Decidable.byContradiction; intro g
  have g : (1)*x + (2) > (1)*z := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [-1, -1, 1, 0] [1, x, y, z] := step_lt (a := [0, 1, 0, 0]) (b := [0, 0, 1, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [-1, 0, -1, 1] [1, x, y, z] := step_lt (a := [0, 0, 1, 0]) (b := [0, 0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h2) rfl
  have s2 : 0 ≤ ev [1, 1, 0, -1] [1, x, y, z] := step_lt (a := [0, 0, 0, 1]) (b := [2, 1, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s3 : 0 ≤ ev [-2, -1, 0, 1] [1, x, y, z] := step_add 1 (1) (by decide) (by decide) s0 s1 rfl
  have s4 : 0 ≤ ev [-1, 0, 0, 0] [1, x, y, z] := step_add 1 (1) (by decide) (by decide) s2 s3 rfl
  exact step_end 3 s4 (by decide)
-- 2*x + 3*y <= 6, x >= 0, y >= 0 |- x + y <= 3
theorem ok10 (x y : Int) (h1 : (2)*x + (3)*y ≤ (6)) (h2 : (1)*x ≥ 0) (h3 : (1)*y ≥ 0) : (1)*x + (1)*y ≤ (3) := by
  apply Decidable.byContradiction; intro g
  have g : (1)*x + (1)*y > (3) := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [6, -2, -3] [1, x, y] := step_le (a := [0, 2, 3]) (b := [6, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s2 : 0 ≤ ev [0, 0, 1] [1, x, y] := step_le (a := [0, 0, 0]) (b := [0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h3) rfl
  have s3 : 0 ≤ ev [-4, 1, 1] [1, x, y] := step_lt (a := [3, 0, 0]) (b := [0, 1, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s6 : 0 ≤ ev [-2, 0, -1] [1, x, y] := step_add 1 (2) (by decide) (by decide) s0 s3 rfl
  have s7 : 0 ≤ ev [-2, 0, 0] [1, x, y] := step_add 1 (1) (by decide) (by decide) s2 s6 rfl
  exact step_end 2 s7 (by decide)
-- 6*x + 4*y - 2*z = 3 |- False
theorem ok11 (x y z : Int) (h1 : (6)*x + (4)*y + (-2)*z = (3)) : False := by
  have s0 : 0 ≤ ev [3, -6, -4, 2] [1, x, y, z] := step_le (a := [0, 6, 4, -2]) (b := [3, 0, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using (Int.le_of_eq h1)) rfl
  have s1 : 0 ≤ ev [1, -3, -2, 1] [1, x, y, z] := step_div 2 (by decide) s0 rfl rfl
  have s2 : 0 ≤ ev [-3, 6, 4, -2] [1, x, y, z] := step_le (a := [3, 0, 0, 0]) (b := [0, 6, 4, -2]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using (Int.le_of_eq h1.symm)) rfl
  have s3 : 0 ≤ ev [-2, 3, 2, -1] [1, x, y, z] := step_div 2 (by decide) s2 rfl rfl
  have s4 : 0 ≤ ev [-1, 0, 0, 0] [1, x, y, z] := step_add 1 (1) (by decide) (by decide) s1 s3 rfl
  exact step_end 3 s4 (by decide)
#print axioms ok1
-- 2. 壊した版が偽の主張に付けた証拠。全部エラーになるはず
-- swapHyp: 4*k < n, n <= 4*m |- 4*m <= 4*k + 4
theorem bad1_swapHyp (k m n : Int) (h1 : (4)*k < (1)*n) (h2 : (1)*n ≤ (4)*m) : (4)*m ≤ (4)*k + (4) := by
  apply Decidable.byContradiction; intro g
  have g : (4)*m > (4)*k + (4) := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [-1, -4, 0, 1] [1, k, m, n] := step_lt (a := [0, 4, 0, 0]) (b := [0, 0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [0, 0, 4, -1] [1, k, m, n] := step_le (a := [0, 0, 0, 1]) (b := [0, 0, 4, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h2) rfl
  have s2 : 0 ≤ ev [-5, -4, 4, 0] [1, k, m, n] := step_lt (a := [4, 4, 0, 0]) (b := [0, 0, 4, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s3 : 0 ≤ ev [-2, -1, 1, 0] [1, k, m, n] := step_div 4 (by decide) s2 rfl rfl
  have s4 : 0 ≤ ev [-9, -8, 4, 1] [1, k, m, n] := step_add 1 (4) (by decide) (by decide) s0 s3 rfl
  have s5 : 0 ≤ ev [-9, -8, 8, 0] [1, k, m, n] := step_add 1 (1) (by decide) (by decide) s1 s4 rfl
  exact step_end 3 s5 (by decide)
-- swapHyp: a < b |- b < a
theorem bad2_swapHyp (a b : Int) (h1 : (1)*a < (1)*b) : (1)*b < (1)*a := by
  apply Decidable.byContradiction; intro g
  have g : (1)*b ≥ (1)*a := by exact Int.not_lt.mp g
  have s0 : 0 ≤ ev [-1, -1, 1] [1, a, b] := step_lt (a := [0, 1, 0]) (b := [0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [0, -1, 1] [1, a, b] := step_le (a := [0, 1, 0]) (b := [0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s2 : 0 ≤ ev [-1, -2, 2] [1, a, b] := step_add 1 (1) (by decide) (by decide) s0 s1 rfl
  exact step_end 2 s2 (by decide)
-- doubleStrict: x < y |- x + 2 <= y
theorem bad3_doubleStrict (x y : Int) (h1 : (1)*x < (1)*y) : (1)*x + (2) ≤ (1)*y := by
  apply Decidable.byContradiction; intro g
  have g : (1)*x + (2) > (1)*y := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [-1, -1, 1] [1, x, y] := step_lt (a := [0, 1, 0]) (b := [0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [1, 1, -1] [1, x, y] := step_lt (a := [0, 0, 1]) (b := [2, 1, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s2 : 0 ≤ ev [0, 0, 0] [1, x, y] := step_add 1 (1) (by decide) (by decide) s0 s1 rfl
  exact step_end 2 s2 (by decide)
-- doubleStrict: 2*x + 2*y + z <= 3, z >= 1 |- x + y <= 0
theorem bad4_doubleStrict (x y z : Int) (h1 : (2)*x + (2)*y + (1)*z ≤ (3)) (h2 : (1)*z ≥ (1)) : (1)*x + (1)*y ≤ 0 := by
  apply Decidable.byContradiction; intro g
  have g : (1)*x + (1)*y > 0 := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [3, -2, -2, -1] [1, x, y, z] := step_le (a := [0, 2, 2, 1]) (b := [3, 0, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [-1, 0, 0, 1] [1, x, y, z] := step_le (a := [1, 0, 0, 0]) (b := [0, 0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h2) rfl
  have s2 : 0 ≤ ev [-1, 1, 1, 0] [1, x, y, z] := step_lt (a := [0, 0, 0, 0]) (b := [0, 1, 1, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s3 : 0 ≤ ev [1, 0, 0, -1] [1, x, y, z] := step_add 1 (2) (by decide) (by decide) s0 s2 rfl
  have s4 : 0 ≤ ev [0, 0, 0, 0] [1, x, y, z] := step_add 1 (1) (by decide) (by decide) s1 s3 rfl
  exact step_end 3 s4 (by decide)
-- doubleStrict: 2*x <= 5 |- x <= 1
theorem bad5_doubleStrict (x : Int) (h1 : (2)*x ≤ (5)) : (1)*x ≤ (1) := by
  apply Decidable.byContradiction; intro g
  have g : (1)*x > (1) := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [5, -2] [1, x] := step_le (a := [0, 2]) (b := [5, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [2, -1] [1, x] := step_div 2 (by decide) s0 rfl rfl
  have s2 : 0 ≤ ev [-2, 1] [1, x] := step_lt (a := [1, 0]) (b := [0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s3 : 0 ≤ ev [0, 0] [1, x] := step_add 1 (1) (by decide) (by decide) s1 s2 rfl
  exact step_end 1 s3 (by decide)
-- negMul: x >= 1, x >= y |- y >= 1
theorem bad6_negMul (x y : Int) (h1 : (1)*x ≥ (1)) (h2 : (1)*x ≥ (1)*y) : (1)*y ≥ (1) := by
  apply Decidable.byContradiction; intro g
  have g : (1)*y < (1) := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [-1, 1, 0] [1, x, y] := step_le (a := [1, 0, 0]) (b := [0, 1, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [0, 1, -1] [1, x, y] := step_le (a := [0, 0, 1]) (b := [0, 1, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h2) rfl
  have s2 : 0 ≤ ev [0, 0, -1] [1, x, y] := step_lt (a := [0, 0, 1]) (b := [1, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s3 : 0 ≤ ev [-1, 0, 1] [1, x, y] := step_add 1 (-1) (by decide) (by decide) s0 s1 rfl
  have s4 : 0 ≤ ev [-1, 0, 0] [1, x, y] := step_add 1 (1) (by decide) (by decide) s2 s3 rfl
  exact step_end 2 s4 (by decide)
-- divSome: 2*x + 2*y + z <= 3, z >= 1 |- x + y <= 0
theorem bad7_divSome (x y z : Int) (h1 : (2)*x + (2)*y + (1)*z ≤ (3)) (h2 : (1)*z ≥ (1)) : (1)*x + (1)*y ≤ 0 := by
  apply Decidable.byContradiction; intro g
  have g : (1)*x + (1)*y > 0 := by exact Int.lt_of_not_ge g
  have s0 : 0 ≤ ev [3, -2, -2, -1] [1, x, y, z] := step_le (a := [0, 2, 2, 1]) (b := [3, 0, 0, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h1) rfl
  have s1 : 0 ≤ ev [1, -1, -1, -1] [1, x, y, z] := step_div 2 (by decide) s0 rfl rfl
  have s2 : 0 ≤ ev [-1, 0, 0, 1] [1, x, y, z] := step_le (a := [1, 0, 0, 0]) (b := [0, 0, 0, 1]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using h2) rfl
  have s3 : 0 ≤ ev [-1, 1, 1, 0] [1, x, y, z] := step_lt (a := [0, 0, 0, 0]) (b := [0, 1, 1, 0]) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using g) rfl
  have s4 : 0 ≤ ev [0, 0, 0, -1] [1, x, y, z] := step_add 1 (1) (by decide) (by decide) s1 s3 rfl
  have s5 : 0 ≤ ev [-1, 0, 0, 0] [1, x, y, z] := step_add 1 (1) (by decide) (by decide) s2 s4 rfl
  exact step_end 3 s5 (by decide)
