-- 本物の omega を動かして、何をしているか・何ができないかを見る（2026-12-24）。エラーが出る所は、出るのが確かめたいこと
-- 実行: lean OmegaReal.lean → results-omega-real.txt
-- 項の大きさは OmegaSize.lean、小さい版は omega.py
set_option linter.all false

-- 1. 通し例。4 個入りの箱 k 個では n 個が入りきらず、m 個なら入る。なら、m 箱は k 箱より 4 個以上多く入る
section
set_option trace.omega true in
theorem boxes (k n m : Int) (h1 : 4*k < n) (h2 : n ≤ 4*m) : 4*k + 4 ≤ 4*m := by omega
end
#print boxes
set_option pp.proofs true in
#print boxes._proof_1_1
#print axioms boxes
-- 1'. 仮定を 1 つずつ外すと、示せない（どちらも偽になる）
example (k n m : Int) (h2 : n ≤ 4*m) : 4*k + 4 ≤ 4*m := by omega
example (k n m : Int) (h1 : 4*k < n) : 4*k + 4 ≤ 4*m := by omega
-- 1''. 「4 個以上」を「5 個以上」にすると偽
example (k n m : Int) (h1 : 4*k < n) (h2 : n ≤ 4*m) : 4*k + 5 ≤ 4*m := by omega

-- 2. 使う公理。Classical.choice は、使う補題から来る
theorem noNeg (k m : Int) (h1 : k < m) (h2 : m ≤ k) : False := by omega
#print axioms noNeg
#print axioms Lean.Omega.combo_sat'
#print axioms Lean.Omega.tidy_sat
#print axioms Lean.Omega.Constraint.addInequality_sat
#print axioms Lean.Omega.Constraint.combine_sat'
#print axioms Lean.Omega.Constraint.not_sat'_of_isImpossible

-- 3. 自然数の引き算。a - b は「b ≤ a なら引き算、そうでなければ 0」の場合分けになる
set_option trace.omega true in
example (a b : Nat) : a ≤ a - b + b := by omega
example (a b : Nat) : a - b + b = a := by omega
-- 場合分けをしない設定にすると示せない
example (a b : Nat) : a ≤ a - b + b := by omega (splitNatSub := false)

-- 4. 定数での割り算と余り。n / 2 を新しい変数 q にして、2q ≤ n < 2q + 2 を足す
set_option trace.omega true in
example (n : Nat) (h : n / 2 ≥ 3) : n ≥ 6 := by omega
example (n : Int) : n % 2 = 0 ∨ n % 2 = 1 := by omega
example (lo hi : Nat) (h : lo < hi) : lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 < hi := by omega
example (n : Nat) (h : 4 ∣ n) (h2 : n < 4) : n = 0 := by omega
example (n : Nat) : n / 0 = 0 := by omega
-- 変数で割るのは扱えない（どちらも正しい主張）
example (n k : Nat) : n / k ≤ n := by omega
example (n k : Nat) (h : 0 < k) : n % k < k := by omega

-- 5. min・max・if・論理のことば
example (a b : Nat) : min a b ≤ max a b := by omega
example (a b : Int) : (if a < b then a else b) ≤ a := by omega
-- 同じ主張が、自然数だと失敗する。split で場合を分けておけば通る
example (a b : Nat) : (if a < b then a else b) ≤ a := by omega
example (a b : Nat) : (if a < b then a else b) ≤ a := by split <;> omega
example (a b : Nat) : a < b ↔ ¬ b ≤ a := by omega
example (a b : Nat) (h : a < b → b < 3) (h2 : a = 0) : b < 3 := by omega
example (p : Prop) (a b : Nat) (h : a < b ∧ p) : a ≤ b := by omega
example (a b : Nat) (h : ∃ c, a + c = b) : a ≤ b := by omega
-- 数と関係ない命題 p の否定は使えない（正しい主張）
example (p : Prop) (a b : Nat) (h : a < b ∨ p) (hp : ¬ p) : a ≤ b := by omega
-- 「すべての」が付いた仮定は使えない（正しい主張）
example (a : Nat) (h : ∀ x : Nat, x < a) : False := by omega
-- 自分で定義した関数は、中身を見ない（正しい主張）
def f (n : Nat) := n + 1
example (n : Nat) : f n > n := by omega
example (n : Nat) : f n > n := by unfold f; omega

-- 6. 変数どうしのかけ算は、1 つの変数とみなす
example (x y : Int) (h : x * y > 0) : x * y ≥ 1 := by omega
example (x y : Int) (h : x * y > 0) : y * x > 0 := by omega
example (x : Int) : x * x ≥ 0 := by omega
example (x : Int) : (2 + 1) * x = x * 3 := by omega

-- 7. 失敗の表示
-- 本当の反例がある
example (a b : Nat) (h : 2*a ≤ b) : a < b := by omega
-- 解がある（x = 4, y = -1）のに、「使える条件が無い」と出る。等式を解いて変数を消すと、条件が 1 つも残らない
example (x y : Int) (h : 3*x + 5*y = 7) : False := by omega
example : (3*4 + 5*(-1) : Int) = 7 := by decide
-- 自然数なら解が無く、示せる
example (x y : Nat) (h : 3*x + 5*y = 7) : False := by omega

-- 8. 一次式だけで、正しいのに失敗する例
set_option trace.omega true in
example (x y : Int) (h1 : 3*x + 2*y ≤ 1) (h2 : 2*x + 3*y ≥ 1) (h3 : x ≥ 0) : False := by omega
-- 場合を分けてやると通る。だから主張は正しい
theorem noPoint (x y : Int) (h1 : 3*x + 2*y ≤ 1) (h2 : 2*x + 3*y ≥ 1) (h3 : x ≥ 0) : False := by
  have h : x = 0 ∨ x ≥ 1 := by omega
  cases h with
  | inl h => omega
  | inr h => omega
#print axioms noPoint

-- 9. 「または」は、無くても矛盾が見つかるなら場合分けしない
set_option trace.omega true in
example (a b : Int) (h : a = 0 ∨ a = 2) (h1 : a < b) (h2 : b ≤ a) : False := by omega

-- 10. 8 の例は、x を先に消せば見つかる（2026-12-24 に足した）。x を消して出る 2 本を人が足すと、最後は 1 語で通る
example (x y : Int) (h1 : 3*x + 2*y ≤ 1) (h2 : 2*x + 3*y ≥ 1) (h3 : x ≥ 0) : False := by
  have a : 2*y ≤ 1 := by omega
  have b : 5*y ≥ 1 := by omega
  omega
-- 11. where に並ぶ式: n / 2 は変数とみなされるが、n との関係の条件も並ぶ
example (n : Nat) (h : n / 2 ≥ 1) : n ≥ 3 := by omega
-- 負の数の割り算は、小さい方に切り捨てる
example : ((-3 : Int) / 2, (-3 : Int) % 2) = (-2, 1) := by decide
example (n : Int) (h : n = -3) : n / 2 = -2 := by omega
example (a b : Int) (h : ¬ (a ≤ b)) : b + 1 ≤ a := by omega
