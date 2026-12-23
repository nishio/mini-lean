-- 本物の Lean の rw で、Rw.lean のテストと同じ形を動かす（2026-12-24）。エラーが出る所は、出るのが確かめたいこと
-- 実行: lean RwReal.lean
set_option pp.proofs true

-- 通し例。同じ台本で通る。できる項は Eq.mpr と congrArg
theorem step (k : Nat) (ih : 0 + k = k) : 0 + (k + 1) = k + 1 := by rw [Nat.add_succ, ih]
#print step

-- 1. 書き換える所が無い
example (a b c : Nat) (h : a = b) : c = c := by rw [h]
-- 2. 束縛の変数を含む所
example (f : Nat → Nat) (h : ∀ x, f x = x) : ∀ y, f y = y := by rw [h]
-- 2'. simp は束縛の中も書き換える
example (f : Nat → Nat) (h : ∀ x, f x = x) : ∀ y, f y = y := by simp only [h, implies_true]
-- 3. 束縛の中でも、束縛の変数を含まなければ書き換わる
example (a b : Nat) (h : a = b) : ∀ x : Nat, a + x = b + x := by rw [h]; intro x; rfl
-- 4. ∀ の引数は最初の所で決まる（1 回では a = f b が残る）
example (f : Nat → Nat) (a b : Nat) (h : ∀ x, f x = x) (h2 : a = b) : f a = f b := by rw [h]; exact h2
example (f : Nat → Nat) (a b : Nat) (h : ∀ x, f x = x) (h2 : a = b) : f a = f b := by rw [h]; rw [h]; exact h2
-- 5. 抜き出した述語に型が付かない
example (T : Nat → Type) (F : (n : Nat) → T n → Prop) (a b : Nat) (v : T a) (h : a = b) : F a v → F a v := by
  rw [h]; intro p; exact p
-- 6. 引数が、定義を開けば同じ所
def two : Nat := 2
example (f : Nat → Nat) (c : Nat) (h : f 2 = c) : f two = c := by rw [h]
-- 6'. 数の足し算 1 + 1 と 2 は合う
example (f : Nat → Nat) (c : Nat) (h : f 2 = c) : f (1 + 1) = c := by rw [h]
-- 7. ゴールが命題でなくても書き換わる
example (T : Nat → Type) (a b : Nat) (h : a = b) (v : T b) : T a := by rw [h]; exact v
-- 8. iff（同値）でも書き換わる
example (p q : Prop) (h : p ↔ q) (hq : q) : p := by rw [h]; exact hq
-- 9. 条件付きの等式は、条件が新しいゴールになる
example (Q : Prop) (a b : Nat) (h : Q → a = b) (q : Q) : a = b := by rw [h]; exact q
-- 10. 左辺が ∀ の変数だけ
example (a b c : Nat) (h : ∀ x : Nat, x = c) : a = b := by rw [h]
