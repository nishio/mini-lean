-- 本物の Lean の induction で、Induction.lean のテストと同じ形を動かす（2026-12-24）。エラーが出る所は、出るのが確かめたいこと
-- 実行: lean InductionReal.lean
set_option pp.proofs true
set_option linter.all false

inductive Tree where
  | leaf : Tree
  | node (l : Tree) (v : Nat) (r : Tree) : Tree
open Tree

-- 1. データを induction で作る
def mirror (t : Tree) : Tree := by
  induction t with
  | leaf => exact leaf
  | node l v r a b => exact node b v a
#print mirror
noncomputable def mirrorN (t : Tree) : Tree := by
  induction t with
  | leaf => exact leaf
  | node l v r a b => exact node b v a
example (l r : Tree) (v : Nat) : mirrorN (node l v r) = node (mirrorN r) v (mirrorN l) := rfl
def mirror' : Tree → Tree
  | leaf => leaf
  | node l v r => node (mirror' r) v (mirror' l)

-- 2. 通し例。できる項は Tree.rec
theorem mirror_mirror (t : Tree) : mirror' (mirror' t) = t := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr => rw [mirror', mirror', ihl, ihr]
#print mirror_mirror
-- 2'. ゴールだけを見る
example (t : Tree) : mirror' (mirror' t) = t := by
  induction t with
  | leaf => trace_state; rfl
  | node l v r ihl ihr => trace_state; rw [mirror', mirror', ihl, ihr]

-- 2''. Nat では、zero・succ でなく 0・k + 1 の形で出す Nat.recAux を使う
theorem zero_add' (n : Nat) : 0 + n = n := by
  induction n with
  | zero => trace_state; rfl
  | succ k ih => trace_state; rw [← Nat.add_assoc, ih]
#print zero_add'
#check @Nat.recAux

-- 3. 変数に関係する仮定は、自動で戻される
def AllZ : Tree → Prop
  | leaf => True
  | node l v r => AllZ l ∧ v = 0 ∧ AllZ r
theorem allZ_mirror (t : Tree) (h : AllZ t) : AllZ (mirror' t) := by
  induction t with
  | leaf => trace_state; exact h
  | node l v r ihl ihr => trace_state; exact ⟨ihr h.2.2, h.2.1, ihl h.1⟩
#print allZ_mirror
-- 3'. 仮定が芋づるで関係する
example (T : Nat → Type) (F H : (n : Nat) → T n → Prop) (n : Nat) (v : T n) (h : F n v) : H n v := by
  induction n with
  | zero => trace_state; sorry
  | succ k ih => trace_state; sorry
-- 3''. 要らない仮定も戻されて、帰納法の仮定に条件が付く。clear で消すと付かない
example (P Q : Nat → Prop) (h0 : Q 0) (hs : ∀ k, Q k → Q (k + 1)) (n : Nat) (h : P n) : Q n := by
  induction n with
  | zero => exact h0
  | succ k ih => trace_state; exact hs k ih
example (P Q : Nat → Prop) (h0 : Q 0) (hs : ∀ k, Q k → Q (k + 1)) (n : Nat) (h : P n) : Q n := by
  clear h
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih

-- 4. generalizing
def size : Tree → Nat
  | leaf => 0
  | node l _ r => size l + size r + 1
def sizeAcc : Tree → Nat → Nat
  | leaf, x => x
  | node l _ r, x => sizeAcc l (sizeAcc r x + 1)
example (t : Tree) (x : Nat) : sizeAcc t x = size t + x := by
  induction t with
  | leaf => simp [sizeAcc, size]
  | node l v r ihl ihr => simp only [sizeAcc, size, ihl, ihr]
theorem acc_size (t : Tree) (x : Nat) : sizeAcc t x = size t + x := by
  induction t generalizing x with
  | leaf => simp [sizeAcc, size]
  | node l v r ihl ihr => trace_state; simp only [sizeAcc, size, ihl, ihr]; omega
-- 4'. 自動で戻される仮定を generalizing に書くと
example (P Q : Nat → Prop) (n : Nat) (h : P n) : Q n := by
  induction n generalizing h with
  | zero => sorry
  | succ k ih => sorry

-- 5. 変数でないもの: 新しい変数に置き換えてから始める
example (a b : Nat) : 0 + (a + b) = a + b := by
  induction a + b with
  | zero => rfl
  | succ k ih => trace_state; rw [← Nat.add_assoc, ih]
-- 5'. 仮定の中の a + b は置き換わらない
example (P Q : Nat → Prop) (a b : Nat) (h : P (a + b)) : Q (a + b) := by
  induction a + b with
  | zero => trace_state; sorry
  | succ k ih => sorry
-- 6. 帰納型でない変数
example (f : Nat → Nat) : f = f := by induction f
-- 7. Prop の 2 択からデータは作れない
inductive TwoP : Prop | lft | rgt
def pick (h : TwoP) : Nat := by
  induction h with
  | lft => exact 0
  | rgt => exact 1
-- 7'. 命題なら作れる
example (h : TwoP) : True := by induction h <;> trivial
-- 8. 場合を書き忘れる・名前が多すぎる
example (t : Tree) : t = t := by
  induction t with
  | leaf => rfl
example (t : Tree) : t = t := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr x => rfl
-- 8'. 名前を書かないと、使えない名前になる。場合の順は自由
example (t : Tree) : t = t := by
  induction t with
  | node => trace_state; rfl
  | leaf => rfl
-- 9. ゴールに決まっていない穴がある
example (n : Nat) (h : ∀ a b c : Nat, a = b → b = c → a = c) : n = n := by
  apply h n _ n
  · induction n with
    | zero => rfl
    | succ k ih => rfl
  · rfl
-- 10. 添字のある帰納型。添字が変数なら動き、変数でなければ拒む
inductive Even : Nat → Prop
  | zero : Even 0
  | step (n : Nat) (h : Even n) : Even (n + 2)
example (n : Nat) (h : Even n) : ∃ k, n = 2 * k := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | step m h ih => trace_state; obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, by omega⟩
example (h : Even 1) : False := by induction h
-- 11. 偽の主張
example (P Q : Nat → Prop) (h0 : P 0 → Q 0) (hs : ∀ k, Q k → P (k + 1) → Q (k + 1)) (n : Nat) (h : P n) : Q n := by
  induction n with
  | zero => exact h0 h
  | succ k ih => exact hs k ih h
-- 12. 枝が無限にある木・場合が 0 個の型
inductive Inf | stop | sup (f : Nat → Inf)
example (P : Inf → Prop) (h0 : P .stop) (hs : ∀ f, (∀ n, P (f n)) → P (.sup f)) (t : Inf) : P t := by
  induction t with
  | stop => exact h0
  | sup f ih => exact hs f ih
example (a : Nat) (e : Empty) : a = 0 := by induction e
-- 13. 置き換えたときの等しさを残す（h : a + b = 0 と h : a + b = k + 1）
example (P Q : Nat → Prop) (a b : Nat) (hP : P (a + b)) : Q (a + b) := by
  induction h : a + b with
  | zero => trace_state; sorry
  | succ k ih => trace_state; sorry
-- 14. using で、別の帰納法の原理を使う
example (P : Nat → Prop) (hs : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  induction n using Nat.strongRecOn with
  | ind n ih => trace_state; exact hs n ih
-- 15. 入れ子・相互の帰納型
inductive Rose | mk (cs : List Rose)
example (t : Rose) : t = t := by induction t with | mk cs ih => rfl
mutual
inductive EvenT | z | s (o : OddT)
inductive OddT | s (e : EvenT)
end
example (t : EvenT) : t = t := by induction t with | z => rfl | s o ih => rfl
-- 16. 芋づる: h の型 R v に n は出ないが、R と v が戻るので h も戻る
example (T : Nat → Type) (n : Nat) (R : T n → Prop) (v : T n) (h : R v) (G : Nat → Prop) : G n := by
  induction n with
  | zero => trace_state; sorry
  | succ k ih => trace_state; sorry
-- 17. 等しさを残す書き方に generalizing を足すと、帰納法の仮定の a を選び直せる
example (a b : Nat) (Q : Nat → Prop) : Q (a + b) := by
  induction e : a + b generalizing a with
  | zero => sorry
  | succ k ih => trace_state; sorry
-- 18. 17 に仮定 hP : P (a + b) があると、a と一緒に hP も戻り、帰納法の仮定の条件になる
example (P Q : Nat → Prop) (a b : Nat) (hP : P (a + b)) : Q (a + b) := by
  induction e : a + b generalizing a with
  | zero => sorry
  | succ k ih => trace_state; sorry
-- 19. n を置く前に induction を始めれば、generalizing は要らない
example (t : Tree) : ∀ n, sizeAcc t n = size t + n := by
  induction t with
  | leaf => simp [sizeAcc, size]
  | node l v r ihl ihr => trace_state; intro n; simp only [sizeAcc, size, ihl, ihr]; omega
