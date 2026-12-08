/-
step10 のテストに使う、小さな書き出しの元（2026-12-09）。添字のある帰納型を集めた。
数の書き方 `0`・`1` は使わない（step7 と同じ）。書き出しは make_fixtures.py が作る。
-/
prelude
import Init.Prelude
set_option linter.unusedVariables false

def LEqN (a b : Nat) : Prop := (P : Nat → Prop) → P a → P b

/-- 等しさ。型の引数 α・a、添字 1 つ。構成子 refl はフィールドを持たない -/
inductive MyEq.{u} {α : Sort u} (a : α) : α → Prop
  | refl : MyEq a a

/-- 動機が添字を受け取る（x が添字の所） -/
theorem myEq_symm.{u} {α : Sort u} {a b : α} (h : MyEq a b) : MyEq b a :=
  MyEq.rec (motive := fun x _ => MyEq x a) MyEq.refl h
theorem myEq_subst.{u} {α : Sort u} {a b : α} (P : α → Prop) (h : MyEq a b) (pa : P a) : P b :=
  MyEq.rec (motive := fun x _ => P x) pa h

/-- Prop の MyEq から Type へ除去する（型を取り替える） -/
noncomputable def myCast {α β : Type} (h : MyEq α β) (a : α) : β := MyEq.rec (motive := fun x _ => x) a h

/-- K のような簡約: h が変数でも、MyEq.rec は場合の値に計算される -/
noncomputable def kNat (h : @MyEq Nat Nat.zero Nat.zero) : Nat :=
  MyEq.rec (motive := fun _ _ => Nat) (Nat.succ Nat.zero) h
theorem k_red (h : @MyEq Nat Nat.zero Nat.zero) : LEqN (kNat h) (Nat.succ Nat.zero) := fun _ p => p

/-- ≤。型の引数 n、添字 1 つ。step のフィールドは再帰する -/
inductive MyLe (n : Nat) : Nat → Prop
  | refl : MyLe n n
  | step {m : Nat} : MyLe n m → MyLe n (Nat.succ m)
theorem myLe_trans {a b c : Nat} (h1 : MyLe a b) (h2 : MyLe b c) : MyLe a c :=
  MyLe.rec (motive := fun x _ => MyLe a x) h1 (fun _ ih => MyLe.step ih) h2

/-- 長さを添字に持つリスト（Type に入る） -/
inductive Vec (α : Type) : Nat → Type
  | nil : Vec α Nat.zero
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (Nat.succ n)
noncomputable def vlen {α : Type} {n : Nat} (v : Vec α n) : Nat :=
  Vec.rec (motive := fun _ _ => Nat) Nat.zero (fun _ _ ih => Nat.succ ih) v
theorem vlen_one : LEqN (vlen (Vec.cons Nat.zero Vec.nil)) (Nat.succ Nat.zero) := fun _ p => p
/-- 本物の Eq で書いた定理（rfl は Eq.refl） -/
theorem vlen_eq : Eq (vlen (Vec.cons Nat.zero Vec.nil)) (Nat.succ Nat.zero) := rfl

/-- 構成子 1 つの命題で、フィールドがそのまま添字に出る。Prop でも Type へ除去できる -/
inductive W5 : Nat → Nat → Prop
  | mk (n m : Nat) : W5 m n
noncomputable def w5snd {a b : Nat} (w : W5 a b) : Nat := W5.rec (motive := fun _ _ _ => Nat) (fun n _ => n) w
theorem w5_eq : LEqN (w5snd (W5.mk Nat.zero (Nat.succ Nat.zero))) Nat.zero := fun _ p => p
