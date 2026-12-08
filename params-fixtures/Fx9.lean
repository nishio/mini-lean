/-
step9 のテストに使う、小さな書き出しの元（2026-12-09）。型の引数のある帰納型を集めた。
数の書き方 `0`・`1` は使わない（step7 と同じ）。書き出しは make_fixtures.py が作る。
-/
prelude
import Init.Prelude
set_option linter.unusedVariables false

def LEqN (a b : Nat) : Prop := (P : Nat → Prop) → P a → P b

/-- 型の引数 1 つと宇宙変数。List と同じ形 -/
inductive MyList.{u} (α : Type u) : Type u
  | nil : MyList α
  | cons (head : α) (tail : MyList α) : MyList α

noncomputable def len.{u} {α : Type u} (l : MyList α) : Nat :=
  MyList.rec (motive := fun _ => Nat) Nat.zero (fun _ _ ih => Nat.succ ih) l
theorem len_two : LEqN (len (MyList.cons Nat.zero (MyList.cons Nat.zero MyList.nil)))
    (Nat.succ (Nat.succ Nat.zero)) := fun _ h => h

/-- 型の引数 2 つ -/
inductive MyProd.{u, v} (α : Type u) (β : Type v) : Type (max u v)
  | mk (a : α) (b : β) : MyProd α β

noncomputable def myFst.{u, v} {α : Type u} {β : Type v} (p : MyProd α β) : α :=
  MyProd.rec (motive := fun _ => α) (fun a _ => a) p
theorem fst_eq : LEqN (myFst (MyProd.mk Nat.zero (Nat.succ Nat.zero))) Nat.zero := fun _ h => h

/-- 型の引数と、関数の形の再帰（無限に枝分かれする木） -/
inductive MyTree (α : Type) : Type
  | leaf (a : α) : MyTree α
  | node (f : Nat → MyTree α) : MyTree α

noncomputable def leftmost (t : MyTree Nat) : Nat :=
  MyTree.rec (motive := fun _ => Nat) (fun a => a) (fun _ ih => ih Nat.zero) t
theorem leftmost_eq : LEqN (leftmost (MyTree.node (fun _ => MyTree.leaf (Nat.succ Nat.zero))))
    (Nat.succ Nat.zero) := fun _ h => h

/-- 命題を引数に取る命題。構成子 1 つで引数が証明だけなので、どこへでも除去できる -/
inductive MyAnd (a b : Prop) : Prop | intro (ha : a) (hb : b) : MyAnd a b
theorem and_left (a b : Prop) (h : MyAnd a b) : a := MyAnd.rec (fun ha _ => ha) h

/-- 構成子 2 つの命題。Prop にしか除去できない -/
inductive MyOr (a b : Prop) : Prop
  | inl (h : a) : MyOr a b
  | inr (h : b) : MyOr a b
theorem or_comm' (a b : Prop) (h : MyOr a b) : MyOr b a :=
  MyOr.rec (motive := fun _ => MyOr b a) (fun ha => MyOr.inr ha) (fun hb => MyOr.inl hb) h

/-- 宇宙変数を持たない、型の引数 1 つのリスト（書き換えの元にする） -/
inductive MyList0 (α : Type) : Type
  | nil : MyList0 α
  | cons (a : α) (t : MyList0 α) : MyList0 α

/-- フィールドの宇宙が、入る宇宙と同じ（書き換えの元にする） -/
inductive Box1 (α : Type 1) : Type 1 | mk (a : α) : Box1 α
