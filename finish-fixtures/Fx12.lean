/-
step12 のテストに使う、小さな書き出しの元（2026-12-09）。商型・opaque・相互の帰納型・入れ子の帰納型を集めた。
書き出しは make_fixtures.py が作る。
-/
prelude
import Init.Prelude
set_option linter.unusedVariables false

/-- 商型: 偶奇で割った自然数。Quot.lift で、割った後の値から Bool を取り出す -/
def parityRel (a b : Nat) : Prop := Eq (Nat.mod a 2) (Nat.mod b 2)
noncomputable def isOdd (q : Quot parityRel) : Bool :=
  Quot.lift (fun n => Nat.beq (Nat.mod n 2) 1) (fun a b h => congrArg (fun x => Nat.beq x 1) h) q
theorem isOdd_mk : Eq (isOdd (Quot.mk parityRel 7)) true := rfl
theorem quot_ind_ex (q : Quot parityRel) : Eq q q := @Quot.ind Nat parityRel (fun q => Eq q q) (fun _ => rfl) q

/-- opaque: 値の型は確かめるが、計算では展開しない -/
opaque secret : Nat := 0
theorem secret_refl : Eq secret secret := rfl

-- 相互の帰納型: 偶数と奇数
mutual
inductive IsEven : Nat → Prop
  | zero : IsEven 0
  | succ (n : Nat) : IsOdd n → IsEven (Nat.succ n)
inductive IsOdd : Nat → Prop
  | succ (n : Nat) : IsEven n → IsOdd (Nat.succ n)
end
theorem even_two : IsEven 2 := IsEven.succ 1 (IsOdd.succ 0 IsEven.zero)

-- 相互の帰納型（Type に入る）: 木と森
mutual
inductive Tree : Type
  | node : Forest → Tree
inductive Forest : Type
  | nil : Forest
  | cons : Tree → Forest → Forest
end
noncomputable def treeSize : Tree → Nat :=
  Tree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    (fun _ ih => Nat.succ ih) 0 (fun _ _ ih1 ih2 => Nat.add ih1 ih2)
theorem treeSize_ex : Eq (treeSize (Tree.node (Forest.cons (Tree.node Forest.nil) Forest.nil))) 2 := rfl

/-- 入れ子の帰納型: 子をリストで持つ木 -/
inductive Rose : Type
  | node : List Rose → Rose
noncomputable def roseSize : Rose → Nat :=
  Rose.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    (fun _ ih => Nat.succ ih) 0 (fun _ _ ih1 ih2 => Nat.add ih1 ih2)
theorem roseSize_ex : Eq (roseSize (Rose.node (List.cons (Rose.node List.nil) List.nil))) 2 := rfl
-- step13: 2 ^ 64 は、HPow.hPow からインスタンスを通って Nat.pow になる。引数がそろう前に Nat.pow を展開すると、1 ずつ数えることになる
theorem pow64 : Eq (HPow.hPow (2 : Nat) (64 : Nat)) 18446744073709551616 := rfl
theorem sub_add_pow32 : Eq (HAdd.hAdd (97 : Nat) (HSub.hSub (HPow.hPow (2 : Nat) (32 : Nat)) 97)) (HPow.hPow (2 : Nat) (32 : Nat)) := rfl
