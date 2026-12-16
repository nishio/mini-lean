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

-- 2026-12-16: Lean Kernel Arena（https://arena.lean-lang.org/ ）のテストが見つけた抜けを確かめる書き出しの元。
-- Arena のファイルは使わず、同じ形を小さく作り直した。落とさせる書き出しは、make_fixtures.py がここの宣言の書き出しを書き換えて作る
/-- 構成子の引数の型は、計算してから見る: constType RedCtor RedCtor は RedCtor に、Nat → constType RedCtor Nat は Nat → RedCtor になる -/
def constType (x y : Type) : Type := x
inductive RedCtor : Type
  | leaf : RedCtor
  | node : constType RedCtor RedCtor → RedCtor
  | fn : (Nat → constType RedCtor Nat) → RedCtor
noncomputable def redDepth : RedCtor → Nat :=
  RedCtor.rec (motive := fun _ => Nat) 0 (fun _ ih => Nat.succ ih) (fun _ ih => Nat.succ (ih 0))
theorem redDepth_node : Eq (redDepth (RedCtor.node (RedCtor.node RedCtor.leaf))) 2 := rfl
theorem redDepth_fn : Eq (redDepth (RedCtor.fn (fun _ => RedCtor.leaf))) 1 := rfl
/-- 計算すると消える所に自分が出てくる帰納型（このままなら通る。ErasedOcc α を ErasedOcc Nat に書き換えて使う） -/
inductive ErasedOcc (α : Type) : Type
  | mk : constType Nat (ErasedOcc α) → ErasedOcc α
-- ここから下は、書き換えの元（このままなら通る）
def notProp : Nat := 0                         -- 定理（thm）として書き出した形に書き換える
def dupLevel.{u} (α : Sort u) : Sort u := α    -- 宇宙変数を u, u と 2 度宣言した形に書き換える
inductive DupLevelInd.{u} : Sort (u+1)         -- 同じ（構成子は無い）
def dupRecDef : Nat := 0                       -- 名前を DupRec.rec に書き換えて、DupRec の前に置く
inductive DupRec : Type
  | mk : DupRec
inductive CtorRec : Type                       -- 構成子 mk の名前を CtorRec.rec に書き換える
  | mk : CtorRec
inductive DupCtor : Type                       -- 構成子 b の名前を DupCtor.a に書き換える
  | a : DupCtor
  | b : DupCtor
/-- 命題の構造体: aboutData の型が data（数）に依存し、その後ろに証明 last がある -/
inductive PropAfter : Prop
  | mk (first : True) (data : Nat) (aboutData : Eq data data) (last : True) : PropAfter
theorem projAfter (x : PropAfter) : True := True.intro   -- 値を、x から last（3 番目）を取り出す射影に書き換える
