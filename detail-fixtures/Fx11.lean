/-
step11 のテストに使う、小さな書き出しの元（2026-12-09）。let・射影・数の値・文字列の値・η を使う宣言を集めた。
step10 までと違い、数の書き方 `0`・`1`・`2` をそのまま使う（数の値を読むため）。書き出しは make_fixtures.py が作る。
-/
prelude
import Init.Prelude
set_option linter.unusedVariables false

/-- let。値の型を確かめ、中身では x を 2 として計算する -/
def letTwice : Nat := let x : Nat := 2; Nat.add x x
theorem letTwice_eq : Eq letTwice 4 := rfl
/-- 使わない let（書き換えの元にする） -/
def letUnused : Nat := let x : Nat := 2; 5

/-- 数の値と、カーネルが多倍長整数で計算する足し算・掛け算 -/
theorem add_lit : Eq (Nat.add 2 2) 4 := rfl
theorem mul_big : Eq (Nat.mul 123456789 987654321) 121932631112635269 := rfl
/-- 数の値と Nat.succ の行き来 -/
theorem succ_lit : Eq (Nat.succ 4) 5 := rfl
noncomputable def pred (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k _ => k) n
theorem pred_lit : Eq (pred 10) 9 := rfl

/-- 構造体と射影 -/
structure MyPair where
  fst : Nat
  snd : Nat
theorem proj_snd : Eq (MyPair.snd (MyPair.mk 1 2)) 2 := rfl
/-- 構造体の η: p と ⟨p.fst, p.snd⟩ は等しい -/
theorem pair_eta (p : MyPair) : Eq p (MyPair.mk p.fst p.snd) := rfl

/-- 関数の η: fun x => f x と f は等しい -/
theorem fun_eta (f : Nat → Nat) : Eq (fun x => f x) f := rfl

/-- 文字列の値 -/
def hello : String := "hello"

/-- 中身を 1 つ持つ構造体（書き換えの元にする。Prop に下げる） -/
structure MyBox where
  n : Nat
def unbox (b : MyBox) : Nat := b.n
