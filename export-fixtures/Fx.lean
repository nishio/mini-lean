/-
step7 のテストに使う、小さな書き出しの元（2026-12-09）。
数の書き方 `0`・`1` は使わない（`OfNat` と宇宙変数を連れてくるため）。Nat.zero と Nat.succ で書く。
書き出しは make_fixtures.py が作る。
-/
prelude
import Init.Prelude
set_option linter.unusedVariables false

def fst (x y : Nat) : Nat := x
def snd (x y : Nat) : Nat := y
/-- ライプニッツの等しさ。Eq は型の引数・添字・宇宙変数を使うので、ここではこれで代える -/
def LEqN (a b : Nat) : Prop := (P : Nat → Prop) → P a → P b
/-- 計算すると snd 0 1 が 1 になることを使う定理 -/
theorem snd_eq : LEqN (snd Nat.zero (Nat.succ Nat.zero)) (Nat.succ Nat.zero) := fun _ h => h

/-- 宇宙変数を使う定義と、それを使う定義 -/
def myid.{u} {α : Sort u} (a : α) : α := a
def useId : Nat := myid Nat.zero
