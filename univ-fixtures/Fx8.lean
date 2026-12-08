/-
step8 のテストに使う、小さな書き出しの元（2026-12-09）。宇宙変数を使う宣言を集めた。
数の書き方 `0`・`1` は使わない（step7 と同じ）。書き出しは make_fixtures.py が作る。
-/
prelude
import Init.Prelude
set_option linter.unusedVariables false

def LEqN (a b : Nat) : Prop := (P : Nat → Prop) → P a → P b

/-- 宇宙変数 1 つ。Nat（Type）にも True（Prop）にも使う -/
def myid.{u} {α : Sort u} (a : α) : α := a
def useId : Nat := myid Nat.zero
def useIdProp : True := myid True.intro

/-- 宇宙変数 2 つ -/
def constFn.{u, v} {α : Sort u} {β : Sort v} (a : α) (b : β) : α := a
def useConst : Nat := constFn Nat.zero True.intro

/-- Π の宇宙が imax になる例。u が 0 なら Prop、そうでなければ Sort (u+1) -/
def allA.{u} : Sort (imax (u+1) u) := (α : Sort u) → α

/-- 定義を展開するとき、宇宙も当てはめないと合わない例 -/
def MyType.{u} : Sort (u+2) := Sort (u+1)
def natIn : MyType.{0} := Nat

/-- 宇宙変数を持つ帰納型と、その再帰子（動機の宇宙が先、帰納型の宇宙が後） -/
inductive MyPUnit.{u} : Sort (max 1 u) | unit
noncomputable def fromUnit : MyPUnit.{0} → Nat :=
  fun x => MyPUnit.rec.{1, 0} (motive := fun _ => Nat) (Nat.succ Nat.zero) x
theorem fromUnit_eq : LEqN (fromUnit MyPUnit.unit) (Nat.succ Nat.zero) := fun _ h => h

/-- Type : Type 1。累積しないので Type 2 とは書けない -/
def tt : Sort 2 := Sort 1
