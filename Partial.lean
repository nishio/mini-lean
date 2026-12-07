/-
step2 の付録: 燃料を渡さず partial def にすると、decide がカーネルの中で計算できない（2026-12-07）。
実行: lean Partial.lean
結果: #eval は Term.var 5。decide の行は「failed to reduce」で止まり、native_decide の行は通る。
-/

inductive Term where
  | var (i : Nat) | lam (b : Term) | app (f x : Term)
  deriving DecidableEq, Repr
def shift (d : Int) (c : Nat) : Term → Term
  | .var i => if i < c then .var i else .var (Int.toNat (i + d))
  | .lam b => .lam (shift d (c + 1) b)
  | .app f x => .app (shift d c f) (shift d c x)
def subst (j : Nat) (s : Term) : Term → Term
  | .var i => if i = j then s else .var i
  | .lam b => .lam (subst (j + 1) (shift 1 0 s) b)
  | .app f x => .app (subst j s f) (subst j s x)
def inst (b x : Term) : Term := shift (-1) 0 (subst 0 (shift 1 0 x) b)
-- 燃料なし。止まるとは限らないので partial にする
partial def whnfP : Term → Term
  | .app f x =>
    match whnfP f with
    | .lam b => whnfP (inst b x)
    | f' => .app f' x
  | t => t
def idL : Term := .lam (.var 0)
#eval whnfP (.app idL (.var 5))
example : whnfP (.app idL (.var 5)) = .var 5 := by decide
example : whnfP (.app idL (.var 5)) = .var 5 := by native_decide
-- (λx. x x) (λx. x x) は止まらない
-- #eval whnfP (.app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0))))
