-- 本物の omega が作る項の大きさを数える（2026-12-24）
-- 実行: lean OmegaSize.lean → results-omega-size.txt
-- 木 = 共有をほどいて数えた部品の数。部品 = 同じものを 1 回だけ数えた数
import Lean
open Lean Meta Elab Command Term
/-- 部品ごとに 1 回だけ計算して、木としての和を出す。cut が some n を返した部品は、中に入らず n とする -/
partial def sumTree (leaf : Nat) (cut : Expr → Option Nat) (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let go := sumTree leaf cut
  let n ← match cut e with
    | some n => pure n
    | none => match e with
      | .app f a => do pure (leaf + (← go f) + (← go a))
      | .lam _ t b _ | .forallE _ t b _ => do pure (leaf + (← go t) + (← go b))
      | .letE _ t v b _ => do pure (leaf + (← go t) + (← go v) + (← go b))
      | .mdata _ e | .proj _ _ e => do pure (leaf + (← go e))
      | _ => pure leaf
  modify (·.insert e n)
  return n
def tree (e : Expr) : Nat := (sumTree 1 (fun _ => none) e).run' {}
def parts (e : Expr) : Nat := ((sumTree 1 (fun _ => none) e).run {}).2.size
def count (n : Name) (e : Expr) : Nat := (sumTree 0 (fun e => if e.isConstOf n then some 1 else none) e).run' {}
/-- 整数の並び（List Int）か、数だけでできた LinearCombo・Constraint か -/
def isData (e : Expr) : Bool := e.getAppNumArgs ≥ 1 && match e.getAppFn with
  | .const n _ => n ∈ [``List.cons, ``Lean.Omega.LinearCombo.mk, ``Lean.Omega.Constraint.mk, ``Lean.Omega.Coeffs.ofList]
  | _ => false
/-- データの部分だけの大きさ。atoms なら変数を含むもの（変数の並び）、そうでなければ数だけのもの（係数と範囲） -/
def dataSize (atoms : Bool) (e : Expr) : Nat :=
  (sumTree 0 (fun e => if isData e then some (if e.hasLooseBVars == atoms then tree e else 0) else none) e).run' {}
def report (v : Expr) : String :=
  s!"木 {tree v}、部品 {parts v}、場合分け {count ``Or.elim v}、足し合わせ {count ``Lean.Omega.combo_sat' v}、締め付け {count ``Lean.Omega.tidy_sat v}、矛盾 {count ``Lean.Omega.Constraint.not_sat'_of_isImpossible v}、変数の並び {dataSize true v}、係数の並び {dataSize false v}"
/-- 主張を omega で示して、切り出された証明 …._proof_1_N の大きさを出す -/
def size (title : String) (n : Name) (stmt : String) : CommandElabM Unit := do
  let src := s!"theorem {n} {stmt} := by omega"
  match Parser.runParserCategory (← getEnv) `command src with
  | .error e => throwError e
  | .ok stx => elabCommand stx
  let mut best : Expr := .bvar 0
  for (m, ci) in (← getEnv).constants.map₂.toList do
    if n.isPrefixOf m && m != n then
      if let some v := ci.value? (allowOpaque := true) then if tree v > tree best then best := v
  IO.println s!"{title}: {report best}"
def join (sep : String) (xs : List String) := sep.intercalate xs
def vars (x : String) (n : Nat) := (List.range n).map (s!"{x}{·}")

#eval size "通し例" `boxes "(k n m : Int) (h1 : 4*k < n) (h2 : n ≤ 4*m) : 4*k + 4 ≤ 4*m"
#eval size "通し例（自然数）" `boxesNat "(k n m : Nat) (h1 : 4*k < n) (h2 : n ≤ 4*m) : 4*k + 4 ≤ 4*m"
-- 1. 鎖 x0 ≤ x1, …, → x0 ≤ xn。変数も事実も増える
#eval do for n in [1, 2, 4, 8, 16] do
  size s!"鎖 {n} 本（整数）" (.mkSimple s!"chain{n}") s!"({join " " (vars "x" (n+1))} : Int) {join " " ((List.range n).map fun i => s!"(h{i} : x{i} ≤ x{i+1})")} : x0 ≤ x{n}"
-- 2. 証明に要らない変数と仮定を足す
#eval do for n in [0, 4, 8, 16] do
  size s!"鎖 2 本 + 要らない変数 {n} 個" (.mkSimple s!"extra{n}") s!"(x0 x1 x2 {join " " (vars "y" n)} : Int) {join " " ((List.range n).map fun i => s!"(g{i} : y{i} ≥ 1)")} (h0 : x0 ≤ x1) (h1 : x1 ≤ x2) : x0 ≤ x2"
-- 3. 「または」を増やす。どれも場合分けしないと示せない
#eval do for n in [1, 2, 3, 4, 5, 6] do
  size s!"「xi = 0 か xi = 2」 {n} 個" (.mkSimple s!"or{n}") s!"({join " " (vars "x" n)} : Int) {join " " ((List.range n).map fun i => s!"(h{i} : x{i} = 0 ∨ x{i} = 2)")} : {join " + " (vars "x" n)} ≤ {2*n}"
-- 4. 自然数の引き算を増やす
#eval do for n in [1, 2, 3, 4, 5] do
  size s!"自然数の引き算 {n} 個" (.mkSimple s!"sub{n}") s!"({join " " (vars "x" n)} c : Nat) : {join " + " ((vars "x" n).map (s!"({·} - c)"))} ≤ {join " + " (vars "x" n)}"
-- 5. 通し例の内訳: 変数の並び [n, k, m] が、木の中に何回出て、1 回が何個か（2026-12-24 に足した）
#eval show CommandElabM Unit from do
  for (m, ci) in (← getEnv).constants.map₂.toList do
    if (`boxes).isPrefixOf m && m != `boxes then
      let v := (ci.value? (allowOpaque := true)).get!
      let isAtoms (e : Expr) : Bool := e.hasLooseBVars && (e.listLit?.map (·.2.length)) == some 3
      let some a := v.find? isAtoms | throwError "無い"
      let n := (sumTree 0 (fun e => if isAtoms e then some 1 else none) v).run' {}
      IO.println s!"通し例の内訳: 変数の並び（長さ 3）が {n} 回、1 回が {tree a} 個"
