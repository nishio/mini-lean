/-
Lean のサブセットを自作する、の 1 段目: 単純型付きラムダ計算の型検査（2026-12-07）。
実行: lean Stlc.lean
解説: https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88%E3%82%92%E8%87%AA%E4%BD%9C%E3%81%97%E3%81%A6%E5%AD%A6%E3%81%B6%E8%A8%88%E7%94%BB

この段はまだ依存型ではない（型は項に依らない）。Lean のカーネルの練習台として、
  - 変数を de Bruijn 添字で表す
  - 型検査（infer）と、計算（β 簡約、shift と subst）を書く
  - 合格させるテスト・落とさせるテスト・計算の前後で型が変わらないかのテストを並べ、
    カーネルをわざと壊した版（変異）をどのテストが捕まえるかを見る
-/

namespace MiniLean.Stlc

/-! ## 1. 型と項 -/

inductive Ty where
  | nat
  | arr (a b : Ty)
  deriving DecidableEq, Repr

/-- 変数は de Bruijn 添字: `var 0` はいちばん内側の λ が束縛したもの -/
inductive Term where
  | var (i : Nat)
  | lam (a : Ty) (body : Term)
  | app (f x : Term)
  | zero
  | succ (n : Term)
  deriving DecidableEq, Repr

/-! ## 2. わざと壊す場所（変異）

`correct` 以外は、カーネルを 1 か所だけ壊した版。 -/

inductive Mutant where
  | correct
  | noArgCheck    -- 適用で引数の型を確かめない
  | appAnyFun     -- 関数でないものへの適用を nat として通す
  | succNoCheck   -- succ の中身が nat かを確かめない
  | lamNoExtend   -- λ の中で文脈を伸ばさない
  | varOffByOne   -- 変数を 1 つずれて引く
  | substNoShift  -- 代入で λ の下に入るとき、入れる項の番号をずらさない
  deriving DecidableEq, Repr

open Mutant

/-! ## 3. 型検査

文脈 `ctx` は、内側の束縛から順に並べた型のリスト。`ctx[i]` が `var i` の型。
構造的な再帰なので、止まることは Lean が確かめる（partial にしていない）。 -/

def infer (m : Mutant) : List Ty → Term → Except String Ty
  | ctx, .var i =>
    let j := if m = varOffByOne then i + 1 else i
    match ctx[j]? with
    | some t => .ok t
    | none => .error "束縛されていない変数"
  | ctx, .lam a b => do
    let ctx' := if m = lamNoExtend then ctx else a :: ctx
    let tb ← infer m ctx' b
    pure (.arr a tb)
  | ctx, .app f x => do
    let tf ← infer m ctx f
    let tx ← infer m ctx x
    match tf with
    | .arr a b =>
      if m = noArgCheck ∨ a = tx then pure b
      else throw "引数の型が合わない"
    | .nat =>
      if m = appAnyFun then pure .nat
      else throw "関数でないものに適用した"
  | _, .zero => pure .nat
  | ctx, .succ n => do
    let tn ← infer m ctx n
    if m = succNoCheck ∨ tn = .nat then pure .nat
    else throw "succ の中身が nat でない"

/-! ## 4. 計算: shift と subst（TAPL 6.2 の形） -/

/-- 番号が `c` 以上の自由変数を `d` ずらす -/
def shift (d : Int) (c : Nat) : Term → Term
  | .var i => if i < c then .var i else .var (Int.toNat (i + d))
  | .lam a b => .lam a (shift d (c + 1) b)
  | .app f x => .app (shift d c f) (shift d c x)
  | .zero => .zero
  | .succ n => .succ (shift d c n)

/-- 番号 `j` の変数を `s` で置き換える。λ の下に入るたびに `j` と `s` の番号を 1 ずらす -/
def subst (m : Mutant) (j : Nat) (s : Term) : Term → Term
  | .var i => if i = j then s else .var i
  | .lam a b =>
    let s' := if m = substNoShift then s else shift 1 0 s
    .lam a (subst m (j + 1) s' b)
  | .app f x => .app (subst m j s f) (subst m j s x)
  | .zero => .zero
  | .succ n => .succ (subst m j s n)

/-- (λ. body) arg → body[0 := arg]。外した λ のぶん、残りの番号を 1 減らす -/
def beta (m : Mutant) (body arg : Term) : Term :=
  shift (-1) 0 (subst m 0 (shift 1 0 arg) body)

/-- 左端・外側から 1 歩。λ の下も簡約する（正規形まで行くため） -/
def step (m : Mutant) : Term → Option Term
  | .app (.lam _ b) x => some (beta m b x)
  | .app f x =>
    match step m f with
    | some f' => some (.app f' x)
    | none => (step m x).map (.app f)
  | .lam a b => (step m b).map (.lam a)
  | .succ n => (step m n).map .succ
  | _ => none

def normalize (m : Mutant) : Nat → Term → Term
  | 0, t => t
  | fuel + 1, t =>
    match step m t with
    | some t' => normalize m fuel t'
    | none => t

/-! ## 5. テスト -/

def natToNat : Ty := .arr .nat .nat

/-- 合格させるテスト: (名前, 項, 期待する型) -/
def positives : List (String × Term × Ty) :=
  [ ("恒等", .lam .nat (.var 0), natToNat)
  , ("定数", .lam .nat (.lam natToNat (.var 1)), .arr .nat (.arr natToNat .nat))
  , ("2 回適用", .lam natToNat (.lam .nat (.app (.var 1) (.app (.var 1) (.var 0)))),
      .arr natToNat natToNat)
  , ("2", .succ (.succ .zero), .nat)
  , ("succ を適用", .app (.lam .nat (.succ (.var 0))) .zero, .nat)
  , ("K を 2 回適用", .app (.app (.lam .nat (.lam .nat (.var 1))) (.succ .zero)) .zero, .nat)
  -- λz. (λx. λy. x) z  → λz. λy. z 。λ の下での代入で番号をずらすかが効く
  , ("λ の下の代入", .lam .nat (.app (.lam .nat (.lam natToNat (.var 1))) (.var 0)),
      .arr .nat (.arr natToNat .nat))
  ]

/-- 落とさせるテスト: (名前, 項)。どれも型が付いてはいけない -/
def negatives : List (String × Term) :=
  [ ("自由変数", .var 0)
  , ("λ の外を指す", .lam .nat (.var 1))
  , ("0 に適用", .app .zero .zero)
  , ("引数の型違い", .app (.lam .nat (.var 0)) (.lam .nat (.var 0)))
  , ("自己適用", .lam natToNat (.app (.var 0) (.var 0)))
  , ("関数の succ", .succ (.lam .nat (.var 0)))
  ]

/-- 正規形が分かっている例: (名前, 項, 正規形) -/
def normalForms : List (String × Term × Term) :=
  [ ("succ を適用", .app (.lam .nat (.succ (.var 0))) .zero, .succ .zero)
  , ("K を 2 回適用", .app (.app (.lam .nat (.lam .nat (.var 1))) (.succ .zero)) .zero, .succ .zero)
  , ("λ の下の代入", .lam .nat (.app (.lam .nat (.lam natToNat (.var 1))) (.var 0)),
      .lam .nat (.lam natToNat (.var 1)))
  ]

def fuel : Nat := 50

/-- 合格させるテストのうち、期待の型にならなかったもの -/
def posFailures (m : Mutant) : List String :=
  positives.filterMap fun (n, t, ty) =>
    match infer m [] t with
    | .ok ty' => if ty' = ty then none else some n
    | .error _ => some n

/-- 落とさせるテストのうち、型が付いてしまったもの -/
def negFailures (m : Mutant) : List String :=
  negatives.filterMap fun (n, t) =>
    match infer m [] t with
    | .ok _ => some n
    | .error _ => none

/-- 型検査の結果を比べる（`Except` に DecidableEq が無いので、型が付いたかとその型だけを見る） -/
def sameResult : Except String Ty → Except String Ty → Bool
  | .ok a, .ok b => a = b
  | .error _, .error _ => true
  | _, _ => false

/-- 計算の前後で型が変わったもの（型の保存。検査器は正しい版を使い、計算だけ変異させる） -/
def presFailures (m : Mutant) : List String :=
  positives.filterMap fun (n, t, _) =>
    if sameResult (infer correct [] (normalize m fuel t)) (infer correct [] t) then none else some n

/-- 正規形が期待と違ったもの -/
def nfFailures (m : Mutant) : List String :=
  normalForms.filterMap fun (n, t, nf) =>
    if normalize m fuel t = nf then none else some n

def allMutants : List Mutant :=
  [correct, noArgCheck, appAnyFun, succNoCheck, lamNoExtend, varOffByOne, substNoShift]

def showList (l : List String) : String :=
  if l.isEmpty then "-" else ", ".intercalate l

#eval do
  for m in allMutants do
    IO.println s!"{repr m}"
    IO.println s!"  合格させるテストで落ちた: {showList (posFailures m)}"
    IO.println s!"  落とさせるテストで通った: {showList (negFailures m)}"
    IO.println s!"  計算で型が変わった:       {showList (presFailures m)}"
    IO.println s!"  正規形が違った:           {showList (nfFailures m)}"

/-! ## 6. カーネルの decide で確かめる

上の表のうち、「正しい版は全部通る」と「各変異がどのテストで捕まるか」を定理にする。
`native_decide` ではなく `decide` なので、Lean のカーネルが計算して確かめる。 -/

theorem correct_passes :
    posFailures correct = [] ∧ negFailures correct = [] ∧
    presFailures correct = [] ∧ nfFailures correct = [] := by decide

-- 合格させるテストだけでは捕まらない変異（落とさせるテストが要る）
theorem noArgCheck_only_by_negatives :
    posFailures noArgCheck = [] ∧ negFailures noArgCheck ≠ [] := by decide
theorem appAnyFun_only_by_negatives :
    posFailures appAnyFun = [] ∧ negFailures appAnyFun ≠ [] := by decide
theorem succNoCheck_only_by_negatives :
    posFailures succNoCheck = [] ∧ negFailures succNoCheck ≠ [] := by decide

-- 型検査のテストでは捕まらず、計算のテストで捕まる変異
theorem substNoShift_only_by_computation :
    posFailures substNoShift = [] ∧ negFailures substNoShift = [] ∧
    presFailures substNoShift ≠ [] := by decide

#print axioms correct_passes
#print axioms substNoShift_only_by_computation

end MiniLean.Stlc
