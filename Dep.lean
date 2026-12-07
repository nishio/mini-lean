/-
Lean のサブセットを自作する、の step2: 依存型の型検査（2026-12-07）。
実行: lean Dep.lean
Python 版: dep.py（節・名前・テストの順をそろえた）
解説: https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step2_%E4%BE%9D%E5%AD%98%E5%9E%8B%E3%81%AE%E5%9E%8B%E6%A4%9C%E6%9F%BB

step1 からの違い
  - 型と項を分けない。型も Term で、`sort u`（Type u）や Π 型も項
  - 型の等しさは字面ではなく、計算してから比べる（whnf と isDefEq）
  - 文脈に置いた型は、前の変数を指しうる。引くときに番号をずらす
  - 計算が型検査の中に入るので、止まることを示すために燃料（最大の歩数）を渡す
まだ無いもの: Prop（宇宙は Type 0, Type 1, ... だけ）、定義、帰納型、η
-/

namespace MiniLean.Dep

/-! ## 1. 項（型も項） -/

/-- 変数は de Bruijn 添字。`pi a b` と `lam a b` の `b` の中では `var 0` が束縛された変数 -/
inductive Term where
  | var (i : Nat)
  | sort (u : Nat)     -- Type u
  | pi (a b : Term)    -- Π (x : a), b
  | lam (a b : Term)   -- λ (x : a), b
  | app (f x : Term)
  deriving DecidableEq, Repr

/-! ## 2. わざと壊す場所（変異） -/

inductive Mutant where
  | correct
  | typeInType      -- Type u : Type u にする
  | piNoMax         -- Π の宇宙を max u v にせず、中身の宇宙 v にする
  | noArgCheck      -- 適用で引数の型を確かめない
  | syntacticEq     -- 型の等しさを、計算せずに字面で比べる
  | varNoShift      -- 文脈から引いた型の番号をずらさない
  | domNoSortCheck  -- λ と Π の引数の型が「型」かを確かめない
  | substNoShift    -- 代入で束縛の下に入るとき、入れる項の番号をずらさない
  deriving DecidableEq, Repr

open Mutant

/-! ## 3. 番号のずらしと代入（step1 と同じ。sort と pi の場合が増えた） -/

/-- 番号が `c` 以上の自由変数を `d` ずらす -/
def shift (d : Int) (c : Nat) : Term → Term
  | .var i => if i < c then .var i else .var (Int.toNat (i + d))
  | .sort u => .sort u
  | .pi a b => .pi (shift d c a) (shift d (c + 1) b)
  | .lam a b => .lam (shift d c a) (shift d (c + 1) b)
  | .app f x => .app (shift d c f) (shift d c x)

/-- 番号 `j` の変数を `s` で置き換える -/
def subst (m : Mutant) (j : Nat) (s : Term) : Term → Term
  | .var i => if i = j then s else .var i
  | .sort u => .sort u
  | .pi a b =>
    let s' := if m = substNoShift then s else shift 1 0 s
    .pi (subst m j s a) (subst m (j + 1) s' b)
  | .lam a b =>
    let s' := if m = substNoShift then s else shift 1 0 s
    .lam (subst m j s a) (subst m (j + 1) s' b)
  | .app f x => .app (subst m j s f) (subst m j s x)

/-- 束縛を 1 つ外す: body[0 := arg] -/
def inst (m : Mutant) (body arg : Term) : Term :=
  shift (-1) 0 (subst m 0 (shift 1 0 arg) body)

/-! ## 4. 計算と等しさ

燃料 `fuel` は最大の歩数。燃料で構造的な再帰にしたので、Lean は止まることを確かめられ、
下の `decide` もカーネルの中で計算できる。燃料が尽きたら「等しくない」「失敗」の側に倒す。 -/

/-- 先頭だけ計算する（弱頭部正規形）: 先頭が (λ. b) x の間だけ β 簡約する -/
def whnf (m : Mutant) : Nat → Term → Term
  | 0, t => t
  | fuel + 1, .app f x =>
    match whnf m fuel f with
    | .lam _ b => whnf m fuel (inst m b x)
    | f' => .app f' x
  | _ + 1, t => t

/-- 2 つの項が、計算すると同じになるか。先頭を計算してから、形ごとに比べる -/
def isDefEq (m : Mutant) : Nat → Term → Term → Bool
  | 0, _, _ => false
  | fuel + 1, s, t =>
    if s = t then true
    else if m = syntacticEq then false
    else
      match whnf m fuel s, whnf m fuel t with
      | .var i, .var j => i = j
      | .sort u, .sort v => u = v
      | .pi a b, .pi a' b' => isDefEq m fuel a a' && isDefEq m fuel b b'
      | .lam a b, .lam a' b' => isDefEq m fuel a a' && isDefEq m fuel b b'
      | .app f x, .app f' x' => isDefEq m fuel f f' && isDefEq m fuel x x'
      | _, _ => false

/-- 型を計算して、Type u の形なら u を返す -/
def asSort (m : Mutant) (fuel : Nat) (t : Term) : Except String Nat :=
  match whnf m fuel t with
  | .sort u => .ok u
  | _ => .error "型でないもの"

/-! ## 5. 型検査

文脈 `ctx[i]` は `var i` の型。ただしその型は、置いた時点の文脈で書かれているので、
引くときに `i + 1` だけ番号をずらす（step1 では型が変数を含まないので要らなかった）。 -/

def infer (m : Mutant) (fuel : Nat) : List Term → Term → Except String Term
  | ctx, .var i =>
    match ctx[i]? with
    | some t => .ok (if m = varNoShift then t else shift (i + 1) 0 t)
    | none => .error "束縛されていない変数"
  | _, .sort u => .ok (.sort (if m = typeInType then u else u + 1))
  | ctx, .pi a b => do
    let u ← if m = domNoSortCheck then pure 0 else do
      let ta ← infer m fuel ctx a
      asSort m fuel ta
    let tb ← infer m fuel (a :: ctx) b
    let v ← asSort m fuel tb
    pure (.sort (if m = piNoMax then v else max u v))
  | ctx, .lam a b => do
    if m ≠ domNoSortCheck then
      let ta ← infer m fuel ctx a
      let _ ← asSort m fuel ta
    let tb ← infer m fuel (a :: ctx) b
    pure (.pi a tb)
  | ctx, .app f x => do
    let tf ← infer m fuel ctx f
    let tx ← infer m fuel ctx x
    match whnf m fuel tf with
    | .pi a b =>
      if m = noArgCheck ∨ isDefEq m fuel a tx then pure (inst m b x)
      else throw "引数の型が合わない"
    | _ => throw "関数でないものに適用した"

/-! ## 6. 正規形（テストで使う。λ と Π の中まで計算する） -/

def nf (m : Mutant) : Nat → Term → Term
  | 0, t => t
  | fuel + 1, t =>
    match whnf m fuel t with
    | .pi a b => .pi (nf m fuel a) (nf m fuel b)
    | .lam a b => .lam (nf m fuel a) (nf m fuel b)
    | .app f x => .app (nf m fuel f) (nf m fuel x)
    | t' => t'

/-! ## 7. テストに使う項 -/

def T0 : Term := .sort 0
def T1 : Term := .sort 1

/-- 依存しない関数の型 a → b（b を束縛の下に入れるので 1 ずらす） -/
def arr (a b : Term) : Term := .pi a (shift 1 0 b)

/-- λ (A : Type 0) (x : A), x -/
def idT : Term := .lam T0 (.lam (.var 0) (.var 0))

/-- Church 数の型: Π (X : Type 0), (X → X) → X → X -/
def CNat : Term := .pi T0 (arr (arr (.var 0) (.var 0)) (arr (.var 0) (.var 0)))

/-- λ X f x, x -/
def czero : Term := .lam T0 (.lam (arr (.var 0) (.var 0)) (.lam (.var 1) (.var 0)))

/-- λ X f x, f x -/
def cone : Term := .lam T0 (.lam (arr (.var 0) (.var 0)) (.lam (.var 1) (.app (.var 1) (.var 0))))

/-- λ X f x, f (f x) -/
def ctwo : Term :=
  .lam T0 (.lam (arr (.var 0) (.var 0)) (.lam (.var 1) (.app (.var 1) (.app (.var 1) (.var 0)))))

/-- λ (n : CNat) X f x, f (n X f x) -/
def csucc : Term :=
  .lam CNat (.lam T0 (.lam (arr (.var 0) (.var 0)) (.lam (.var 1)
    (.app (.var 1) (.app (.app (.app (.var 3) (.var 2)) (.var 1)) (.var 0))))))

/-- 合格させるテスト: (名前, 項, 期待する型) -/
def positives : List (String × Term × Term) :=
  [ ("Type 0", T0, T1)
  , ("Π の宇宙", .pi T0 (.var 0), T1)
  , ("多相の恒等", idT, .pi T0 (.pi (.var 0) (.var 1)))
  , ("Church 数の型", CNat, T1)
  , ("Church の 0", czero, CNat)
  , ("Church の後者", csucc, arr CNat CNat)
  , ("恒等を CNat に", .app (.app (.lam T1 (.lam (.var 0) (.var 0))) CNat) czero, CNat)
  -- λ (B : Type 0) (b : B), idT B b 。束縛の下での代入が型に出る
  , ("依存する適用", .lam T0 (.lam (.var 0) (.app (.app idT (.var 1)) (.var 0))),
      .pi T0 (.pi (.var 0) (.var 1)))
  -- λ (A : Type 0) (f : A → A) (x : (λ B, B) A), f x 。x の型は計算すると A
  , ("計算してから比べる",
      .lam T0 (.lam (arr (.var 0) (.var 0)) (.lam (.app (.lam T0 (.var 0)) (.var 1))
        (.app (.var 1) (.var 0)))),
      .pi T0 (.pi (arr (.var 0) (.var 0)) (.pi (.app (.lam T0 (.var 0)) (.var 1)) (.var 2))))
  ]

/-- 落とさせるテスト: (名前, 項)。どれも型が付いてはいけない -/
def negatives : List (String × Term) :=
  [ ("自由変数", .var 0)
  , ("Type 0 を Type 0 の恒等に", .app idT T0)
  , ("Π 型を Type 0 の恒等に", .app idT (.pi T0 (.var 0)))
  , ("関数でないものへの適用", .lam T0 (.lam (.var 0) (.app (.var 0) (.var 0))))
  -- λ (A B : Type 0) (f : A → A) (b : B), f b
  , ("引数の型違い",
      .lam T0 (.lam T0 (.lam (arr (.var 1) (.var 1)) (.lam (.var 1) (.app (.var 1) (.var 0))))))
  -- λ (A : Type 0) (x : A) (y : x), y 。x は型ではない
  , ("型でないものを引数の型に", .lam T0 (.lam (.var 0) (.lam (.var 0) (.var 0))))
  , ("Π の中身が型でない", .pi T0 (.lam T0 (.var 0)))
  ]

/-- 正規形が分かっている例 -/
def normalForms : List (String × Term × Term) :=
  [ ("後者 0", .app csucc czero, cone)
  , ("後者 後者 0", .app csucc (.app csucc czero), ctwo)
  , ("恒等を CNat に", .app (.app (.lam T1 (.lam (.var 0) (.var 0))) CNat) czero, czero)
  ]

def fuel : Nat := 1000

def check (m : Mutant) (t : Term) : Option Term :=
  match infer m fuel [] t with
  | .ok ty => some ty
  | .error _ => none

def posFailures (m : Mutant) : List String :=
  positives.filterMap fun (n, t, ty) => if check m t = some ty then none else some n

def negFailures (m : Mutant) : List String :=
  negatives.filterMap fun (n, t) => if check m t = none then none else some n

/-- 型が計算すると等しいか（型が付かなかったもの同士も等しいとする） -/
def sameType : Option Term → Option Term → Bool
  | some a, some b => isDefEq correct fuel a b
  | none, none => true
  | some _, none => false
  | none, some _ => false

/-- 計算の前後で型が変わったもの（検査は正しい版、計算だけ変異させる）。
依存型では、型の中にも計算が残るので、字面ではなく計算してから比べる -/
def presFailures (m : Mutant) : List String :=
  positives.filterMap fun (n, t, _) =>
    if sameType (check correct (nf m fuel t)) (check correct t) then none else some n

def nfFailures (m : Mutant) : List String :=
  normalForms.filterMap fun (n, t, v) => if nf m fuel t = v then none else some n

def allMutants : List Mutant :=
  [correct, typeInType, piNoMax, noArgCheck, syntacticEq, varNoShift, domNoSortCheck, substNoShift]

def showList (l : List String) : String :=
  if l.isEmpty then "-" else ", ".intercalate l

#eval do
  for m in allMutants do
    IO.println s!"{repr m}"
    IO.println s!"  合格させるテストで落ちた: {showList (posFailures m)}"
    IO.println s!"  落とさせるテストで通った: {showList (negFailures m)}"
    IO.println s!"  計算で型が変わった:       {showList (presFailures m)}"
    IO.println s!"  正規形が違った:           {showList (nfFailures m)}"

/-! ## 8. カーネルの decide で確かめる -/

theorem correct_passes :
    posFailures correct = [] ∧ negFailures correct = [] ∧
    presFailures correct = [] ∧ nfFailures correct = [] := by decide

-- step1 では計算のテストでしか捕まらなかった変異が、依存型では型検査のテストで捕まる
theorem substNoShift_caught_by_positives : posFailures substNoShift ≠ [] := by decide

-- 合格させるテストだけでは捕まらない変異
theorem noArgCheck_only_by_negatives :
    posFailures noArgCheck = [] ∧ negFailures noArgCheck ≠ [] := by decide

-- 落とさせるテストだけでは捕まらない変異（拒みすぎる側に壊れる）
theorem syntacticEq_only_by_positives :
    posFailures syntacticEq ≠ [] ∧ negFailures syntacticEq = [] := by decide

#print axioms correct_passes
#print axioms substNoShift_caught_by_positives

end MiniLean.Dep
