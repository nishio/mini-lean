/-
Lean のサブセットを自作する、の step3: 定義と公理（2026-12-07）。
実行: lean Defs.lean
Python 版: defs.py
解説: https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step3_%E5%AE%9A%E7%BE%A9%E3%81%A8%E5%85%AC%E7%90%86

step2 からの違い
  - 名前の付いた宣言（def・theorem・axiom）を並べた環境を持つ
  - 項に `const` が増える。型は環境から引く
  - whnf が def を展開する（δ 簡約）
  - 宣言を足すときの検査（型が型か、値の型が合うか、名前が新しいか、自分を参照しないか）
  - `#print axioms` に当たる `axiomsOf`
-/

namespace MiniLean.Defs

/-! ## 1. 項と宣言 -/

inductive Term where
  | var (i : Nat)
  | sort (u : Nat)
  | pi (a b : Term)
  | lam (a b : Term)
  | app (f x : Term)
  | const (n : String)
  deriving DecidableEq, Repr

inductive Kind where
  | defn | thm | ax
  deriving DecidableEq, Repr

structure Decl where
  name : String
  kind : Kind
  type : Term
  value : Option Term   -- axiom は none
  deriving Repr

/-- 環境。後から足した宣言が先頭 -/
abbrev Env := List Decl

/-- 文字列の比べは `decide (a = b)` で書く。Lean 4.36.0 では String の `==` が順序のインスタンスを
経由し、`#print axioms` に Classical.choice が付く（g1 と g2 を並べて確かめた） -/
def has (l : List String) (n : String) : Bool := l.any (fun x => decide (x = n))

def Env.get? (env : Env) (n : String) : Option Decl := env.find? (fun d => decide (d.name = n))

/-! ## 2. わざと壊す場所（変異） -/

inductive Mutant where
  | correct
  | selfRef          -- 値を検査するとき、宣言自身を環境に入れておく（再帰を許してしまう）
  | noValueCheck     -- 値の型が宣言の型と合うかを確かめない
  | noTypeSortCheck  -- 宣言の型が「型」かを確かめない
  | dupNames         -- 同じ名前の宣言を足せる
  | noDelta          -- whnf が def を展開しない
  | axiomsShallow    -- #print axioms が直接使った定数しか見ない
  deriving DecidableEq, Repr

open Mutant

/-! ## 3. 番号のずらしと代入（step2 と同じ。const は変数を含まない） -/

def shift (d : Int) (c : Nat) : Term → Term
  | .var i => if i < c then .var i else .var (Int.toNat (i + d))
  | .sort u => .sort u
  | .pi a b => .pi (shift d c a) (shift d (c + 1) b)
  | .lam a b => .lam (shift d c a) (shift d (c + 1) b)
  | .app f x => .app (shift d c f) (shift d c x)
  | .const n => .const n

def subst (j : Nat) (s : Term) : Term → Term
  | .var i => if i = j then s else .var i
  | .sort u => .sort u
  | .pi a b => .pi (subst j s a) (subst (j + 1) (shift 1 0 s) b)
  | .lam a b => .lam (subst j s a) (subst (j + 1) (shift 1 0 s) b)
  | .app f x => .app (subst j s f) (subst j s x)
  | .const n => .const n

def inst (body arg : Term) : Term :=
  shift (-1) 0 (subst 0 (shift 1 0 arg) body)

/-! ## 4. 計算と等しさ（δ 簡約が増えた） -/

/-- 先頭を計算する。先頭が def の名前なら、値に置き換えて続ける（δ 簡約）。
theorem と axiom は展開しない -/
def whnf (m : Mutant) (env : Env) : Nat → Term → Term
  | 0, t => t
  | fuel + 1, .app f x =>
    match whnf m env fuel f with
    | .lam _ b => whnf m env fuel (inst b x)
    | f' => .app f' x
  | fuel + 1, .const n =>
    if m = noDelta then .const n
    else
      match env.get? n with
      | some d =>
        match d.kind, d.value with
        | .defn, some v => whnf m env fuel v
        | _, _ => .const n
      | none => .const n
  | _ + 1, t => t

def isDefEq (m : Mutant) (env : Env) : Nat → Term → Term → Bool
  | 0, _, _ => false
  | fuel + 1, s, t =>
    if s = t then true
    else
      match whnf m env fuel s, whnf m env fuel t with
      | .var i, .var j => i = j
      | .sort u, .sort v => u = v
      | .const a, .const b => a = b
      | .pi a b, .pi a' b' => isDefEq m env fuel a a' && isDefEq m env fuel b b'
      | .lam a b, .lam a' b' => isDefEq m env fuel a a' && isDefEq m env fuel b b'
      | .app f x, .app f' x' => isDefEq m env fuel f f' && isDefEq m env fuel x x'
      | _, _ => false

def asSort (m : Mutant) (env : Env) (fuel : Nat) (t : Term) : Except String Nat :=
  match whnf m env fuel t with
  | .sort u => .ok u
  | _ => .error "型でないもの"

/-! ## 5. 型検査（const が増えた） -/

def infer (m : Mutant) (env : Env) (fuel : Nat) : List Term → Term → Except String Term
  | ctx, .var i =>
    match ctx[i]? with
    | some t => .ok (shift (i + 1) 0 t)
    | none => .error "束縛されていない変数"
  | _, .sort u => .ok (.sort (u + 1))
  | ctx, .pi a b => do
    let u ← asSort m env fuel (← infer m env fuel ctx a)
    let v ← asSort m env fuel (← infer m env fuel (a :: ctx) b)
    pure (.sort (max u v))
  | ctx, .lam a b => do
    let _ ← asSort m env fuel (← infer m env fuel ctx a)
    let tb ← infer m env fuel (a :: ctx) b
    pure (.pi a tb)
  | ctx, .app f x => do
    let tf ← infer m env fuel ctx f
    let tx ← infer m env fuel ctx x
    match whnf m env fuel tf with
    | .pi a b =>
      if isDefEq m env fuel a tx then pure (inst b x)
      else throw "引数の型が合わない"
    | _ => throw "関数でないものに適用した"
  | _, .const n =>
    match env.get? n with
    | some d => .ok d.type
    | none => .error s!"知らない名前 {n}"

/-! ## 6. 宣言を足す -/

def fuel : Nat := 1000

def addDecl (m : Mutant) (env : Env) (d : Decl) : Except String Env := do
  if m ≠ dupNames && (env.get? d.name).isSome then
    throw s!"{d.name} はもうある"
  if m ≠ noTypeSortCheck then
    let _ ← asSort m env fuel (← infer m env fuel [] d.type)
  match d.kind, d.value with
  | .ax, none => pure ()
  | .ax, some _ => throw "axiom に値がある"
  | _, none => throw "値が無い"
  | _, some v =>
    let env' := if m = selfRef then d :: env else env
    let tv ← infer m env' fuel [] v
    if m ≠ noValueCheck && !isDefEq m env' fuel tv d.type then
      throw s!"{d.name} の値の型が合わない"
  pure (d :: env)

def runProgram (m : Mutant) (ds : List Decl) : Except String Env :=
  ds.foldlM (addDecl m) []

/-! ## 7. #print axioms に当たるもの -/

def consts : Term → List String
  | .var _ => []
  | .sort _ => []
  | .pi a b => consts a ++ consts b
  | .lam a b => consts a ++ consts b
  | .app f x => consts f ++ consts x
  | .const n => [n]

def directDeps (d : Decl) : List String :=
  consts d.type ++ (match d.value with | some v => consts v | none => [])

/-- 名前から、使っている宣言をたどって集める（燃料はたどる回数） -/
def reach (env : Env) : Nat → List String → List String → List String
  | 0, _, seen => seen
  | _, [], seen => seen
  | f + 1, n :: rest, seen =>
    if has seen n then reach env f rest seen
    else
      let ds := match env.get? n with | some d => directDeps d | none => []
      reach env f (ds ++ rest) (n :: seen)

/-- 宣言 n が依っている axiom の名前を、宣言した順に返す -/
def axiomsOf (m : Mutant) (env : Env) (n : String) : List String :=
  let seen :=
    if m = axiomsShallow then
      n :: (match env.get? n with | some d => directDeps d | none => [])
    else reach env 10000 [n] []
  env.reverse.filterMap fun d =>
    if d.kind = .ax && has seen d.name then some d.name else none

/-! ## 8. テストに使う宣言 -/

def T0 : Term := .sort 0
def T1 : Term := .sort 1
def arr (a b : Term) : Term := .pi a (shift 1 0 b)
def c (n : String) : Term := .const n
def ap (f : Term) (xs : List Term) : Term := xs.foldl .app f

def mkDef (n : String) (ty v : Term) : Decl := ⟨n, .defn, ty, some v⟩
def mkThm (n : String) (ty v : Term) : Decl := ⟨n, .thm, ty, some v⟩
def mkAx (n : String) (ty : Term) : Decl := ⟨n, .ax, ty, none⟩

/-- Church 数を名前付きで -/
def churchDecls : List Decl :=
  [ mkDef "CNat" T1 (.pi T0 (arr (arr (.var 0) (.var 0)) (arr (.var 0) (.var 0))))
  , mkDef "czero" (c "CNat") (.lam T0 (.lam (arr (.var 0) (.var 0)) (.lam (.var 1) (.var 0))))
  , mkDef "csucc" (arr (c "CNat") (c "CNat"))
      (.lam (c "CNat") (.lam T0 (.lam (arr (.var 0) (.var 0)) (.lam (.var 1)
        (.app (.var 1) (ap (.var 3) [.var 2, .var 1, .var 0]))))))
  , mkDef "cone" (c "CNat") (.app (c "csucc") (c "czero"))
  , mkDef "ctwo" (c "CNat") (.app (c "csucc") (c "cone"))
  -- λ m n X f x, m X f (n X f x)
  , mkDef "cadd" (arr (c "CNat") (arr (c "CNat") (c "CNat")))
      (.lam (c "CNat") (.lam (c "CNat") (.lam T0 (.lam (arr (.var 0) (.var 0)) (.lam (.var 1)
        (ap (.var 4) [.var 2, .var 1, ap (.var 3) [.var 2, .var 1, .var 0]]))))))
  -- ライプニッツの等しさ: a と b が等しいとは、a について成り立つことは全部 b でも成り立つこと
  -- LEq A a b := Π (P : A → Type 1), P a → P b
  , mkDef "LEq" (.pi T1 (arr (.var 0) (arr (.var 0) (.sort 2))))
      (.lam T1 (.lam (.var 0) (.lam (.var 1)
        (.pi (arr (.var 2) T1) (arr (.app (.var 0) (.var 2)) (.app (.var 0) (.var 1)))))))
  ]

/-- LEq の反射律: Π (A : Type 1) (a : A), LEq A a a -/
def reflDecl : Decl :=
  mkThm "refl" (.pi T1 (.pi (.var 0) (ap (c "LEq") [.var 1, .var 0, .var 0])))
    (.lam T1 (.lam (.var 0) (.lam (arr (.var 1) T1) (.lam (.app (.var 0) (.var 1)) (.var 0)))))

/-- 合格させるプログラム: (名前, 宣言の並び, 最後の宣言が依る axiom) -/
def positives : List (String × List Decl × List String) :=
  [ ("1 + 1 = 2 を計算で", churchDecls ++
      [ mkThm "one_add_one" (ap (c "LEq") [c "CNat", ap (c "cadd") [c "cone", c "cone"], c "ctwo"])
          (.lam (arr (c "CNat") T1) (.lam (.app (.var 0) (ap (c "cadd") [c "cone", c "cone"])) (.var 0))) ],
      [])
  , ("等しさの反射律", churchDecls ++ [reflDecl], [])
  , ("等しさの推移律", churchDecls ++
      -- Π A a b c, LEq A a b → LEq A b c → LEq A a c := λ A a b c h1 h2 P pa, h2 P (h1 P pa)
      [ mkThm "trans"
          (.pi T1 (.pi (.var 0) (.pi (.var 1) (.pi (.var 2)
            (arr (ap (c "LEq") [.var 3, .var 2, .var 1])
              (arr (ap (c "LEq") [.var 3, .var 1, .var 0]) (ap (c "LEq") [.var 3, .var 2, .var 0])))))))
          (.lam T1 (.lam (.var 0) (.lam (.var 1) (.lam (.var 2)
            (.lam (ap (c "LEq") [.var 3, .var 2, .var 1]) (.lam (ap (c "LEq") [.var 4, .var 2, .var 1])
              (.lam (arr (.var 5) T1) (.lam (.app (.var 0) (.var 5))
                (ap (.var 2) [.var 1, ap (.var 3) [.var 1, .var 0]]))))))))) ],
      [])
  , ("axiom を使った定理", churchDecls ++
      [ mkAx "magic" (.pi (.sort 2) (.var 0))
      , mkThm "cheat" (ap (c "LEq") [c "CNat", c "czero", c "cone"])
          (.app (c "magic") (ap (c "LEq") [c "CNat", c "czero", c "cone"])) ],
      ["magic"])
  , ("axiom を間接に使った定理", churchDecls ++
      [ mkAx "magic" (.pi (.sort 2) (.var 0))
      , mkThm "cheat" (ap (c "LEq") [c "CNat", c "czero", c "cone"])
          (.app (c "magic") (ap (c "LEq") [c "CNat", c "czero", c "cone"]))
      , mkThm "cheat2" (ap (c "LEq") [c "CNat", c "czero", c "cone"]) (c "cheat") ],
      ["magic"])
  ]

/-- 落とさせるプログラム: どれも、どこかの宣言で拒まれなければいけない -/
def negatives : List (String × List Decl) :=
  [ ("自分を参照する定義", churchDecls ++
      [ mkDef "bad" (.pi T1 (.var 0)) (c "bad") ])
  , ("偽の定理", churchDecls ++
      [ mkThm "wrong" (ap (c "LEq") [c "CNat", c "czero", c "cone"])
          (.lam (arr (c "CNat") T1) (.lam (.app (.var 0) (c "czero")) (.var 0))) ])
  , ("型でないものを axiom の型に", churchDecls ++
      [ mkAx "x" (c "czero") ])
  , ("知らない名前", [ mkDef "y" T1 (c "nothing") ])
  -- X を「中身のある型」で定義して t : X を示し、X を「空の型」で定義し直して t を使う
  , ("定義し直して偽を示す", churchDecls ++
      [ mkDef "X" T1 (.pi T0 (arr (.var 0) (.var 0)))
      , mkThm "t" (c "X") (.lam T0 (.lam (.var 0) (.var 0)))
      , mkDef "X" T1 (.pi T0 (.var 0))
      , mkThm "boom" (.pi T0 (.var 0)) (c "t") ])
  ]

def lastName (ds : List Decl) : String :=
  match ds.getLast? with | some d => d.name | none => ""

def posFailures (m : Mutant) : List String :=
  positives.filterMap fun (n, ds, axs) =>
    match runProgram m ds with
    | .ok env => if axiomsOf m env (lastName ds) = axs then none else some n
    | .error _ => some n

def negFailures (m : Mutant) : List String :=
  negatives.filterMap fun (n, ds) =>
    match runProgram m ds with
    | .ok _ => some n
    | .error _ => none

def allMutants : List Mutant :=
  [correct, selfRef, noValueCheck, noTypeSortCheck, dupNames, noDelta, axiomsShallow]

def showList (l : List String) : String :=
  if l.isEmpty then "-" else ", ".intercalate l

#eval do
  for m in allMutants do
    IO.println s!"{repr m}"
    IO.println s!"  合格させるテストで落ちた: {showList (posFailures m)}"
    IO.println s!"  落とさせるテストで通った: {showList (negFailures m)}"

/-! ## 9. カーネルの decide で確かめる -/

theorem correct_passes : posFailures correct = [] ∧ negFailures correct = [] := by decide

-- #print axioms の誤りは、合格させるテスト（axiom の一覧を期待と比べる）でしか捕まらない
theorem axiomsShallow_only_by_positives :
    posFailures axiomsShallow ≠ [] ∧ negFailures axiomsShallow = [] := by decide

#print axioms correct_passes

end MiniLean.Defs
