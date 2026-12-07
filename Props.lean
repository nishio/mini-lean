/-
Lean のサブセットを自作する、の step5: Prop（2026-12-07）。
実行: lean Props.lean
Python 版: props.py
解説: https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step5_Prop

step4 からの違い
  - 宇宙を Lean と同じ Sort u にする。Sort 0 が Prop、Sort (n+1) が Type n
  - Π の宇宙を imax にする: 中身が Prop なら Π 全体も Prop（非可述性）
  - 証明の無関係性: 型が Prop の 2 つの項は、型が等しければ等しい
    そのために、検査せずに型だけを求める inferOnly を足し、isDefEq に文脈を渡す
  - Prop に置いた帰納型は、Prop にしか除去できない（部分単一の型を除く）
まだ無いもの: 宇宙変数（Lean の `Sort u` の u を後から決めること）
-/

namespace MiniLean.Props

/-! ## 1. 項・宣言・環境 -/

inductive Term where
  | var (i : Nat)
  | sort (u : Nat)     -- Sort u。Sort 0 が Prop、Sort (n+1) が Type n
  | pi (a b : Term)
  | lam (a b : Term)
  | app (f x : Term)
  | const (n : String) (u : Nat)   -- u は再帰子の動機の宇宙 Sort u。ほかの定数では 0
  deriving DecidableEq, Repr

inductive Kind where
  | defn | thm | ax
  | ind (ctors : List String)        -- 帰納型。構成子の名前を順に
  | ctor (ind : String) (idx : Nat)  -- 構成子。何番目か
  | recur (ind : String)             -- 再帰子
  deriving DecidableEq, Repr

structure Decl where
  name : String
  kind : Kind
  type : Term
  value : Option Term
  deriving Repr

/-- inductive 宣言の入力: 名前、入る宇宙 Sort u（0 なら Prop）、構成子の名前と型 -/
structure IndDecl where
  name : String
  univ : Nat
  ctors : List (String × Term)
  deriving Repr

inductive Item where
  | decl (d : Decl)
  | ind (i : IndDecl)
  deriving Repr

abbrev Env := List Decl

def has (l : List String) (n : String) : Bool := l.any (fun x => decide (x = n))
def Env.get? (env : Env) (n : String) : Option Decl := env.find? (fun d => decide (d.name = n))

/-! ## 2. わざと壊す場所（変異） -/

inductive Mutant where
  | correct
  | predicativeProp  -- Π の宇宙を imax でなく max にする（Prop の非可述性をなくす）
  | noProofIrrel     -- 証明の無関係性を入れない
  | proofIrrelAll    -- 証明の無関係性を、Prop 以外の型にも広げる
  | largeElimAll     -- Prop の帰納型から何にでも除去できる
  | largeElimNone    -- Prop の帰納型からは、部分単一の型でも Prop にしか除去できない
  | propInProp       -- Prop : Prop にする
  deriving DecidableEq, Repr

open Mutant

def imax (u v : Nat) : Nat := if v = 0 then 0 else max u v

/-! ## 3. 番号のずらしと代入 -/

def shift (d : Int) (c : Nat) : Term → Term
  | .var i => if i < c then .var i else .var (Int.toNat (i + d))
  | .sort u => .sort u
  | .pi a b => .pi (shift d c a) (shift d (c + 1) b)
  | .lam a b => .lam (shift d c a) (shift d (c + 1) b)
  | .app f x => .app (shift d c f) (shift d c x)
  | .const n u => .const n u

def subst (j : Nat) (s : Term) : Term → Term
  | .var i => if i = j then s else .var i
  | .sort u => .sort u
  | .pi a b => .pi (subst j s a) (subst (j + 1) (shift 1 0 s) b)
  | .lam a b => .lam (subst j s a) (subst (j + 1) (shift 1 0 s) b)
  | .app f x => .app (subst j s f) (subst j s x)
  | .const n u => .const n u

def inst (body arg : Term) : Term :=
  shift (-1) 0 (subst 0 (shift 1 0 arg) body)

def ap (f : Term) (xs : List Term) : Term := xs.foldl .app f

/-- Π の列をほどく: Π (a1 : A1) … (ak : Ak), B ↦ ([A1, …, Ak], B) -/
def unpi : Term → List Term × Term
  | .pi a b => let r := unpi b; (a :: r.1, r.2)
  | t => ([], t)

def piAll (as : List Term) (b : Term) : Term := as.foldr .pi b
def lamAll (as : List Term) (b : Term) : Term := as.foldr .lam b

/-- 適用の列をほどく: f a1 … ak ↦ (f, [a1, …, ak]) -/
def spine : Term → Term × List Term
  | .app f x => let r := spine f; (r.1, r.2 ++ [x])
  | t => (t, [])

/-- `[var (n-1), …, var 0]` -/
def vars (n : Nat) : List Term := (List.range n).reverse.map .var

def mentions (n : String) : Term → Bool
  | .const m _ => decide (m = n)
  | .var _ => false
  | .sort _ => false
  | .pi a b => mentions n a || mentions n b
  | .lam a b => mentions n a || mentions n b
  | .app a b => mentions n a || mentions n b

def isConst (n : String) : Term → Bool
  | .const m _ => decide (m = n)
  | _ => false

/-! ## 4. 構成子の引数の分類と、厳密正値性

構成子の引数の型は次のどれか。
  - plain: 帰納型を含まない
  - direct: 帰納型そのもの（`succ : Nat → Nat` の引数）
  - func: `Π (x1 : B1) … (xn : Bn), I` で、B に帰納型を含まない（無限に枝分かれする木）
  - bad: それ以外で帰納型を含む（`(Bad → Empty) → Bad` の引数）。厳密正値性を破る -/

inductive ArgKind where
  | plain | direct | func (n : Nat) | bad
  deriving DecidableEq, Repr

def classify (I : String) (a : Term) : ArgKind :=
  if !mentions I a then .plain
  else
    let (bs, r) := unpi a
    if isConst I r && bs.all (fun b => !mentions I b) then
      if bs.isEmpty then .direct else .func bs.length
    else .bad

/-! ## 5. 再帰子の型を作る

`I.rec.{w} : Π (motive : I → Sort w), minor_0 → … → minor_{n-1} → Π (t : I), motive t`
構成子 `c : Π (a1 : A1) … (ak : Ak), I` の場合（minor）は
`Π (a1 : A1) … (ak : Ak), Π (帰納法の仮定 …), motive (c a1 … ak)`。
帰納法の仮定は、direct な引数 a に `motive a`、func な引数 f に `Π (xs : Bs), motive (f xs)`。 -/

/-- i 番目の構成子の場合の型。外側に motive と、前の場合 i 個が束縛されている -/
def minorType (I c : String) (cty : Term) (i : Nat) : Term :=
  let (args, _) := unpi cty
  let k := args.length
  -- 再帰する引数の位置
  let recs := (List.range k).filter fun p =>
    match args[p]? with
    | some a => match classify I a with | .direct => true | .func _ => true | _ => false
    | none => false
  let R := recs.length
  -- 帰納法の仮定の型（r 個目。k 個の引数と r 個の仮定の内側で書く）
  let ihType (r p : Nat) : Term :=
    let a := match args[p]? with | some a => a | none => .sort 0
    let (bs, _) := unpi (shift (Int.ofNat (k - p + r)) 0 a)
    let n := bs.length
    piAll bs (.app (.var (i + k + r + n)) (ap (.var (k - 1 - p + r + n)) (vars n)))
  let ihs := (List.range R).map fun r => ihType r (recs.getD r 0)
  let result := .app (.var (i + k + R)) (ap (.const c 0) ((vars (k + R)).take k))
  piAll args (piAll ihs result)

def ctorsOf (env : Env) (I : String) : List String :=
  match env.get? I with
  | some ⟨_, .ind cs, _, _⟩ => cs
  | _ => []

def ctorType (env : Env) (c : String) : Term :=
  match env.get? c with
  | some d => d.type
  | none => .sort 0

def recType (env : Env) (I : String) (w : Nat) : Term :=
  let cs := ctorsOf env I
  let n := cs.length
  let minors := (List.range n).map fun i =>
    let c := cs.getD i ""
    minorType I c (ctorType env c) i
  .pi (.pi (.const I 0) (.sort w))
    (piAll minors (.pi (.const I 0) (.app (.var (n + 1)) (.var 0))))

/-! ## 6. ι 簡約

`I.rec motive minor_0 … minor_{n-1} (c_i a1 … ak)` を
`minor_i a1 … ak (帰納法の仮定 …)` に置き換える。帰納法の仮定は再帰子をもう一度呼んだもの。 -/

/-- 構成子の i 番目の引数の型に、実際の引数 a_0 … a_{i-1} を入れる -/
def instArgs (t : Term) (as : List Term) : Term :=
  (List.range as.length).reverse.foldl (fun t j => inst t (shift (Int.ofNat j) 0 (as.getD j (.sort 0)))) t

def iotaStep (env : Env) (I : String) (w : Nat) (args : List Term) (major : Term) :
    Option Term :=
  let cs := ctorsOf env I
  let n := cs.length
  let motive := args.getD 0 (.sort 0)
  let minors := (args.drop 1).take n
  match spine major with
  | (.const c _, cargs) =>
    match env.get? c with
    | some ⟨_, .ctor I' i, cty, _⟩ =>
      if decide (I' = I) then
        let (atys, _) := unpi cty
        if cargs.length = atys.length then
          let minor := minors.getD i (.sort 0)
          let recApp (shiftBy : Nat) (x : Term) : Term :=
            ap (.const (I ++ ".rec") w) ((motive :: minors).map (shift (Int.ofNat shiftBy) 0) ++ [x])
          let ihs := (List.range atys.length).filterMap fun p =>
            let a := atys.getD p (.sort 0)
            let x := cargs.getD p (.sort 0)
            match classify I a with
            | .direct => some (recApp 0 x)
            | .func _ =>
              let (bs, _) := unpi (instArgs a (cargs.take p))
              let k := bs.length
              some (lamAll bs (recApp k (ap (shift (Int.ofNat k) 0 x) (vars k))))
            | _ => none
          some (ap minor (cargs ++ ihs))
        else none
      else none
    | _ => none
  | _ => none

/-! ## 7. 計算 -/

def recInfo (env : Env) : Term → Option (String × Nat)
  | .const n w =>
    match env.get? n with
    | some ⟨_, .recur I, _, _⟩ => some (I, w)
    | _ => none
  | _ => none

def whnf (env : Env) : Nat → Term → Term
  | 0, t => t
  | fuel + 1, .app f x =>
    match whnf env fuel f with
    | .lam _ b => whnf env fuel (inst b x)
    | f' =>
      let t' := Term.app f' x
      let (h, args) := spine t'
      match recInfo env h with
      | some (I, w) =>
        if args.length = (ctorsOf env I).length + 2 then
          match iotaStep env I w args (whnf env fuel x) with
          | some r => whnf env fuel r
          | none => t'
        else t'
      | none => t'
  | fuel + 1, .const n u =>
    match env.get? n with
    | some ⟨_, .defn, _, some v⟩ => whnf env fuel v
    | _ => .const n u
  | _ + 1, t => t

def sortOfSort (m : Mutant) (u : Nat) : Nat := if m = propInProp && u = 0 then 0 else u + 1
def piSort (m : Mutant) (u v : Nat) : Nat := if m = predicativeProp then max u v else imax u v

def asSortW (env : Env) (fuel : Nat) (t : Term) : Except String Nat :=
  match whnf env fuel t with
  | .sort u => .ok u
  | _ => .error "型でないもの"

/-! ## 8. 検査せずに型だけを求める（inferOnly）

証明の無関係性では「この項の型は Prop か」を、等しさを比べている途中で知る必要がある。
引数の型を確かめずに型だけを求めれば、isDefEq を呼ばずに済む（Lean のカーネルの infer_type にも
「検査しない」形がある）。 -/

def inferOnly (m : Mutant) (env : Env) (fuel : Nat) : List Term → Term → Except String Term
  | ctx, .var i =>
    match ctx[i]? with
    | some t => .ok (shift (i + 1) 0 t)
    | none => .error "束縛されていない変数"
  | _, .sort u => .ok (.sort (sortOfSort m u))
  | ctx, .pi a b => do
    let u ← asSortW env fuel (← inferOnly m env fuel ctx a)
    let v ← asSortW env fuel (← inferOnly m env fuel (a :: ctx) b)
    pure (.sort (piSort m u v))
  | ctx, .lam a b => do
    let tb ← inferOnly m env fuel (a :: ctx) b
    pure (.pi a tb)
  | ctx, .app f x => do
    let tf ← inferOnly m env fuel ctx f
    match whnf env fuel tf with
    | .pi _ b => pure (inst b x)
    | _ => throw "関数でないものに適用した"
  | _, .const n w =>
    match env.get? n with
    | some ⟨_, .recur I, _, _⟩ => .ok (recType env I w)
    | some d => .ok d.type
    | none => .error s!"知らない名前 {n}"

/-- t が証明なら（型の型が Prop なら）、その型を返す -/
def proofType (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (t : Term) : Option Term :=
  match inferOnly m env fuel ctx t with
  | .ok ty =>
    if m = proofIrrelAll then some ty
    else
      match inferOnly m env fuel ctx ty with
      | .ok s => match whnf env fuel s with
        | .sort 0 => some ty
        | _ => none
      | .error _ => none
  | .error _ => none

/-! ## 9. 等しさ（文脈と、証明の無関係性が増えた） -/

def isDefEq (m : Mutant) (env : Env) : Nat → List Term → Term → Term → Bool
  | 0, _, _, _ => false
  | fuel + 1, ctx, s, t =>
    if s = t then true
    else
      let irrel : Bool :=
        if m = noProofIrrel then false
        else
          match proofType m env fuel ctx s, proofType m env fuel ctx t with
          | some ts, some tt => isDefEq m env fuel ctx ts tt
          | _, _ => false
      if irrel then true
      else
        match whnf env fuel s, whnf env fuel t with
        | .var i, .var j => i = j
        | .sort u, .sort v => u = v
        | .const a u, .const b v => a = b && u = v
        | .pi a b, .pi a' b' => isDefEq m env fuel ctx a a' && isDefEq m env fuel (a :: ctx) b b'
        | .lam a b, .lam a' b' => isDefEq m env fuel ctx a a' && isDefEq m env fuel (a :: ctx) b b'
        | .app f x, .app f' x' => isDefEq m env fuel ctx f f' && isDefEq m env fuel ctx x x'
        | _, _ => false

/-! ## 10. どこへ除去できるか

Prop に置いた帰納型の再帰子は、動機が Prop（Sort 0）のときだけ使える。
例外は部分単一（subsingleton）の型: 構成子が無いか、構成子が 1 つで引数が全部証明のもの。 -/

def univOf (env : Env) (I : String) : Nat :=
  match env.get? I with
  | some d => match d.type with | .sort u => u | _ => 0
  | none => 0

def argsAllProp (m : Mutant) (env : Env) (fuel : Nat) : List Term → List Term → Bool
  | _, [] => true
  | ctx, a :: rest =>
    (match inferOnly m env fuel ctx a with
     | .ok s => (match whnf env fuel s with | .sort 0 => true | _ => false)
     | .error _ => false)
    && argsAllProp m env fuel (a :: ctx) rest

def subsingleton (m : Mutant) (env : Env) (fuel : Nat) (I : String) : Bool :=
  match ctorsOf env I with
  | [] => true
  | [c] => argsAllProp m env fuel [] (unpi (ctorType env c)).1
  | _ => false

def elimAllowed (m : Mutant) (env : Env) (fuel : Nat) (I : String) (w : Nat) : Bool :=
  if w = 0 || univOf env I ≠ 0 || m = largeElimAll then true
  else if m = largeElimNone then false
  else subsingleton m env fuel I

/-! ## 11. 型検査 -/

def infer (m : Mutant) (env : Env) (fuel : Nat) : List Term → Term → Except String Term
  | ctx, .var i =>
    match ctx[i]? with
    | some t => .ok (shift (i + 1) 0 t)
    | none => .error "束縛されていない変数"
  | _, .sort u => .ok (.sort (sortOfSort m u))
  | ctx, .pi a b => do
    let u ← asSortW env fuel (← infer m env fuel ctx a)
    let v ← asSortW env fuel (← infer m env fuel (a :: ctx) b)
    pure (.sort (piSort m u v))
  | ctx, .lam a b => do
    let _ ← asSortW env fuel (← infer m env fuel ctx a)
    let tb ← infer m env fuel (a :: ctx) b
    pure (.pi a tb)
  | ctx, .app f x => do
    let tf ← infer m env fuel ctx f
    let tx ← infer m env fuel ctx x
    match whnf env fuel tf with
    | .pi a b =>
      if isDefEq m env fuel ctx a tx then pure (inst b x)
      else throw "引数の型が合わない"
    | _ => throw "関数でないものに適用した"
  | _, .const n w =>
    match env.get? n with
    | some ⟨_, .recur I, _, _⟩ =>
      if elimAllowed m env fuel I w then .ok (recType env I w)
      else .error s!"{I} は Prop なので Sort {w} へは除去できない"
    | some d => .ok d.type
    | none => .error s!"知らない名前 {n}"

/-! ## 12. 宣言を足す（step4 と同じ。宇宙の検査は imax で自然に Prop を許す） -/

def fuel : Nat := 1000

def addDecl (m : Mutant) (env : Env) (d : Decl) : Except String Env := do
  if (env.get? d.name).isSome then throw s!"{d.name} はもうある"
  let _ ← asSortW env fuel (← infer m env fuel [] d.type)
  match d.kind, d.value with
  | .ax, none => pure ()
  | _, some v =>
    let tv ← infer m env fuel [] v
    if !isDefEq m env fuel [] tv d.type then throw s!"{d.name} の値の型が合わない"
  | _, _ => throw "宣言の形がおかしい"
  pure (d :: env)

def addInd (m : Mutant) (env : Env) (i : IndDecl) : Except String Env := do
  let names := i.name :: (i.name ++ ".rec") :: i.ctors.map (·.1)
  for n in names do
    if (env.get? n).isSome then throw s!"{n} はもうある"
  let indDecl : Decl := ⟨i.name, .ind (i.ctors.map (·.1)), .sort i.univ, none⟩
  let env1 := indDecl :: env
  for (c, cty) in i.ctors do
    let (args, r) := unpi cty
    if !isConst i.name r then throw s!"{c} の結果が {i.name} でない"
    let u ← asSortW env1 fuel (← infer m env1 fuel [] cty)
    if u ≠ i.univ then throw s!"{c} の引数が Sort {i.univ} に収まらない"
    if args.any (fun a => classify i.name a = .bad) then
      throw s!"{c} の引数に {i.name} が正でない位置に出る"
  let ctorDecls := (List.range i.ctors.length).map fun j =>
    let (c, cty) := i.ctors.getD j ("", .sort 0)
    (⟨c, .ctor i.name j, cty, none⟩ : Decl)
  let recDecl : Decl := ⟨i.name ++ ".rec", .recur i.name, .sort 0, none⟩
  pure (recDecl :: ctorDecls.reverse ++ env1)

def addItem (m : Mutant) (env : Env) : Item → Except String Env
  | .decl d => addDecl m env d
  | .ind i => addInd m env i

def runProgram (m : Mutant) (items : List Item) : Except String Env :=
  items.foldlM (addItem m) []

/-! ## 13. テストに使う宣言 -/

def P0 : Term := .sort 0   -- Prop
def T0 : Term := .sort 1   -- Type 0
def T1 : Term := .sort 2   -- Type 1
def arr (a b : Term) : Term := .pi a (shift 1 0 b)
def c (n : String) : Term := .const n 0
def N : Term := c "Nat"

def mkDef (n : String) (ty v : Term) : Item := .decl ⟨n, .defn, ty, some v⟩
def mkThm (n : String) (ty v : Term) : Item := .decl ⟨n, .thm, ty, some v⟩
def mkInd (n : String) (u : Nat) (cs : List (String × Term)) : Item := .ind ⟨n, u, cs⟩

def nat : Nat → Term
  | 0 => c "zero"
  | k + 1 => .app (c "succ") (nat k)

def prelude : List Item :=
  [ mkInd "Nat" 1 [("zero", N), ("succ", arr N N)]
  , mkInd "Unit" 1 [("star", c "Unit")]
  , mkInd "Empty" 1 []
  , mkInd "TrueP" 0 [("intro", c "TrueP")]
  , mkInd "FalseP" 0 []
  -- LEq A a b := Π (P : A → Prop), P a → P b 。Prop に入る（非可述性）
  , mkDef "LEq" (.pi T0 (arr (.var 0) (arr (.var 0) P0)))
      (.lam T0 (.lam (.var 0) (.lam (.var 1)
        (.pi (arr (.var 2) P0) (arr (.app (.var 0) (.var 2)) (.app (.var 0) (.var 1)))))))
  , mkDef "add" (arr N (arr N N))
      (.lam N (.lam N (ap (.const "Nat.rec" 1)
        [.lam N N, .var 1, .lam N (.lam N (.app (c "succ") (.var 0))), .var 0])))
  ]

def leq (a x y : Term) : Term := ap (c "LEq") [a, x, y]
def byCompute (a x : Term) : Term := .lam (arr a P0) (.lam (.app (.var 0) x) (.var 0))

/-- Π (A : Type 0) (a : A), LEq A a a -/
def reflItem : Item :=
  mkThm "refl" (.pi T0 (.pi (.var 0) (leq (.var 1) (.var 0) (.var 0))))
    (.lam T0 (.lam (.var 0) (.lam (arr (.var 1) P0) (.lam (.app (.var 0) (.var 1)) (.var 0)))))

def positives : List (String × List Item) :=
  [ ("Π の非可述性", prelude ++
      [ mkDef "idProp" P0 (.pi P0 (arr (.var 0) (.var 0))) ])
  , ("2 + 2 = 4 を計算で", prelude ++
      [ mkThm "two_add_two" (leq N (ap (c "add") [nat 2, nat 2]) (nat 4))
          (byCompute N (ap (c "add") [nat 2, nat 2])) ])
  -- λ A a b h, h (λ x, LEq A x a) (refl A a) 。動機が Prop を返すので、非可述性で書ける
  , ("等しさの対称律", prelude ++ [reflItem,
      mkThm "symm"
        (.pi T0 (.pi (.var 0) (.pi (.var 1)
          (arr (leq (.var 2) (.var 1) (.var 0)) (leq (.var 2) (.var 0) (.var 1))))))
        (.lam T0 (.lam (.var 0) (.lam (.var 1) (.lam (leq (.var 2) (.var 1) (.var 0))
          (ap (.var 0) [.lam (.var 3) (leq (.var 4) (.var 0) (.var 3)), ap (c "refl") [.var 3, .var 2]])))))])
  -- λ P h1 h2 Q q, q : Q h1 → Q h2 。h1 と h2 は同じ命題の証明なので等しい
  , ("証明の無関係性", prelude ++
      [ mkThm "irrel"
          (.pi P0 (.pi (.var 0) (.pi (.var 1) (.pi (arr (.var 2) P0)
            (arr (.app (.var 0) (.var 2)) (.app (.var 0) (.var 1)))))))
          (.lam P0 (.lam (.var 0) (.lam (.var 1) (.lam (arr (.var 2) P0)
            (.lam (.app (.var 0) (.var 2)) (.var 0)))))) ])
  -- 構成子 1 つで引数の無い Prop の型は、Type へも除去できる
  , ("部分単一の型からの大きな除去", prelude ++
      [ mkDef "toNat" (arr (c "TrueP") N)
          (.lam (c "TrueP") (ap (.const "TrueP.rec" 1) [.lam (c "TrueP") N, nat 0, .var 0])) ])
  , ("偽からは何でも", prelude ++
      [ mkDef "exfalso" (.pi T0 (arr (c "FalseP") (.var 0)))
          (.lam T0 (.lam (c "FalseP") (ap (.const "FalseP.rec" 1) [.lam (c "FalseP") (.var 2), .var 0]))) ])
  -- IsZero n := Nat.rec (λ _, Prop) TrueP (λ k ih, FalseP) n
  , ("0 ≠ 1", prelude ++
      [ mkDef "IsZero" (arr N P0)
          (.lam N (ap (.const "Nat.rec" 1) [.lam N P0, c "TrueP", .lam N (.lam P0 (c "FalseP")), .var 0]))
      , mkThm "zero_ne_one" (arr (leq N (nat 0) (nat 1)) (c "FalseP"))
          (.lam (leq N (nat 0) (nat 1)) (ap (.var 0) [c "IsZero", c "intro"])) ])
  ]

def negatives : List (String × List Item) :=
  -- Prop に置いた Bool。t と f は証明の無関係性で等しい。そこから Type へ除去できると矛盾する
  [ ("Prop の Bool から矛盾", prelude ++
      [ mkInd "PBool" 0 [("t", c "PBool"), ("f", c "PBool")]
      , mkDef "T" (arr (c "PBool") T0)
          (.lam (c "PBool") (ap (.const "PBool.rec" 2) [.lam (c "PBool") T0, c "Unit", c "Empty", .var 0]))
      -- LEqT A a b := Π (P : A → Type 0), P a → P b
      , mkDef "LEqT" (.pi P0 (arr (.var 0) (arr (.var 0) T1)))
          (.lam P0 (.lam (.var 0) (.lam (.var 1)
            (.pi (arr (.var 2) T0) (arr (.app (.var 0) (.var 2)) (.app (.var 0) (.var 1)))))))
      , mkDef "e" (ap (c "LEqT") [c "PBool", c "t", c "f"])
          (.lam (arr (c "PBool") T0) (.lam (.app (.var 0) (c "t")) (.var 0)))
      , mkThm "boom" (c "Empty") (ap (c "e") [c "T", c "star"]) ])
  , ("Nat に証明の無関係性", prelude ++
      [ mkThm "bad" (leq N (nat 0) (nat 1)) (byCompute N (nat 0)) ])
  , ("Prop : Prop", prelude ++
      [ mkDef "pp" P0 P0 ])
  ]

def posFailures (m : Mutant) : List String :=
  positives.filterMap fun (n, items) =>
    match runProgram m items with
    | .ok _ => none
    | .error _ => some n

def negFailures (m : Mutant) : List String :=
  negatives.filterMap fun (n, items) =>
    match runProgram m items with
    | .ok _ => some n
    | .error _ => none

def allMutants : List Mutant :=
  [correct, predicativeProp, noProofIrrel, proofIrrelAll, largeElimAll, largeElimNone, propInProp]

def showList (l : List String) : String :=
  if l.isEmpty then "-" else ", ".intercalate l

#eval do
  for m in allMutants do
    IO.println s!"{repr m}"
    IO.println s!"  合格させるテストで落ちた: {showList (posFailures m)}"
    IO.println s!"  落とさせるテストで通った: {showList (negFailures m)}"

/-! ## 14. カーネルの decide で確かめる -/

theorem correct_passes : posFailures correct = [] ∧ negFailures correct = [] := by decide

-- Prop の Bool からの大きな除去を許すと、公理なしで Empty の要素が作れてしまう
theorem largeElimAll_breaks : negFailures largeElimAll = ["Prop の Bool から矛盾"] := by decide

#print axioms correct_passes

end MiniLean.Props
