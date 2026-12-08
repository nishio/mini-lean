/-
Lean のサブセットを自作する、の step7: 本物の Lean の宣言を読む（2026-12-09）。
実行: lean Export.lean（リポジトリの根で）
  読む書き出しは prelude.ndjson。作り方:
  leanexport Init.Prelude > prelude.ndjson （Lean 4.36.0 の toolchain に入っている）
Python 版: export.py
解説: https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step7_%E6%9C%AC%E7%89%A9%E3%81%AE_Lean_%E3%81%AE%E5%AE%A3%E8%A8%80%E3%82%92%E8%AA%AD%E3%82%80

1〜12 節は Props.lean（step5）のカーネルをそのまま写した。新しいのは 13 節から後
  13. 書き出し（lean4export 3.1.0 の形、1 行 1 JSON）を読み、連載の項に直す。直せない形は理由を付けて数える
  14. 依存の順に検査する。使う定数が通っていなければ、その宣言も通らない
  15. テスト（export-fixtures/ の小さな書き出し）と、読み込みを壊した版（変異）
  16. Init.Prelude を何割通せるか
読み込みはファイルを読む（IO）ので、step5 までのように結果を decide で定理にはしていない。
-/
import Lean.Data.Json

open Lean (Json)

namespace MiniLean.Export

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

/-! ## 13. 書き出しを読む

lean4export の書き出しは 1 行 1 JSON。名前・宇宙・式は表になっていて、番号（in・il・ie）で互いを指す。
名前の 0 番は空の名前、宇宙の 0 番は zero。式は、それを使う式より前に出る。
連載の項に直せない形は、項の代わりに理由（.error）を表に入れる。 -/

inductive Reader where
  | correct
  | bvarPlusOne       -- 束縛の番号を 1 つずらして読む
  | levelParamAsZero  -- 宇宙変数を拒まず 0 と読む
  deriving DecidableEq, Repr

def Reader.name : Reader → String
  | .correct => "correct"
  | .bvarPlusOne => "bvarPlusOne"
  | .levelParamAsZero => "levelParamAsZero"

/-- 落ちた理由。並びは、step8 以降で扱う順 -/
def reasons : List String :=
  ["宇宙変数", "型の引数", "添字", "入れ子", "相互", "let", "射影", "数の値", "文字列の値", "商型", "opaque"]

/-- 項か、直せない理由 -/
abbrev Read := Except String Term

structure Tables where
  names : Std.HashMap Nat String := ({} : Std.HashMap Nat String).insert 0 ""
  levels : Std.HashMap Nat (Except String Nat) := ({} : Std.HashMap Nat (Except String Nat)).insert 0 (.ok 0)
  exprs : Std.HashMap Nat Read := {}

def jget (j : Json) (k : String) : Json := j.getObjValD k
def jnat (j : Json) : Nat := (j.getNat?).toOption.getD 0
def jstr (j : Json) : String := (j.getStr?).toOption.getD ""
def jarr (j : Json) : Array Json := (j.getArr?).toOption.getD #[]
def jhas (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption.isSome

def readName (t : Tables) (o : Json) : String :=
  let (pre, s) :=
    if jhas o "str" then (jnat (jget (jget o "str") "pre"), jstr (jget (jget o "str") "str"))
    else (jnat (jget (jget o "num") "pre"), toString (jnat (jget (jget o "num") "i")))
  let p := t.names.getD pre ""
  if p.isEmpty then s else p ++ "." ++ s

def lookLevel (t : Tables) (i : Json) : Except String Nat :=
  t.levels.getD (jnat i) (.error "知らない宇宙")

def readLevel (r : Reader) (t : Tables) (o : Json) : Except String Nat :=
  if jhas o "succ" then do
    return (← lookLevel t (jget o "succ")) + 1
  else if jhas o "max" then do
    let ab := jarr (jget o "max")
    let a ← lookLevel t ab[0]!
    let b ← lookLevel t ab[1]!
    return max a b
  else if jhas o "imax" then do
    let ab := jarr (jget o "imax")
    let a ← lookLevel t ab[0]!
    let b ← lookLevel t ab[1]!
    return imax a b
  else if jhas o "param" then
    if r = .levelParamAsZero then .ok 0 else .error "宇宙変数"
  else .error "知らない宇宙の形"

def lookExpr (t : Tables) (i : Json) : Read :=
  t.exprs.getD (jnat i) (.error "知らない式")

def readExpr (r : Reader) (t : Tables) (o : Json) : Read :=
  if jhas o "bvar" then
    let i := jnat (jget o "bvar")
    .ok (.var (if r = .bvarPlusOne then i + 1 else i))
  else if jhas o "sort" then do
    return .sort (← lookLevel t (jget o "sort"))
  else if jhas o "const" then do
    let v := jget o "const"
    let us ← (jarr (jget v "us")).toList.mapM (lookLevel t)
    -- 連載の定数は宇宙を 1 つ（再帰子の動機の宇宙）しか持てない
    if us.length > 1 then throw "宇宙変数"
    return .const (t.names.getD (jnat (jget v "name")) "") (us.headD 0)
  else if jhas o "app" then do
    let v := jget o "app"
    let f ← lookExpr t (jget v "fn")
    let x ← lookExpr t (jget v "arg")
    return .app f x
  else if jhas o "lam" || jhas o "forallE" then do
    let isLam := jhas o "lam"
    let v := jget o (if isLam then "lam" else "forallE")
    let a ← lookExpr t (jget v "type")
    let b ← lookExpr t (jget v "body")
    return if isLam then .lam a b else .pi a b
  else if jhas o "letE" then .error "let"
  else if jhas o "proj" then .error "射影"
  else if jhas o "natVal" then .error "数の値"
  else if jhas o "strVal" then .error "文字列の値"
  else .error "知らない式の形"

/-! ## 14. 依存の順に検査する

宣言ごとに、まず自分の形（宇宙変数、型の引数…）を見る。次に、使う定数がどれも通っているかを見る。
どちらも良ければ、step5 のカーネルに足す。落ちた宣言には、元の理由（root）を付けて残す。
依存先が落ちた宣言の root は、その依存先の root。 -/

structure Result where
  kind : String           -- 帰納型・定義・定理・opaque・公理・商型
  name : String
  own : Option String     -- 自分の形で落ちた理由
  dep : Option String     -- 落ちた依存先
  root : Option String    -- 落ちた元の理由。通れば none、カーネルが拒めば "カーネル"
  msg : String := ""
  deriving Inhabited

structure State where
  tables : Tables := {}
  env : Env := []
  status : Std.HashMap String Result := {}
  results : Array Result := #[]

/-- 項に出る定数を、前から順に（一度ずつ）集める -/
def constsOf : Term → Array String × Std.HashSet String → Array String × Std.HashSet String
  | .const n _, (out, seen) => if seen.contains n then (out, seen) else (out.push n, seen.insert n)
  | .pi a b, acc => constsOf b (constsOf a acc)
  | .lam a b, acc => constsOf b (constsOf a acc)
  | .app f x, acc => constsOf x (constsOf f acc)
  | _, acc => acc

def firstReason (xs : List Read) : Option String :=
  xs.findSome? fun x => match x with | .error e => some e | .ok _ => none

def settle (st : State) (kind : String) (names : List String) (own : Option String)
    (terms : List Read) (mkItem : Unit → Item) : State :=
  let name := names.headD ""
  let own := own <|> firstReason terms
  let (res, env) : Result × Env :=
    match own with
    | some w => (⟨kind, name, some w, none, some w, ""⟩, st.env)
    | none =>
      let ts := terms.filterMap (·.toOption)
      let deps := (ts.foldl (fun acc t => constsOf t acc) (#[], Std.HashSet.ofList names)).1
      let failed := deps.toList.find? fun d =>
        match st.status.get? d with
        | some r => r.root.isSome
        | none => false
      match failed with
      | some d => (⟨kind, name, none, some d, (st.status.getD d default).root, ""⟩, st.env)
      | none =>
        match addItem .correct st.env (mkItem ()) with
        | .ok env => (⟨kind, name, none, none, none, ""⟩, env)
        | .error e => (⟨kind, name, none, none, some "カーネル", e⟩, st.env)
  { st with env := env,
            status := names.foldl (fun m n => m.insert n res) st.status,
            results := st.results.push res }

def orSort (x : Read) : Term := x.toOption.getD (.sort 0)

def readDecl (r : Reader) (st : State) (o : Json) : State :=
  let t := st.tables
  let nm (j : Json) : String := t.names.getD (jnat j) ""
  let simple : List (String × String × Kind) :=
    [("def", "定義", .defn), ("thm", "定理", .thm), ("axiom", "公理", .ax)]
  match simple.find? (fun (key, _, _) => jhas o key) with
  | some (key, kind, k) =>
    let v := jget o key
    let name := nm (jget v "name")
    let own := if (jarr (jget v "levelParams")).size > 0 && r ≠ .levelParamAsZero then some "宇宙変数" else none
    let ty := lookExpr t (jget v "type")
    let val : Option Read := if jhas v "value" then some (lookExpr t (jget v "value")) else none
    let terms := match val with | some x => [ty, x] | none => [ty]
    settle st kind [name] own terms fun _ => .decl ⟨name, k, orSort ty, val.map orSort⟩
  | none =>
    if jhas o "opaque" then
      settle st "opaque" [nm (jget (jget o "opaque") "name")] (some "opaque") [] fun _ => .ind ⟨"", 0, []⟩
    else if jhas o "quot" then
      settle st "商型" [nm (jget (jget o "quot") "name")] (some "商型") [] fun _ => .ind ⟨"", 0, []⟩
    else if jhas o "inductive" then
      let v := jget o "inductive"
      let types := jarr (jget v "types")
      let ty0 := types[0]!
      let I := nm (jget ty0 "name")
      let names := (types.toList.map fun x => nm (jget x "name"))
        ++ ((jarr (jget v "ctors")).toList.map fun c => nm (jget c "name"))
        ++ ((jarr (jget v "recs")).toList.map fun x => nm (jget x "name"))
      let own : Option String :=
        if types.size > 1 then some "相互"
        else if (jarr (jget ty0 "levelParams")).size > 0 && r ≠ .levelParamAsZero then some "宇宙変数"
        else if jnat (jget ty0 "numParams") > 0 then some "型の引数"
        else if jnat (jget ty0 "numIndices") > 0 then some "添字"
        else if jnat (jget ty0 "numNested") > 0 then some "入れ子"
        else none
      let ity := lookExpr t (jget ty0 "type")
      let ctors := (jarr (jget v "ctors")).toList.map fun c => (nm (jget c "name"), lookExpr t (jget c "type"))
      let terms := ity :: ctors.map (·.2)
      let univ : Option Nat := match ity with | .ok (.sort u) => some u | _ => none
      let own := if own.isNone && (firstReason terms).isNone && univ.isNone then some "型の形" else own
      settle st "帰納型" names own terms fun _ =>
        .ind ⟨I, univ.getD 0, ctors.map fun (c, x) => (c, orSort x)⟩
    else st

def readLine (r : Reader) (st : State) (o : Json) : State :=
  let t := st.tables
  if jhas o "in" then
    { st with tables := { t with names := t.names.insert (jnat (jget o "in")) (readName t o) } }
  else if jhas o "il" then
    { st with tables := { t with levels := t.levels.insert (jnat (jget o "il")) (readLevel r t o) } }
  else if jhas o "ie" then
    { st with tables := { t with exprs := t.exprs.insert (jnat (jget o "ie")) (readExpr r t o) } }
  else if jhas o "meta" then st
  else readDecl r st o

def readExport (r : Reader) (lines : Array String) : State :=
  lines.foldl (fun st l => match Json.parse l with
    | .ok o => readLine r st o
    | .error _ => st) {}

def passed (st : State) (n : String) : Bool :=
  match st.status.get? n with
  | some x => x.root.isNone
  | none => false

/-! ## 15. テストと、読み込みを壊した版 -/

def positives : List (String × String × List String) :=
  [ ("自分で書いた定義と定理", "fx.ndjson", ["Nat", "fst", "snd", "LEqN", "snd_eq"]) ]

def negatives : List (String × String × String) :=
  [ ("snd の値を fst にすり替えた", "fx-swap.ndjson", "snd_eq")
  , ("定理を、使う定義より前に置いた", "fx-order.ndjson", "snd_eq")
  , ("Nat.succ を正でない型にした", "fx-neg.ndjson", "Nat")
  , ("宇宙変数を使う定義", "fx-univ.ndjson", "myid") ]

def showList (l : List String) : String :=
  if l.isEmpty then "-" else ", ".intercalate l

def describe (st : State) (n : String) : String :=
  let x := st.status.getD n default
  match x.root, x.own, x.dep with
  | none, _, _ => "通った"
  | _, some w, _ => s!"自分の形（{w}）で落ちた"
  | _, _, some d => s!"依存先 {d} が落ちた"
  | _, _, _ => s!"カーネルが拒んだ（{x.msg}）"

/-! ## 16. Init.Prelude を何割通せるか -/

def kinds : List String := ["帰納型", "定義", "定理", "opaque", "公理", "商型"]

def report (st : State) : List String := Id.run do
  let rs := st.results.toList
  let ok := rs.filter (·.root.isNone)
  let mut out := [s!"宣言 {rs.length} 個のうち、通ったもの {ok.length} 個"]
  for k in kinds do
    let allK := rs.filter (·.kind = k)
    let okK := (allK.filter (·.root.isNone)).map (·.name)
    out := out ++ [s!"  {k} {allK.length} 個のうち {okK.length}: {showList okK}"]
  out := out ++ ["自分の形で落ちたもの（理由ごと）"]
  for why in reasons ++ ["型の形"] do
    let n := (rs.filter (·.own = some why)).length
    if n > 0 then out := out ++ [s!"  {why} {n}"]
  out := out ++ ["依存先が落ちて落ちたもの（元の理由ごと）"]
  for why in reasons ++ ["型の形", "カーネル"] do
    let n := (rs.filter fun x => x.dep.isSome && x.root = some why).length
    if n > 0 then out := out ++ [s!"  {why} {n}"]
  let kern := rs.filter fun x => x.root = some "カーネル" && x.dep.isNone
  out := out ++ [s!"カーネルが拒んだもの {kern.length}"]
  for x in kern do
    out := out ++ [s!"  {x.name}: {x.msg}"]
  return out

def main : IO Unit := do
  let base : System.FilePath := "experiments/mini-lean"
  let dir ← do
    if ← (base / "export-fixtures").pathExists then pure base else pure "."
  let fixture (f : String) : IO (Array String) := IO.FS.lines (dir / "export-fixtures" / f)
  let prelude ← IO.FS.lines (dir / "prelude.ndjson")
  for r in [Reader.correct, .bvarPlusOne, .levelParamAsZero] do
    IO.println r.name
    let mut posF : List String := []
    for (n, f, names) in positives do
      let st := readExport r (← fixture f)
      if !names.all (passed st) then posF := posF ++ [n]
    let mut negF : List String := []
    for (n, f, x) in negatives do
      if passed (readExport r (← fixture f)) x then negF := negF ++ [n]
    IO.println s!"  合格させるテストで落ちた: {showList posF}"
    IO.println s!"  落とさせるテストで通った: {showList negF}"
    let st := readExport r prelude
    IO.println s!"  Init.Prelude で通った宣言: {(st.results.toList.filter (·.root.isNone)).length}"
  IO.println "観察"
  let observations : List (String × Reader × List (String × String)) :=
    [ ("正しい読み込みで、落とさせるテストの書き出し", .correct,
        [("fx-swap.ndjson", "snd_eq"), ("fx-order.ndjson", "snd_eq"), ("fx-neg.ndjson", "Nat"),
         ("fx-univ.ndjson", "myid"), ("fx-univ.ndjson", "useId")])
    , ("Nat を Prop に置き、snd を fst にすり替えた書き出し", .correct,
        [("fx-prop.ndjson", "Nat"), ("fx-prop.ndjson", "snd"), ("fx-prop.ndjson", "snd_eq")])
    , ("番号を 1 つずらして読む", .bvarPlusOne,
        ["Nat", "fst", "snd", "LEqN", "snd_eq"].map fun n => ("fx.ndjson", n))
    , ("宇宙変数を 0 と読む", .levelParamAsZero,
        [("fx-univ.ndjson", "myid"), ("fx-univ.ndjson", "useId")]) ]
  for (title, r, cases) in observations do
    IO.println s!"  {title}"
    for (f, n) in cases do
      IO.println s!"    {f} の {n}: {describe (readExport r (← fixture f)) n}"
  IO.println s!"Init.Prelude（prelude.ndjson、{prelude.size} 行）を正しい読み込みで"
  for l in report (readExport .correct prelude) do
    IO.println l

#eval main

end MiniLean.Export
