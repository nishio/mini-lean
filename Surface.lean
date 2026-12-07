/-
Lean のサブセットを自作する、の step6: 表面の言語（2026-12-07）。
実行: lean Surface.lean
Python 版: surface.py
解説: https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step6_%E8%A1%A8%E9%9D%A2%E3%81%AE%E8%A8%80%E8%AA%9E

ここまでの step は、カーネル（証明を検査する部分）だった。step6 は、その外側で、人が書く文字列を
カーネルの項に直す部分（Lean ではエラボレータとタクティク）を作る。
  - パーサ: 文字列を構文の木にする
  - 名前を de Bruijn 添字に直す
  - 暗黙の引数 `{A : Type}` を穴（メタ変数）で埋め、単一化で中身を決める
  - タクティク intro・exact・apply: ゴール（埋めるべき穴）を少しずつ項で埋める
  - できた項を、step5 のカーネル（このファイルの前半に写した）にもう一度検査させる
この外側は信じない部分なので、止まることを示さず partial def で書いた。
-/

namespace MiniLean.Surface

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

/-! ## 13. 基本の宣言（step5 と同じ） -/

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


/-! ## 14. 表面の構文 -/

inductive Syn where
  | ident (n : String)
  | explicit (n : String)               -- @f: 暗黙の引数を入れない
  | hole                                -- _
  | prop
  | type                                -- Type（= Type 0）
  | pi (x : String) (implicit : Bool) (a b : Syn)
  | lam (x : String) (a b : Syn)
  | app (f x : Syn)
  deriving Repr, Inhabited

inductive Tac where
  | intro (x : String)
  | exact (s : Syn)
  | apply (s : Syn)
  deriving Repr, Inhabited

inductive Body where
  | term (s : Syn)
  | tactics (ts : List Tac)
  | none
  deriving Repr, Inhabited

structure SDecl where
  kind : Kind
  name : String
  type : Syn
  body : Body
  deriving Repr

/-! ## 15. 字句と構文の解析 -/

inductive Tok where
  | id (s : String)
  | sym (s : String)
  deriving DecidableEq, Repr, Inhabited

def isIdChar (c : Char) : Bool := c.isAlphanum || c = '_' || c = '.' || c = '\''

partial def tokenize (cs : List Char) : List Tok :=
  match cs with
  | [] => []
  | ch :: rest =>
    if ch = ' ' || ch = '\n' then tokenize rest
    else if ch = ':' then
      match rest with
      | '=' :: r => .sym ":=" :: tokenize r
      | _ => .sym ":" :: tokenize rest
    else if ch = '=' then
      match rest with
      | '>' :: r => .sym "=>" :: tokenize r
      | _ => .sym "=" :: tokenize rest
    else if ch = '-' then
      match rest with
      | '>' :: r => .sym "→" :: tokenize r
      | _ => .sym "-" :: tokenize rest
    else if isIdChar ch then
      .id (String.ofList (cs.takeWhile isIdChar)) :: tokenize (cs.dropWhile isIdChar)
    else .sym (String.singleton ch) :: tokenize rest

abbrev P (α : Type) := List Tok → Except String (α × List Tok)

def expect (s : String) : List Tok → Except String (List Tok)
  | .sym t :: r => if t = s then .ok r else .error s!"{s} が要る"
  | _ => .error s!"{s} が要る"

mutual
  /-- 項。`(x : A) → B`、`{x : A} → B`、`fun …`、`A → B`、適用 -/
  partial def parseTerm : P Syn := fun ts =>
    match ts with
    | .sym "(" :: .id x :: .sym ":" :: r => do
      let (a, r1) ← parseTerm r
      let r2 ← expect ")" r1
      let r3 ← expect "→" r2
      let (b, r4) ← parseTerm r3
      pure (.pi x false a b, r4)
    | .sym "{" :: .id x :: .sym ":" :: r => do
      let (a, r1) ← parseTerm r
      let r2 ← expect "}" r1
      let r3 ← expect "→" r2
      let (b, r4) ← parseTerm r3
      pure (.pi x true a b, r4)
    | _ => do
      let (f, r) ← parseApp ts
      match r with
      | .sym "→" :: r2 =>
        let (b, r3) ← parseTerm r2
        pure (.pi "_" false f b, r3)
      | _ => pure (f, r)

  /-- `fun (x : A) (y : B) => t` の束縛の並び -/
  partial def parseFun : P Syn := fun ts =>
    match ts with
    | .sym "(" :: .id x :: .sym ":" :: r => do
      let (a, r1) ← parseTerm r
      let r2 ← expect ")" r1
      let (b, r3) ← parseFun r2
      pure (.lam x a b, r3)
    | .sym "=>" :: r => parseTerm r
    | _ => .error "fun の束縛が要る"

  partial def parseAtom (ts : List Tok) : Except String (Option (Syn × List Tok)) :=
    match ts with
    | .id "Prop" :: r => .ok (some (.prop, r))
    | .id "Type" :: r => .ok (some (.type, r))
    | .id "_" :: r => .ok (some (.hole, r))
    | .id "fun" :: r => do let (t, r1) ← parseFun r; pure (some (t, r1))
    | .id "by" :: _ => .ok none
    | .id x :: r => .ok (some (.ident x, r))
    | .sym "@" :: .id x :: r => .ok (some (.explicit x, r))
    | .sym "(" :: r => do
      let (t, r1) ← parseTerm r
      let r2 ← expect ")" r1
      pure (some (t, r2))
    | _ => .ok none

  partial def parseAppRest (f : Syn) : P Syn := fun ts => do
    match ← parseAtom ts with
    | some (x, r) => parseAppRest (.app f x) r
    | none => pure (f, ts)

  partial def parseApp : P Syn := fun ts => do
    match ← parseAtom ts with
    | some (f, r) => parseAppRest f r
    | none => .error "項が要る"
end

def parseAll (ts : List Tok) : Except String Syn := do
  let (t, r) ← parseTerm ts
  if r.isEmpty then pure t else .error "項の後に余りがある"

partial def splitSemi (ts : List Tok) : List (List Tok) :=
  match ts.span (· ≠ .sym ";") with
  | (a, []) => [a]
  | (a, _ :: r) => a :: splitSemi r

def parseTac : List Tok → Except String Tac
  | [.id "intro", .id x] => .ok (.intro x)
  | .id "exact" :: r => .exact <$> parseAll r
  | .id "apply" :: r => .apply <$> parseAll r
  | _ => .error "知らないタクティク"

def parseDecl (s : String) : Except String SDecl := do
  match tokenize s.toList with
  | .id kw :: .id name :: .sym ":" :: r =>
    let kind ← match kw with
      | "def" => pure Kind.defn
      | "theorem" => pure Kind.thm
      | "axiom" => pure Kind.ax
      | _ => throw s!"知らない宣言 {kw}"
    let (ty, r1) ← parseTerm r
    match r1 with
    | [] => pure ⟨kind, name, ty, .none⟩
    | .sym ":=" :: .id "by" :: r2 => pure ⟨kind, name, ty, .tactics (← (splitSemi r2).mapM parseTac)⟩
    | .sym ":=" :: r2 => pure ⟨kind, name, ty, .term (← parseAll r2)⟩
    | _ => throw "宣言の形がおかしい"
  | _ => throw "宣言の形がおかしい"

/-! ## 16. エラボレータの変異 -/

inductive EMutant where
  | correct
  | nameOffByOne     -- 名前を 1 つずれた変数に直す
  | skipImplicit     -- 暗黙の引数を入れない
  | exactNoCheck     -- exact が型を確かめずにゴールを埋める
  | unifyAlwaysTrue  -- 穴の無い 2 つの項の単一化を、比べずに成功にする
  | introNoExtend    -- intro が文脈に変数を足さない
  deriving DecidableEq, Repr

open EMutant

/-! ## 17. 穴（メタ変数）と状態

穴はカーネルの項の中では `?3` のような名前の定数で表す。カーネルはこの名前を知らないので、
穴が残ったまま渡すと「知らない名前」で拒む。 -/

structure MVarDecl where
  ctx : List (String × Term)   -- 穴のある場所の文脈（名前と型。内側が先頭）
  type : Term
  val : Option Term

structure St where
  env : Env
  implicits : List (String × Nat)   -- 宣言ごとの、先頭の暗黙の引数の数
  mvars : List (Nat × MVarDecl)
  next : Nat

abbrev M := StateT St (Except String)
instance {α : Type} : Inhabited (M α) := ⟨fun _ => .error "inhabited"⟩

def liftE {α : Type} : Except String α → M α
  | .ok a => pure a
  | .error e => throw e

def mvTerm (k : Nat) : Term := .const ("?" ++ toString k) 0

def isMVar : Term → Option Nat
  | .const n _ => if n.startsWith "?" then (String.ofList (n.toList.drop 1)).toNat? else none
  | _ => none

def hasMVar : Term → Bool
  | .const n _ => n.startsWith "?"
  | .var _ => false
  | .sort _ => false
  | .pi a b => hasMVar a || hasMVar b
  | .lam a b => hasMVar a || hasMVar b
  | .app a b => hasMVar a || hasMVar b

def newMVar (ctx : List (String × Term)) (ty : Term) : M Nat := do
  let st ← get
  set { st with mvars := (st.next, ⟨ctx, ty, none⟩) :: st.mvars, next := st.next + 1 }
  pure st.next

def getMVar (k : Nat) : M MVarDecl := do
  match (← get).mvars.lookup k with
  | some d => pure d
  | none => throw "知らない穴"

def assign (k : Nat) (v : Term) : M Unit :=
  modify fun st => { st with mvars := st.mvars.map fun (j, d) =>
    if j = k then (j, { d with val := some v }) else (j, d) }

/-- 埋まった穴を中身に置き換える -/
partial def instM (t : Term) : M Term := do
  match t with
  | .const _ _ =>
    match isMVar t with
    | some k =>
      match (← getMVar k).val with
      | some v => instM v
      | none => pure t
    | none => pure t
  | .pi a b => return .pi (← instM a) (← instM b)
  | .lam a b => return .lam (← instM a) (← instM b)
  | .app f x => return .app (← instM f) (← instM x)
  | _ => pure t

def whnfE (t : Term) : M Term := do
  let t ← instM t
  pure (whnf (← get).env fuel t)

/-! ## 18. 単一化

2 つの項を同じにするよう、穴を埋める。片方が埋まっていない穴なら、もう片方を入れる。
穴が無くなったら、カーネルの isDefEq に任せる。 -/

partial def unify (m : EMutant) (ctx : List Term) (s t : Term) : M Bool := do
  let s ← instM s
  let t ← instM t
  if s = t then return true
  match isMVar s, isMVar t with
  | some k, _ => assign k t; return true
  | _, some k => assign k s; return true
  | none, none =>
    if !hasMVar s && !hasMVar t then
      return (m = unifyAlwaysTrue || isDefEq correct (← get).env fuel ctx s t)
    let env := (← get).env
    match whnf env fuel s, whnf env fuel t with
    | .pi a b, .pi a' b' => return (← unify m ctx a a') && (← unify m (a :: ctx) b b')
    | .lam a b, .lam a' b' => return (← unify m ctx a a') && (← unify m (a :: ctx) b b')
    | .app f x, .app f' x' => return (← unify m ctx f f') && (← unify m ctx x x')
    | .sort u, .sort v => return u = v
    | .const a u, .const b v => return a = b && u = v
    | .var i, .var j => return i = j
    | _, _ => return false

/-! ## 19. エラボレータ: 構文の木からカーネルの項と型を作る -/

def sortOf (ty : Term) : M Nat := do
  match ← whnfE ty with
  | .sort u => pure u
  | _ => throw "型でないもの"

/-- 暗黙の引数の数だけ穴を作って適用する -/
partial def insertImplicits (ctx : List (String × Term)) (t ty : Term) : Nat → M (Term × Term)
  | 0 => pure (t, ty)
  | n + 1 => do
    match ← whnfE ty with
    | .pi a b =>
      let k ← newMVar ctx a
      insertImplicits ctx (.app t (mvTerm k)) (inst b (mvTerm k)) n
    | _ => throw "暗黙の引数が多すぎる"

def globalType (n : String) : M Term := do
  liftE (inferOnly correct (← get).env fuel [] (.const n 0))

partial def elabTerm (m : EMutant) (ctx : List (String × Term)) (s : Syn) (expected : Option Term) :
    M (Term × Term) := do
  match s with
  | .ident "_" | .hole =>
    match expected with
    | some ty => let k ← newMVar ctx ty; pure (mvTerm k, ty)
    | none => throw "穴の型が分からない"
  | .ident x =>
    match ctx.findIdx? (fun p => decide (p.1 = x)) with
    | some i =>
      let j := if m = nameOffByOne then i + 1 else i
      match ctx[j]? with
      | some (_, ty) => pure (.var j, shift (j + 1) 0 ty)
      | none => throw s!"{x} の位置がおかしい"
    | none =>
      let ty ← globalType x
      let imps := (← get).implicits
      let n := if m = skipImplicit then 0 else (imps.lookup x).getD 0
      insertImplicits ctx (.const x 0) ty n
  | .explicit x => do let ty ← globalType x; pure (.const x 0, ty)
  | .prop => pure (.sort 0, .sort 1)
  | .type => pure (.sort 1, .sort 2)
  | .pi x _ a b =>
    let (a', ta) ← elabTerm m ctx a none
    let u ← sortOf ta
    let (b', tb) ← elabTerm m ((x, a') :: ctx) b none
    let v ← sortOf tb
    pure (.pi a' b', .sort (imax u v))
  | .lam x a b =>
    let (a', ta) ← elabTerm m ctx a none
    let _ ← sortOf ta
    let (b', tb) ← elabTerm m ((x, a') :: ctx) b none
    pure (.lam a' b', .pi a' tb)
  | .app f x =>
    let (f', tf) ← elabTerm m ctx f none
    match ← whnfE tf with
    | .pi a b =>
      let (x', tx) ← elabTerm m ctx x (some a)
      if !(← unify m (ctx.map (·.2)) a tx) then throw "引数の型が合わない"
      pure (.app f' x', inst b x')
    | _ => throw "関数でないものに適用した"

partial def elabCheck (m : EMutant) (ctx : List (String × Term)) (s : Syn) (expected : Term) : M Term := do
  let (t, ty) ← elabTerm m ctx s (some expected)
  if !(← unify m (ctx.map (·.2)) ty expected) then throw "型が合わない"
  pure t

/-! ## 20. タクティク

ゴールは埋めるべき穴。intro は λ を作って中に新しいゴールを置く。exact は項で埋める。
apply は関数の結果の型をゴールに合わせ、足りない引数を新しいゴールにする。 -/

partial def applyLoop (m : EMutant) (g : Nat) (d : MVarDecl) (f tf : Term) : Nat → M (List Nat)
  | 0 => throw "apply できない"
  | n + 1 => do
    let st ← get
    if ← unify m (d.ctx.map (·.2)) tf d.type then
      assign g f
      pure []
    else
      set st
      match ← whnfE tf with
      | .pi a b =>
        let k ← newMVar d.ctx a
        let rest ← applyLoop m g d (.app f (mvTerm k)) (inst b (mvTerm k)) n
        pure (k :: rest)
      | _ => throw "apply できない"

partial def runTacs (m : EMutant) (goals : List Nat) : List Tac → M Unit
  | [] => if goals.isEmpty then pure () else throw "ゴールが残っている"
  | tac :: rest => do
    match goals with
    | [] => throw "ゴールが無い"
    | g :: gs =>
      let d ← getMVar g
      match tac with
      | .intro x =>
        match ← whnfE d.type with
        | .pi a b =>
          let ctx' := if m = introNoExtend then d.ctx else (x, a) :: d.ctx
          let g' ← newMVar ctx' b
          assign g (.lam a (mvTerm g'))
          runTacs m (g' :: gs) rest
        | _ => throw "intro できない"
      | .exact s =>
        let t ← if m = exactNoCheck then (·.1) <$> elabTerm m d.ctx s none
                else elabCheck m d.ctx s d.type
        assign g t
        runTacs m gs rest
      | .apply s =>
        let (f, tf) ← elabTerm m d.ctx s none
        let ks ← applyLoop m g d f tf 10
        let open_ ← ks.filterM fun k => do return (← getMVar k).val.isNone
        runTacs m (open_ ++ gs) rest

/-! ## 21. 宣言をエラボレートして、カーネルに渡す -/

def implicitPrefix : Syn → Nat
  | .pi _ true _ b => implicitPrefix b + 1
  | _ => 0

/-- kernel が false なら、エラボレータの結果をカーネルに検査させずに環境に入れる（比べるため） -/
partial def elabDecl (m : EMutant) (kernel : Bool) (d : SDecl) : M Unit := do
  let (ty, tty) ← elabTerm m [] d.type none
  let _ ← sortOf tty
  let v? ← match d.body with
    | .none => pure none
    | .term s => some <$> elabCheck m [] s ty
    | .tactics ts => do
      let g ← newMVar [] ty
      runTacs m [g] ts
      pure (some (mvTerm g))
  let ty ← instM ty
  let v? ← match v? with
    | some v => some <$> instM v
    | none => pure none
  if hasMVar ty || (match v? with | some v => hasMVar v | none => false) then
    throw "穴が埋まらない"
  let decl : Decl := ⟨d.name, d.kind, ty, v?⟩
  let st ← get
  let env' ← if kernel then liftE (addDecl correct st.env decl) else pure (decl :: st.env)
  set { st with env := env', implicits := (d.name, implicitPrefix d.type) :: st.implicits }

def runSurface (m : EMutant) (kernel : Bool) (src : List String) : Except String St := do
  let env ← runProgram correct prelude
  let act : M Unit := src.forM fun line => do
    let d ← liftE (parseDecl line)
    elabDecl m kernel d
  let (_, st) ← act.run ⟨env, [], [], 0⟩
  pure st

/-! ## 22. テスト（表面の言語で書く） -/

def positives : List (String × List String) :=
  [ ("暗黙の引数",
      [ "def id : {A : Type} → A → A := fun (A : Type) (x : A) => x"
      , "theorem id_zero : LEq Nat (id zero) zero := fun (P : Nat → Prop) (h : P zero) => h" ])
  , ("穴を単一化で埋める",
      [ "theorem refl : (A : Type) → (a : A) → LEq A a a := fun (A : Type) (a : A) (P : A → Prop) (h : P a) => h"
      , "theorem r0 : LEq Nat zero zero := refl _ zero" ])
  , ("intro と exact",
      [ "theorem refl2 : (a : Nat) → LEq Nat a a := by intro a; intro P; intro h; exact h" ])
  , ("apply",
      [ "theorem mp : (P : Prop) → (Q : Prop) → (P → Q) → P → Q := by intro P; intro Q; intro f; intro p; apply f; exact p" ])
  , ("2 + 2 = 4 を計算で",
      [ "theorem t : LEq Nat (add (succ (succ zero)) (succ (succ zero))) (succ (succ (succ (succ zero)))) := fun (P : Nat → Prop) (h : P (add (succ (succ zero)) (succ (succ zero)))) => h" ])
  ]

/-- 偽の主張。どれも受け付けてはいけない -/
def negatives : List (String × List String) :=
  [ ("命題を証明の代わりに", [ "theorem bad1 : (P : Prop) → P := by intro P; exact P" ])
  , ("0 = 1", [ "theorem bad2 : LEq Nat zero (succ zero) := fun (P : Nat → Prop) (h : P zero) => h" ])
  , ("取り違えた仮定", [ "theorem bad3 : (P : Prop) → (Q : Prop) → P → Q := by intro P; intro Q; intro p; exact p" ])
  , ("穴のままの証明", [ "theorem bad4 : FalseP := _" ])
  ]

def accepted (m : EMutant) (kernel : Bool) (src : List String) : Bool :=
  match runSurface m kernel src with
  | .ok _ => true
  | .error _ => false

def posFailures (m : EMutant) (kernel : Bool) : List String :=
  positives.filterMap fun (n, src) => if accepted m kernel src then none else some n

def negFailures (m : EMutant) (kernel : Bool) : List String :=
  negatives.filterMap fun (n, src) => if accepted m kernel src then some n else none

def allMutants : List EMutant :=
  [correct, nameOffByOne, skipImplicit, exactNoCheck, unifyAlwaysTrue, introNoExtend]

def showList (l : List String) : String :=
  if l.isEmpty then "-" else ", ".intercalate l

#eval do
  for m in allMutants do
    IO.println s!"{repr m}"
    IO.println s!"  カーネルあり: 合格させるテストで落ちた: {showList (posFailures m true)}"
    IO.println s!"  カーネルあり: 落とさせるテストで通った: {showList (negFailures m true)}"
    IO.println s!"  カーネルなし: 落とさせるテストで通った: {showList (negFailures m false)}"

/-- エラボレータが作ったカーネルの項を見る（型か値か） -/
def showDecl (src : List String) (n : String) (value : Bool) : String :=
  match runSurface correct true src with
  | .ok st => match st.env.get? n with
    | some d => if value then s!"{repr d.value}" else s!"{repr d.type}"
    | none => "無い"
  | .error e => e

-- `LEq Nat (id zero) zero` の型。id に暗黙の引数 Nat が入っている
#eval IO.println (showDecl (positives.getD 0 ("", [])).2 "id_zero" false)
-- タクティクで作った mp の証明の項
#eval IO.println (showDecl (positives.getD 3 ("", [])).2 "mp" true)

end MiniLean.Surface
