/-
Lean のサブセットを自作する、の step4: 帰納型（2026-12-07）。
実行: lean Ind.lean
Python 版: ind.py
解説: https://scrapbox.io/etude-verification/mini-lean%C2%A74_%E5%B8%B0%E7%B4%8D%E5%9E%8B

step3 からの違い
  - `inductive` 宣言を受け付ける。構成子の型を検査する（宇宙・結果の型・厳密正値性）
  - 再帰子 `I.rec` の型を、構成子から自動で作る。動機（motive）の宇宙は `const` に付けた数で選ぶ
    （Lean の `Nat.rec.{u}` の u に当たる）
  - whnf が ι 簡約をする: 再帰子が構成子に当たったら、対応する場合（minor premise）に置き換える
まだ無いもの: 型の引数（List α の α）と添字（Eq の右辺）、相互帰納、Prop、宇宙変数
-/

namespace MiniLean.Ind

/-! ## 1. 項・宣言・環境 -/

inductive Term where
  | var (i : Nat)
  | sort (u : Nat)
  | pi (a b : Term)
  | lam (a b : Term)
  | app (f x : Term)
  | const (n : String) (u : Nat)   -- u は再帰子の動機の宇宙。ほかの定数では 0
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

/-- inductive 宣言の入力: 名前、入る宇宙 Type u、構成子の名前と型 -/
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
  | noPositivity     -- 厳密正値性を確かめない
  | noUnivCheck      -- 構成子の引数が帰納型の宇宙に収まるかを確かめない
  | noCodomainCheck  -- 構成子の結果が帰納型そのものかを確かめない
  | noIota           -- ι 簡約をしない
  | iotaWrongMinor   -- ι 簡約で、場合を逆の順に選ぶ
  | iotaNoIH         -- ι 簡約で、帰納法の仮定に再帰の結果ではなく引数そのものを渡す
  deriving DecidableEq, Repr

open Mutant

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

`I.rec.{w} : Π (motive : I → Type w), minor_0 → … → minor_{n-1} → Π (t : I), motive t`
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

def iotaStep (m : Mutant) (env : Env) (I : String) (w : Nat) (args : List Term) (major : Term) :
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
          let j := if m = iotaWrongMinor then n - 1 - i else i
          let minor := minors.getD j (.sort 0)
          let recApp (shiftBy : Nat) (x : Term) : Term :=
            ap (.const (I ++ ".rec") w) ((motive :: minors).map (shift (Int.ofNat shiftBy) 0) ++ [x])
          let ihs := (List.range atys.length).filterMap fun p =>
            let a := atys.getD p (.sort 0)
            let x := cargs.getD p (.sort 0)
            match classify I a with
            | .direct => some (if m = iotaNoIH then x else recApp 0 x)
            | .func _ =>
              if m = iotaNoIH then some x
              else
                let (bs, _) := unpi (instArgs a (cargs.take p))
                let k := bs.length
                some (lamAll bs (recApp k (ap (shift (Int.ofNat k) 0 x) (vars k))))
            | _ => none
          some (ap minor (cargs ++ ihs))
        else none
      else none
    | _ => none
  | _ => none

/-! ## 7. 計算と等しさ -/

def recInfo (env : Env) : Term → Option (String × Nat)
  | .const n w =>
    match env.get? n with
    | some ⟨_, .recur I, _, _⟩ => some (I, w)
    | _ => none
  | _ => none

def whnf (m : Mutant) (env : Env) : Nat → Term → Term
  | 0, t => t
  | fuel + 1, .app f x =>
    match whnf m env fuel f with
    | .lam _ b => whnf m env fuel (inst b x)
    | f' =>
      let t' := Term.app f' x
      if m = noIota then t'
      else
        let (h, args) := spine t'
        match recInfo env h with
        | some (I, w) =>
          if args.length = (ctorsOf env I).length + 2 then
            match iotaStep m env I w args (whnf m env fuel x) with
            | some r => whnf m env fuel r
            | none => t'
          else t'
        | none => t'
  | fuel + 1, .const n u =>
    match env.get? n with
    | some ⟨_, .defn, _, some v⟩ => whnf m env fuel v
    | _ => .const n u
  | _ + 1, t => t

def isDefEq (m : Mutant) (env : Env) : Nat → Term → Term → Bool
  | 0, _, _ => false
  | fuel + 1, s, t =>
    if s = t then true
    else
      match whnf m env fuel s, whnf m env fuel t with
      | .var i, .var j => i = j
      | .sort u, .sort v => u = v
      | .const a u, .const b v => a = b && u = v
      | .pi a b, .pi a' b' => isDefEq m env fuel a a' && isDefEq m env fuel b b'
      | .lam a b, .lam a' b' => isDefEq m env fuel a a' && isDefEq m env fuel b b'
      | .app f x, .app f' x' => isDefEq m env fuel f f' && isDefEq m env fuel x x'
      | _, _ => false

def asSort (m : Mutant) (env : Env) (fuel : Nat) (t : Term) : Except String Nat :=
  match whnf m env fuel t with
  | .sort u => .ok u
  | _ => .error "型でないもの"

/-! ## 8. 型検査 -/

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
  | _, .const n w =>
    match env.get? n with
    | some ⟨_, .recur I, _, _⟩ => .ok (recType env I w)
    | some d => .ok d.type
    | none => .error s!"知らない名前 {n}"

/-! ## 9. 宣言を足す -/

def fuel : Nat := 1000

def addDecl (m : Mutant) (env : Env) (d : Decl) : Except String Env := do
  if (env.get? d.name).isSome then throw s!"{d.name} はもうある"
  let _ ← asSort m env fuel (← infer m env fuel [] d.type)
  match d.kind, d.value with
  | .ax, none => pure ()
  | _, some v =>
    let tv ← infer m env fuel [] v
    if !isDefEq m env fuel tv d.type then throw s!"{d.name} の値の型が合わない"
  | _, _ => throw "宣言の形がおかしい"
  pure (d :: env)

/-- inductive 宣言を足す。帰納型を先に環境に入れてから、構成子の型を検査する -/
def addInd (m : Mutant) (env : Env) (i : IndDecl) : Except String Env := do
  let names := i.name :: (i.name ++ ".rec") :: i.ctors.map (·.1)
  for n in names do
    if (env.get? n).isSome then throw s!"{n} はもうある"
  let indDecl : Decl := ⟨i.name, .ind (i.ctors.map (·.1)), .sort i.univ, none⟩
  let env1 := indDecl :: env
  for (cname, cty) in i.ctors do
    let (args, r) := unpi cty
    if m ≠ noCodomainCheck && !isConst i.name r then
      throw s!"{cname} の結果が {i.name} でない"
    let u ← asSort m env1 fuel (← infer m env1 fuel [] cty)
    if m ≠ noUnivCheck && u ≠ i.univ then
      throw s!"{cname} の引数が Type {i.univ} に収まらない"
    if m ≠ noPositivity && args.any (fun a => classify i.name a = .bad) then
      throw s!"{cname} の引数に {i.name} が正でない位置に出る"
  let ctorDecls := (List.range i.ctors.length).map fun j =>
    let (cname, cty) := i.ctors.getD j ("", .sort 0)
    (⟨cname, .ctor i.name j, cty, none⟩ : Decl)
  let recDecl : Decl := ⟨i.name ++ ".rec", .recur i.name, .sort 0, none⟩
  pure (recDecl :: ctorDecls.reverse ++ env1)

def addItem (m : Mutant) (env : Env) : Item → Except String Env
  | .decl d => addDecl m env d
  | .ind i => addInd m env i

def runProgram (m : Mutant) (items : List Item) : Except String Env :=
  items.foldlM (addItem m) []

/-! ## 10. テストに使う宣言 -/

def T0 : Term := .sort 0
def T1 : Term := .sort 1
def arr (a b : Term) : Term := .pi a (shift 1 0 b)
def c (n : String) : Term := .const n 0
def N : Term := c "Nat"

def mkDef (n : String) (ty v : Term) : Item := .decl ⟨n, .defn, ty, some v⟩
def mkThm (n : String) (ty v : Term) : Item := .decl ⟨n, .thm, ty, some v⟩
def mkInd (n : String) (cs : List (String × Term)) : Item := .ind ⟨n, 0, cs⟩

def nat : Nat → Term
  | 0 => c "zero"
  | k + 1 => .app (c "succ") (nat k)

/-- 基本の宣言: Nat、Unit、Empty、ライプニッツの等しさ、足し算 -/
def prelude : List Item :=
  [ mkInd "Nat" [("zero", N), ("succ", arr N N)]
  , mkInd "Unit" [("star", c "Unit")]
  , mkInd "Empty" []
  -- LEq A a b := Π (P : A → Type 0), P a → P b
  , mkDef "LEq" (.pi T0 (arr (.var 0) (arr (.var 0) T1)))
      (.lam T0 (.lam (.var 0) (.lam (.var 1)
        (.pi (arr (.var 2) T0) (arr (.app (.var 0) (.var 2)) (.app (.var 0) (.var 1)))))))
  -- add m n := Nat.rec (fun _ => Nat) m (fun k ih => succ ih) n
  , mkDef "add" (arr N (arr N N))
      (.lam N (.lam N (ap (.const "Nat.rec" 0)
        [.lam N N, .var 1, .lam N (.lam N (.app (c "succ") (.var 0))), .var 0])))
  ]

def leq (a x y : Term) : Term := ap (c "LEq") [a, x, y]
/-- fun P h => h : 計算すると同じなら、これが LEq の証明になる -/
def byCompute (a x : Term) : Term := .lam (arr a T0) (.lam (.app (.var 0) x) (.var 0))

def positives : List (String × List Item) :=
  [ ("2 + 2 = 4 を計算で", prelude ++
      [ mkThm "two_add_two" (leq N (ap (c "add") [nat 2, nat 2]) (nat 4))
          (byCompute N (ap (c "add") [nat 2, nat 2])) ])
  -- IsZero n := Nat.rec.{1} (fun _ => Type 0) Unit (fun k ih => Empty) n 。動機が Type 0 を返す（強い除去）
  , ("0 ≠ 1 を強い除去で", prelude ++
      [ mkDef "IsZero" (arr N T0)
          (.lam N (ap (.const "Nat.rec" 1) [.lam N T0, c "Unit", .lam N (.lam T0 (c "Empty")), .var 0]))
      , mkThm "zero_ne_one" (arr (leq N (nat 0) (nat 1)) (c "Empty"))
          (.lam (leq N (nat 0) (nat 1)) (ap (.var 0) [c "IsZero", c "star"])) ])
  -- Π n, 0 + n = n を Nat.rec.{1} で（帰納法）
  , ("0 + n = n を帰納法で", prelude ++
      [ mkThm "zero_add" (.pi N (leq N (ap (c "add") [nat 0, .var 0]) (.var 0)))
          (.lam N (ap (.const "Nat.rec" 1)
            [ .lam N (leq N (ap (c "add") [nat 0, .var 0]) (.var 0))
            , byCompute N (nat 0)
            -- fun k ih P h => ih (fun x => P (succ x)) h
            , .lam N (.lam (leq N (ap (c "add") [nat 0, .var 0]) (.var 0))
                (.lam (arr N T0) (.lam (.app (.var 0) (.app (c "succ") (ap (c "add") [nat 0, .var 2])))
                  (ap (.var 2) [.lam N (.app (.var 2) (.app (c "succ") (.var 0))), .var 0]))))
            , .var 0 ])) ])
  , ("Bool の否定", prelude ++
      [ mkInd "Bool" [("tt", c "Bool"), ("ff", c "Bool")]
      , mkDef "not" (arr (c "Bool") (c "Bool"))
          (.lam (c "Bool") (ap (.const "Bool.rec" 0) [.lam (c "Bool") (c "Bool"), c "ff", c "tt", .var 0]))
      , mkThm "not_tt" (leq (c "Bool") (.app (c "not") (c "tt")) (c "ff"))
          (byCompute (c "Bool") (.app (c "not") (c "tt"))) ])
  -- Tree: leaf | node (Nat → Tree)。node の引数は Nat で枝分かれする関数（func）
  , ("無限に枝分かれする木", prelude ++
      [ mkInd "Tree" [("leaf", c "Tree"), ("node", arr (arr N (c "Tree")) (c "Tree"))]
      -- size t := Tree.rec (fun _ => Nat) 1 (fun f ih => ih 0) t
      , mkDef "size" (arr (c "Tree") N)
          (.lam (c "Tree") (ap (.const "Tree.rec" 0)
            [.lam (c "Tree") N, nat 1, .lam (arr N (c "Tree")) (.lam (arr N N) (.app (.var 0) (nat 0))), .var 0]))
      , mkThm "size_node" (leq N (.app (c "size") (.app (c "node") (.lam N (c "leaf")))) (nat 1))
          (byCompute N (.app (c "size") (.app (c "node") (.lam N (c "leaf"))))) ])
  ]

def negatives : List (String × List Item) :=
  -- Bad の構成子は Bad → Empty を取る。正でない位置に Bad がある。許すと Empty の要素が作れる
  [ ("正でない帰納型から矛盾", prelude ++
      [ mkInd "Bad" [("mk", arr (arr (c "Bad") (c "Empty")) (c "Bad"))]
      -- f b := Bad.rec (fun _ => Empty) (fun g => g (mk g)) b
      , mkDef "f" (arr (c "Bad") (c "Empty"))
          (.lam (c "Bad") (ap (.const "Bad.rec" 0)
            [.lam (c "Bad") (c "Empty"), .lam (arr (c "Bad") (c "Empty")) (.app (.var 0) (.app (c "mk") (.var 0))), .var 0]))
      , mkThm "boom" (c "Empty") (.app (c "f") (.app (c "mk") (c "f"))) ])
  , ("宇宙に収まらない構成子", prelude ++
      [ mkInd "Big" [("mk", arr T0 (c "Big"))] ])
  , ("結果が別の型の構成子", prelude ++
      [ mkInd "W" [("mk", N)] ])
  , ("2 + 2 = 5", prelude ++
      [ mkThm "wrong" (leq N (ap (c "add") [nat 2, nat 2]) (nat 5))
          (byCompute N (ap (c "add") [nat 2, nat 2])) ])
  -- 帰納法の仮定に、再帰の結果ではなく値そのものを渡す検査器は、add 2 2 を 2 と計算して、これを通す
  , ("2 + 2 = 2", prelude ++
      [ mkThm "wrong" (leq N (ap (c "add") [nat 2, nat 2]) (nat 2))
          (byCompute N (ap (c "add") [nat 2, nat 2])) ])
  -- 木の再帰で、leaf の場合を外の変数 y にする。枝ごとの仮定を作るとき、動機と場合の番号をずらさない検査器は、
  -- y を枝の番号と取り違えて、下の偽の定理を通す
  , ("枝の答えの取り違えから矛盾", prelude ++
      [ mkInd "Tree" [("leaf", c "Tree"), ("node", arr (arr N (c "Tree")) (c "Tree"))]
      -- depthFrom y t := Tree.rec (fun _ => Nat) y (fun f ih => succ (ih 0)) t
      , mkDef "depthFrom" (arr N (arr (c "Tree") N))
          (.lam N (.lam (c "Tree") (ap (.const "Tree.rec" 0)
            [.lam (c "Tree") N, .var 1,
             .lam (arr N (c "Tree")) (.lam (arr N N) (.app (c "succ") (.app (.var 0) (nat 0)))), .var 0])))
      , mkDef "IsZero" (arr N T0)
          (.lam N (ap (.const "Nat.rec" 1) [.lam N T0, c "Unit", .lam N (.lam T0 (c "Empty")), .var 0]))
      -- 偽の定理: どの z と y でも、depthFrom z (node (fun _ => leaf)) = succ y（計算すると succ z）
      , mkThm "depthFrom_any"
          (.pi N (.pi N (leq N (ap (c "depthFrom") [.var 1, .app (c "node") (.lam N (c "leaf"))]) (.app (c "succ") (.var 0)))))
          (.lam N (.lam N (byCompute N (ap (c "depthFrom") [.var 2, .app (c "node") (.lam N (c "leaf"))]))))
      -- z に 0、y に 1 を渡すと 1 = 2。P n := Nat.rec.{1} (fun _ => Type 0) Unit (fun k ih => IsZero k) n は
      -- P 1 が Unit、P 2 が Empty なので、star : P 1 から Empty の値ができる
      , mkThm "empty_noshift" (c "Empty")
          (ap (c "depthFrom_any") [nat 0, nat 1,
            .lam N (ap (.const "Nat.rec" 1) [.lam N T0, c "Unit", .lam N (.lam T0 (.app (c "IsZero") (.var 1))), .var 0]),
            c "star"]) ])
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
  [correct, noPositivity, noUnivCheck, noCodomainCheck, noIota, iotaWrongMinor, iotaNoIH]

def showList (l : List String) : String :=
  if l.isEmpty then "-" else ", ".intercalate l

/-- 生成した再帰子の型を見る -/
def showRec (I : String) (w : Nat) : String :=
  match runProgram correct prelude with
  | .ok env => s!"{repr (recType env I w)}"
  | .error e => e

#eval do
  for m in allMutants do
    IO.println s!"{repr m}"
    IO.println s!"  合格させるテストで落ちた: {showList (posFailures m)}"
    IO.println s!"  落とさせるテストで通った: {showList (negFailures m)}"

#eval IO.println (showRec "Nat" 0)

/-! ## 11. カーネルの decide で確かめる -/

theorem correct_passes : posFailures correct = [] ∧ negFailures correct = [] := by decide

-- 厳密正値性を外すと、公理なしで Empty の要素が作れてしまう
theorem noPositivity_breaks : negFailures noPositivity = ["正でない帰納型から矛盾"] := by decide

#print axioms correct_passes

end MiniLean.Ind
