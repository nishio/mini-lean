/-
Lean のサブセットを自作する、の step11: カーネルの細部（2026-12-09）。
実行: lean Details.lean（リポジトリの根で）
  読む書き出しは prelude.ndjson。作り方:
  leanexport Init.Prelude > prelude.ndjson （Lean 4.36.0 の toolchain に入っている）
Python 版: details.py
解説: https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step11_%E3%82%AB%E3%83%BC%E3%83%8D%E3%83%AB%E3%81%AE%E7%B4%B0%E9%83%A8

step10（Indices.lean）からの違い
  - 項に 4 つの形を足した: let（letE）、構造体の射影（proj）、数の値（natLit）、文字列の値（strLit）
  - let は中身に値を入れて計算する。射影は、構成子の形の値からフィールドを取り出す。命題から命題でないフィールドは射影できない
  - 数の値は Nat.succ を重ねた値と同じとみなし、Nat.add などは多倍長整数で計算する。文字列の値は String.ofList の形とみなす
  - 等しさに、関数の η（λ x, f x と f）と構造体の η（c ps p.1 … p.k と p）を足した
  - 変異は step11 の 5 つに入れ替えた（step10 の変異の切り替えは外した）
読み込みはファイルを読む（IO）ので、結果を decide で定理にはしていない。
-/
import Lean.Data.Json

open Lean (Json)

namespace MiniLean.Details

/-! ## 1. 宇宙の式・項・宣言・環境 -/

inductive Level where
  | zero
  | succ (a : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (n : String)
  deriving DecidableEq, Repr, Inhabited

inductive Term where
  | var (i : Nat)
  | sort (u : Level)                  -- Sort u。Sort 0 が Prop、Sort (u+1) が Type u
  | pi (a b : Term)
  | lam (a b : Term)
  | app (f x : Term)
  | const (n : String) (us : List Level)  -- 当てはめる宇宙の並び
  | letE (t v b : Term)               -- let (x : t) := v; b
  | proj (I : String) (idx : Nat) (s : Term)  -- 構造体 I の idx 番目のフィールドを s から取り出す
  | natLit (n : Nat)                  -- 自然数の値（Nat.succ を重ねない形）
  | strLit (s : String)               -- 文字列の値
  deriving DecidableEq, Repr, Inhabited

inductive Kind where
  | defn | thm | ax
  | ind (ctors : List String) (np ni : Nat)  -- 帰納型。構成子の名前を順に、型の引数の数、添字の数
  | ctor (ind : String) (idx : Nat)  -- 構成子。何番目か
  | recur (ind : String) (large k : Bool)  -- 再帰子。large なら動機の宇宙を宇宙変数として持つ。k なら K のような簡約をする
  deriving DecidableEq, Repr

structure Decl where
  name : String
  kind : Kind
  type : Term
  value : Option Term
  lparams : List String := []        -- 宇宙変数の名前
  deriving Repr

/-- inductive 宣言の入力: 名前、宇宙変数、型の引数の数、添字の数、型（Π 型の引数… 添字…, Sort univ）、構成子の名前と型 -/
structure IndDecl where
  name : String
  lparams : List String
  np : Nat
  ni : Nat
  type : Term
  ctors : List (String × Term)
  deriving Repr

inductive Item where
  | decl (d : Decl)
  | ind (i : IndDecl)
  deriving Repr

abbrev Env := List Decl

def Env.get? (env : Env) (n : String) : Option Decl := env.find? (fun d => decide (d.name = n))

/-! ## 2. わざと壊す場所（変異） -/

inductive Mutant where
  | correct
  | letNoValueCheck  -- let の値の型を確かめない
  | noEta            -- 関数の η（λ x, f x と f が等しい）を入れない
  | noStructEta      -- 構造体の η を入れない（等しさでも ι 簡約でも）
  | natLitOffByOne   -- 数の値 n を Nat.succ n とほどく（1 つずれる）
  | projFromProp     -- 命題の構造体から、命題でないフィールドも射影できるとする
  deriving DecidableEq, Repr

open Mutant

def Mutant.name : Mutant → String
  | .correct => "correct"
  | .letNoValueCheck => "letNoValueCheck"
  | .noEta => "noEta"
  | .noStructEta => "noStructEta"
  | .natLitOffByOne => "natLitOffByOne"
  | .projFromProp => "projFromProp"

/-! ## 3. 宇宙の式を比べる

宇宙変数は 0 以上の数。宇宙変数ごとに「0 のとき」と「1 以上のとき」に分け、1 以上のときは
u を succ u' に置き換える（u' は 0 以上）。分けた後は、どの部分も「いつも 0」か「いつも 1 以上」の
どちらかに決まるので、imax u v は v がいつも 0 なら 0、そうでなければ max u v と計算できる。
計算した式は「max (定数 k、u + k、v + k …)」の形（nf）になり、大小は項ごとに比べられる。 -/

def paramsOf : Level → List String
  | .zero => []
  | .succ a => paramsOf a
  | .max a b | .imax a b =>
    let pa := paramsOf a
    pa ++ (paramsOf b).filter (fun p => !pa.contains p)
  | .param n => [n]

def substL (sub : List (String × Level)) : Level → Level
  | .zero => .zero
  | .succ a => .succ (substL sub a)
  | .max a b => .max (substL sub a) (substL sub b)
  | .imax a b => .imax (substL sub a) (substL sub b)
  | .param n => (sub.lookup n).getD (.param n)

def alwaysZero (s : List (Option String × Nat)) : Bool :=
  s.all fun (p, k) => p.isNone && k == 0

/-- max の項の並び。(none, k) は定数 k、(some u, k) は u + k -/
def nf : Level → List (Option String × Nat)
  | .zero => [(none, 0)]
  | .succ a => (nf a).map fun (p, k) => (p, k + 1)
  | .max a b => nf a ++ nf b
  | .imax a b =>
    let nb := nf b
    if alwaysZero nb then [(none, 0)] else nf a ++ nb
  | .param n => [(some n, 0)]

def leqNF (s t : List (Option String × Nat)) : Bool :=
  s.all fun (p, k) =>
    match p with
    | none => t.any fun (_, k2) => k2 ≥ k
    | some q => t.any fun (p2, k2) => p2 == some q && k2 ≥ k

/-- 宇宙変数ごとに 0 か 1 以上かを決めた、全部の場合 -/
def cases (_m : Mutant) (ps : List String) : List (List (String × Level)) :=
  ps.foldr (fun p acc =>
    acc.flatMap fun c => [(p, Level.zero) :: c, (p, .succ (.param p)) :: c]) [[]]

def leqL (m : Mutant) (a b : Level) : Bool :=
  (cases m (paramsOf (.max a b))).all fun c => leqNF (nf (substL c a)) (nf (substL c b))

def eqL (m : Mutant) (a b : Level) : Bool := leqL m a b && leqL m b a
def isZero (m : Mutant) (l : Level) : Bool := leqL m l .zero
def isNotZero (m : Mutant) (l : Level) : Bool := leqL m (.succ .zero) l

/-! ## 4. 番号のずらしと代入、宇宙の当てはめ -/

def shift (d : Int) (c : Nat) : Term → Term
  | .var i => if i < c then .var i else .var (Int.toNat (i + d))
  | .sort u => .sort u
  | .pi a b => .pi (shift d c a) (shift d (c + 1) b)
  | .lam a b => .lam (shift d c a) (shift d (c + 1) b)
  | .app f x => .app (shift d c f) (shift d c x)
  | .const n us => .const n us
  | .letE t v b => .letE (shift d c t) (shift d c v) (shift d (c + 1) b)
  | .proj I k s => .proj I k (shift d c s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

def subst (j : Nat) (s : Term) : Term → Term
  | .var i => if i = j then s else .var i
  | .sort u => .sort u
  | .pi a b => .pi (subst j s a) (subst (j + 1) (shift 1 0 s) b)
  | .lam a b => .lam (subst j s a) (subst (j + 1) (shift 1 0 s) b)
  | .app f x => .app (subst j s f) (subst j s x)
  | .const n us => .const n us
  | .letE t v b => .letE (subst j s t) (subst j s v) (subst (j + 1) (shift 1 0 s) b)
  | .proj I k x => .proj I k (subst j s x)
  | .natLit n => .natLit n
  | .strLit str => .strLit str

def instUnivWith (sub : List (String × Level)) : Term → Term
  | .var i => .var i
  | .sort u => .sort (substL sub u)
  | .const n vs => .const n (vs.map (substL sub))
  | .pi a b => .pi (instUnivWith sub a) (instUnivWith sub b)
  | .lam a b => .lam (instUnivWith sub a) (instUnivWith sub b)
  | .app f x => .app (instUnivWith sub f) (instUnivWith sub x)
  | .letE t v b => .letE (instUnivWith sub t) (instUnivWith sub v) (instUnivWith sub b)
  | .proj I k s => .proj I k (instUnivWith sub s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

/-- 宇宙変数 ps に宇宙の式 us を当てはめる -/
def instUniv (ps : List String) (us : List Level) (t : Term) : Term :=
  if ps.isEmpty then t else instUnivWith (ps.zip us) t

def addNew (out : List String) (ps : List String) : List String :=
  ps.foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) out

/-- 項に出てくる宇宙変数を集める（宣言していない宇宙変数を見つけるため） -/
def univParamsOf : Term → List String → List String
  | .sort u, out => addNew out (paramsOf u)
  | .const _ vs, out => vs.foldl (fun acc v => addNew acc (paramsOf v)) out
  | .pi a b, out => univParamsOf b (univParamsOf a out)
  | .lam a b, out => univParamsOf b (univParamsOf a out)
  | .app f x, out => univParamsOf x (univParamsOf f out)
  | .letE t v b, out => univParamsOf b (univParamsOf v (univParamsOf t out))
  | .proj _ _ s, out => univParamsOf s out
  | _, out => out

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
  | .letE t v b => mentions n t || mentions n v || mentions n b
  | .proj I _ s => I == n || mentions n s
  | .natLit _ => false
  | .strLit _ => false

def isConst (n : String) : Term → Bool
  | .const m _ => decide (m = n)
  | _ => false

/-! ## 5. 構成子の引数の分類と、厳密正値性

構成子の引数の型は次のどれか。
  - plain: 帰納型を含まない
  - direct: 帰納型そのもの（`cons : α → List α → List α` の 2 つめの引数 `List α`）
  - func: `Π (x1 : B1) … (xn : Bn), I …` で、B に帰納型を含まない（無限に枝分かれする木）
  - bad: それ以外で帰納型を含む（`(Bad → Empty) → Bad` の引数）。厳密正値性を破る
step9 から、帰納型は型の引数を受け取った形（`List α`）で出てくる。頭が I で、引数に I を含まなければよい。
型の引数がそのまま当たっているか（`List Nat` になっていないか）は、宣言を足すときに別に調べる（uniformAt）。 -/

inductive ArgKind where
  | plain | direct | func (n : Nat) | bad
  deriving DecidableEq, Repr

def classify (I : String) (a : Term) : ArgKind :=
  if !mentions I a then .plain
  else
    let (bs, r) := unpi a
    let (h, xs) := spine r
    if isConst I h && xs.all (fun x => !mentions I x) && bs.all (fun b => !mentions I b) then
      if bs.isEmpty then .direct else .func bs.length
    else .bad

/-- 型の引数 p_0 … p_{np-1} を、その内側に depth 個の束縛がある所から指す番号 -/
def paramVars (np depth : Nat) : List Term :=
  (List.range np).map fun j => .var (depth + np - 1 - j)

/-- a の中の帰納型 I が、型の引数をそのまま当てた形 `I p_0 … p_{np-1} …` で出ているか（後ろの添字は何でもよい） -/
def uniformAt (I : String) (np depth : Nat) (a : Term) : Bool :=
  let (bs, r) := unpi a
  let (h, xs) := spine r
  if !isConst I h then true else xs.take np == paramVars np (depth + bs.length)

/-! ## 6. 再帰子の型を作る

型の引数 ps（np 個）と添字 is（ni 個）を持つ帰納型の再帰子（Lean と同じ並び）:
`I.rec.{w, us} : Π (ps…), Π (motive : Π (is…), I ps is → Sort w), minor_0 → … → minor_{n-1} →
                  Π (is…), Π (t : I ps is), motive is t`
動機は添字も受け取る。構成子 `c : Π (ps…), Π (a1 : A1) … (ak : Ak), I ps e1 … e_ni` の場合（minor）は
`Π (a1 : A1) … (ak : Ak), Π (帰納法の仮定 …), motive e1 … e_ni (c ps a1 … ak)`。
帰納法の仮定は、再帰するフィールド a : I ps e'（関数の形なら Π bs, I ps e'）について `motive e' a`。 -/

/-- 外側の Π を n 個はがした中身（はがした束縛は、中身の 0 … n-1 番として残る） -/
def stripPis : Nat → Term → Term
  | 0, t => t
  | n + 1, .pi _ b => stripPis n b
  | _, t => t

/-- Lean は再帰子を作るとき、型の引数とフィールドの型の外側にある印を外す。`outParam T`・`semiOutParam T` は T に、
既定値つきの引数の印 `optParam T d`・`autoParam T s` も T にする
（step9 で型の引数の 29 個、step11 でフィールドの `optParam`（Lean.SourceInfo・Lean.ParserDescr）を確かめた） -/
def annotationArity : String → Option Nat
  | "outParam" => some 1
  | "semiOutParam" => some 1
  | "optParam" => some 2
  | "autoParam" => some 2
  | _ => none

def stripAnnotation : Term → Term
  | .app (.const n us) x => if annotationArity n == some 1 then stripAnnotation x else .app (.const n us) x
  | .app (.app (.const n us) x) y =>
    if annotationArity n == some 2 then stripAnnotation x else .app (.app (.const n us) x) y
  | t => t

/-- i 番目の構成子の場合の型。fields は構成子の型から型の引数の Π をはがしたもの。
外側に（型の引数、）motive、前の場合 i 個が束縛されている -/
def minorType (_m : Mutant) (I c : String) (fields : Term) (i : Nat) (indUs : List Level) (np : Nat) : Term :=
  let (args, res) := unpi fields
  let args := args.map stripAnnotation
  let k := args.length
  let resIdx := (spine res).2.drop np   -- 構成子の結果の添字 e1 … e_ni（k 個のフィールドの内側）
  -- 再帰する引数の位置
  let recs := (List.range k).filter fun p =>
    match args[p]? with
    | some a => match classify I a with | .direct => true | .func _ => true | _ => false
    | none => false
  let R := recs.length
  -- 帰納法の仮定の型（r 個目。k 個の引数と r 個の仮定の内側で書く）
  let ihType (r p : Nat) : Term :=
    let a := match args[p]? with | some a => a | none => .sort .zero
    let (bs, ar) := unpi (shift (Int.ofNat (k - p + r)) 0 a)
    let n := bs.length
    let idx := (spine ar).2.drop np
    piAll bs (ap (.var (i + k + r + n)) (idx ++ [ap (.var (k - 1 - p + r + n)) (vars n)]))
  let ihs := (List.range R).map fun r => ihType r (recs.getD r 0)
  let ps := paramVars np (k + R + i + 1)
  let idx := resIdx.map (shift (Int.ofNat R) 0)
  let result := ap (.var (i + k + R)) (idx ++ [ap (.const c indUs) (ps ++ (vars (k + R)).take k)])
  piAll args (piAll ihs result)

def ctorsOf (env : Env) (I : String) : List String :=
  match env.get? I with
  | some d => match d.kind with | .ind cs _ _ => cs | _ => []
  | none => []

def numParams (env : Env) (I : String) : Nat :=
  match env.get? I with
  | some d => match d.kind with | .ind _ np _ => np | _ => 0
  | none => 0

def numIndices (env : Env) (I : String) : Nat :=
  match env.get? I with
  | some d => match d.kind with | .ind _ _ ni => ni | _ => 0
  | none => 0

/-- 構成子の型に、帰納型の宇宙を当てはめたもの -/
def ctorType (env : Env) (c : String) (indUs : List Level) : Term :=
  match env.get? c with
  | some d => instUniv d.lparams indUs d.type
  | none => .sort .zero

def isLarge (env : Env) (I : String) : Bool :=
  match env.get? (I ++ ".rec") with
  | some d => match d.kind with | .recur _ large _ => large | _ => false
  | none => false

def isK (env : Env) (I : String) : Bool :=
  match env.get? (I ++ ".rec") with
  | some d => match d.kind with | .recur _ _ k => k | _ => false
  | none => false

/-- 再帰子が受け取る宇宙の数 -/
def recArity (env : Env) (I : String) : Nat :=
  let n := match env.get? I with | some d => d.lparams.length | none => 0
  if isLarge env I then n + 1 else n

/-- 再帰子に当てはめた宇宙を、動機の宇宙と帰納型の宇宙に分ける -/
def recLevels (env : Env) (I : String) (us : List Level) : Level × List Level :=
  if isLarge env I then (us.headD .zero, us.drop 1) else (.zero, us)

def recType (m : Mutant) (env : Env) (I : String) (us : List Level) : Term :=
  let (w, indUs) := recLevels env I us
  let np := numParams env I
  let ni := numIndices env I
  let allBs := match env.get? I with
    | some d => (unpi (instUniv d.lparams indUs d.type)).1
    | none => []
  let pts := (allBs.take np).map stripAnnotation
  let its := (allBs.drop np).take ni      -- 添字の型（型の引数と、前の添字の内側）
  let cs := ctorsOf env I
  let n := cs.length
  let minors := (List.range n).map fun i =>
    let c := cs.getD i ""
    let fields := shift (Int.ofNat (1 + i)) 0 (stripPis np (ctorType env c indUs))
    minorType m I c fields i indUs np
  let motive := piAll its (.pi (ap (.const I indUs) (paramVars np ni ++ vars ni)) (.sort w))
  let its2 := (List.range its.length).map fun j => shift (Int.ofNat (1 + n)) j (its.getD j (.sort .zero))
  let major := piAll its2 (.pi (ap (.const I indUs) (paramVars np (1 + n + ni) ++ vars ni))
    (ap (.var (n + ni + 1)) (vars (ni + 1))))
  piAll pts (.pi motive (piAll minors major))

/-! ## 7. ι 簡約

`I.rec ps motive minor_0 … minor_{n-1} is (c_i ps' a1 … ak)` を
`minor_i a1 … ak (帰納法の仮定 …)` に置き換える。構成子の型の引数 ps' は読み飛ばす。
帰納法の仮定は、再帰子を同じ ps で、フィールドの添字 e' を渡してもう一度呼んだもの。
K のような簡約（toCtorWhenK、8 節）は、値が構成子の形でないときに、値を構成子に置き換える。 -/

/-- 構成子の i 番目の引数の型に、実際の引数 a_0 … a_{i-1} を入れる -/
def instArgs (t : Term) (as : List Term) : Term :=
  (List.range as.length).reverse.foldl (fun t j => inst t (shift (Int.ofNat j) 0 (as.getD j (.sort .zero)))) t

def iotaStep (_m : Mutant) (env : Env) (I : String) (us : List Level) (args : List Term) (major : Term) :
    Option Term :=
  let cs := ctorsOf env I
  let n := cs.length
  let np := numParams env I
  let ps := args.take np
  let motive := args.getD np (.sort .zero)
  let minors := (args.drop (np + 1)).take n
  let indUs := (recLevels env I us).2
  match spine major with
  | (.const c _, cargs) =>
    match env.get? c with
    | some d =>
      match d.kind with
      | .ctor I' i =>
        if decide (I' = I) then
          let (atys, _) := unpi (ctorType env c indUs)
          if cargs.length = atys.length then
            let minor := minors.getD i (.sort .zero)
            let recApp (shiftBy : Nat) (idx : List Term) (x : Term) : Term :=
              ap (.const (I ++ ".rec") us) ((ps ++ motive :: minors).map (shift (Int.ofNat shiftBy) 0) ++ idx ++ [x])
            let ihs := ((List.range atys.length).drop np).filterMap fun p =>
              let a := atys.getD p (.sort .zero)
              let x := cargs.getD p (.sort .zero)
              match classify I a with
              | .direct =>
                let idx := (spine (instArgs a (cargs.take p))).2.drop np
                some (recApp 0 idx x)
              | .func _ =>
                let (bs, ar) := unpi (instArgs a (cargs.take p))
                let k := bs.length
                let idx := (spine ar).2.drop np
                some (lamAll bs (recApp k idx (ap (shift (Int.ofNat k) 0 x) (vars k))))
              | _ => none
            some (ap minor (cargs.drop np ++ ihs))
          else none
        else none
      | _ => none
    | none => none
  | _ => none

/-! ## 8. 数の値と文字列の値、計算・型だけを求める・等しさ

数の値 `natLit n` は Nat.succ を n 回重ねた値と同じものとして扱う。必要なときだけ 1 段ほどく（natLitToCtor）。
カーネルは、足し算などの決まった関数を数の値どうしに当てると、定義を展開せずに多倍長整数で計算する（reduceNat）。
文字列の値 `strLit s` は、文字の並びから文字列を作る `String.ofList [c1, c2, …]` と同じものとして扱う。
K のような簡約（step10）と同じく、計算・型だけを求める関数・等しさが互いを呼び合うので、partial def のまとまりにした。 -/

def recInfo (env : Env) : Term → Option (String × List Level)
  | .const n us =>
    match env.get? n with
    | some d => match d.kind with | .recur I _ _ => some (I, us) | _ => none
    | none => none
  | _ => none

/-- 定数の型に宇宙を当てはめたもの。宇宙の数は確かめない -/
def constType (m : Mutant) (env : Env) (n : String) (us : List Level) : Except String Term :=
  match env.get? n with
  | some d =>
    match d.kind with
    | .recur I _ _ => .ok (recType m env I us)
    | _ => .ok (instUniv d.lparams us d.type)
  | none => .error s!"知らない名前 {n}"

def arity (env : Env) (n : String) : Nat :=
  match env.get? n with
  | some d => match d.kind with | .recur I _ _ => recArity env I | _ => d.lparams.length
  | none => 0

def eqLs (m : Mutant) : List Level → List Level → Bool
  | [], [] => true
  | u :: us, v :: vs => eqL m u v && eqLs m us vs
  | _, _ => false

def natBinop : String → Option (Nat → Nat → Nat)
  | "Nat.add" => some (· + ·)
  | "Nat.sub" => some (· - ·)
  | "Nat.mul" => some (· * ·)
  | "Nat.div" => some (· / ·)
  | "Nat.mod" => some (· % ·)
  | "Nat.gcd" => some Nat.gcd
  | "Nat.land" => some (· &&& ·)
  | "Nat.lor" => some (· ||| ·)
  | "Nat.xor" => some (· ^^^ ·)
  | "Nat.shiftLeft" => some (· <<< ·)
  | "Nat.shiftRight" => some (· >>> ·)
  | "Nat.pow" => some (· ^ ·)
  | _ => none

def natPred : String → Option (Nat → Nat → Bool)
  | "Nat.beq" => some (· == ·)
  | "Nat.ble" => some (· ≤ ·)
  | _ => none

/-- 数の値を 1 段ほどく: 0 は Nat.zero、n + 1 は Nat.succ n -/
def natLitToCtor (m : Mutant) (n : Nat) : Term :=
  if n = 0 then .const "Nat.zero" []
  else .app (.const "Nat.succ" []) (.natLit (if m = natLitOffByOne then n else n - 1))

/-- 文字列の値を String.ofList [Char.ofNat c1, …] にする -/
def strLitToCtor (s : String) : Term :=
  let char := Term.const "Char" []
  let lst := s.toList.foldr (fun ch acc =>
    ap (.const "List.cons" [.zero]) [char, .app (.const "Char.ofNat" []) (.natLit ch.toNat), acc])
    (.app (.const "List.nil" [.zero]) char)
  .app (.const "String.ofList" []) lst

def natValue : Term → Option Nat
  | .natLit n => some n
  | .const "Nat.zero" _ => some 0
  | _ => none

/-- 構成子が 1 つで添字の無い帰納型（構造体）か -/
def structLike (env : Env) (I : String) : Bool :=
  match env.get? I with
  | some d => match d.kind with | .ind cs _ ni => cs.length == 1 && ni == 0 | _ => false
  | none => false

def isCtorOf (env : Env) (I c : String) : Bool := (ctorsOf env I).contains c

mutual

/-- Nat.add などを数の値どうしに当てたもの（と、数の値に当てた Nat.succ）を、定義を展開せずに計算する -/
partial def reduceNat (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (t : Term) : Option Term :=
  match spine t with
  | (.const "Nat.succ" _, [x]) => (natValue (whnf m env fuel ctx x)).map fun a => .natLit (a + 1)
  | (.const n _, [x, y]) =>
    if (natBinop n).isNone && (natPred n).isNone then none
    else
      match natValue (whnf m env fuel ctx x), natValue (whnf m env fuel ctx y) with
      | some a, some b =>
        if n == "Nat.pow" && b > 2 ^ 24 then none
        else match natPred n with
          | some p => some (.const (if p a b then "Bool.true" else "Bool.false") [])
          | none => (natBinop n).map fun op => .natLit (op a b)
      | _, _ => none
  | _ => none

partial def whnf (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (t : Term) : Term :=
  match fuel, t with
  | 0, t => t
  | fuel + 1, .app f x =>
    match reduceNat m env fuel ctx t with
    | some r => r
    | none =>
      match whnf m env fuel ctx f with
      | .lam _ b => whnf m env fuel ctx (inst b x)
      | f' =>
        let t' := Term.app f' x
        let (h, args) := spine t'
        match recInfo env h with
        | some (I, us) =>
          if args.length = numParams env I + (ctorsOf env I).length + numIndices env I + 2 then
            let major := match whnf m env fuel ctx x with
              | .natLit n => natLitToCtor m n
              | .strLit s => whnf m env fuel ctx (strLitToCtor s)
              | e => e
            let r := match iotaStep m env I us args major with
              | some r => some r
              | none =>
                let majorK := toCtorWhenK m env fuel ctx I major
                match iotaStep m env I us args majorK with
                | some r => some r
                | none => iotaStep m env I us args (toCtorWhenStruct m env fuel ctx I majorK)
            match r with
            | some r => whnf m env fuel ctx r
            | none => t'
          else t'
        | none => t'
  | fuel + 1, .letE _ v b => whnf m env fuel ctx (inst b v)
  | fuel + 1, .proj I k s =>
    let s2 := match whnf m env fuel ctx s with
      | .strLit str => whnf m env fuel ctx (strLitToCtor str)
      | e => e
    let np := numParams env I
    match spine s2 with
    | (.const c _, args) =>
      if isCtorOf env I c && np + k < args.length then whnf m env fuel ctx (args.getD (np + k) (.sort .zero))
      else .proj I k s
    | _ => .proj I k s
  | fuel + 1, .const n us =>
    match env.get? n with
    | some d =>
      match d.kind, d.value with
      | .defn, some v => whnf m env fuel ctx (instUniv d.lparams us v)
      | _, _ => .const n us
    | none => .const n us
  | _ + 1, t => t

/-- K のような簡約: 値 major の型が I ps is で、それが構成子 c ps の型と等しければ、c ps を返す -/
partial def toCtorWhenK (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (I : String) (major : Term) : Term :=
  if !isK env I then major
  else
    match inferOnly m env fuel ctx major with
    | .error _ => major
    | .ok ty0 =>
      let ty := whnf m env fuel ctx ty0
      let np := numParams env I
      match spine ty with
      | (.const n hus, xs) =>
        if n != I || xs.length != np + numIndices env I then major
        else
          let cand := ap (.const ((ctorsOf env I).headD "") hus) (xs.take np)
          match inferOnly m env fuel ctx cand with
          | .error _ => major
          | .ok cty => if isDefEq m env fuel ctx ty cty then cand else major
      | _ => major

/-- 構造体の η を ι 簡約に使う: 値 major の型が構造体 I ps なら、major を c ps major.1 … major.k とみなす。
命題の構造体には使わない -/
partial def toCtorWhenStruct (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (I : String) (major : Term) : Term :=
  if m = noStructEta || !structLike env I then major
  else
    match inferOnly m env fuel ctx major with
    | .error _ => major
    | .ok ty0 =>
      match spine (whnf m env fuel ctx ty0) with
      | (.const n hus, xs) =>
        if n != I || xs.length != numParams env I then major
        else
          let isProp := match env.get? I with
            | some d => match (unpi (instUniv d.lparams hus d.type)).2 with | .sort u => isZero m u | _ => false
            | none => false
          if isProp then major
          else
            let c := (ctorsOf env I).headD ""
            let k := (unpi (ctorType env c hus)).1.length - numParams env I
            ap (.const c hus) (xs ++ (List.range k).map fun j => .proj I j major)
      | _ => major

partial def asSortW (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (t : Term) : Except String Level :=
  match whnf m env fuel ctx t with
  | .sort u => .ok u
  | _ => .error "型でないもの"

/-- s : ts のとき、構造体 I の k 番目のフィールドの型。前のフィールドは射影で置き換える -/
partial def projType (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (I : String) (k : Nat)
    (s ts : Term) (check : Bool) : Except String Term := do
  let ty := whnf m env fuel ctx ts
  let (h, xs) := spine ty
  let np := numParams env I
  let hus ← match h with
    | .const n hus => if n == I && structLike env I && xs.length == np then pure hus
                      else throw s!"{I} の射影を、{I} でないものに当てた"
    | _ => throw s!"{I} の射影を、{I} でないものに当てた"
  let mut cty := ctorType env ((ctorsOf env I).headD "") hus
  for p in xs do
    match whnf m env fuel ctx cty with
    | .pi _ b => cty := inst b p
    | _ => throw "構成子の型の形がおかしい"
  for j in List.range k do
    match whnf m env fuel ctx cty with
    | .pi _ b => cty := inst b (.proj I j s)
    | _ => throw s!"{I} の射影の番号が大きすぎる"
  let fieldTy ← match whnf m env fuel ctx cty with
    | .pi a _ => pure a
    | _ => throw s!"{I} の射影の番号が大きすぎる"
  if check && m ≠ projFromProp then
    match env.get? I with
    | some d =>
      match (unpi (instUniv d.lparams hus d.type)).2 with
      | .sort u =>
        if isZero m u then
          let sf := whnf m env fuel ctx (← inferOnly m env fuel ctx fieldTy)
          let ok := match sf with | .sort v => isZero m v | _ => false
          if !ok then throw s!"命題 {I} から、命題でないフィールドを射影した"
      | _ => pure ()
    | none => pure ()
  return fieldTy

partial def inferOnly (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (t : Term) : Except String Term :=
  match t with
  | .var i =>
    match ctx[i]? with
    | some t => .ok (shift (i + 1) 0 t)
    | none => .error "束縛されていない変数"
  | .sort u => .ok (.sort (.succ u))
  | .pi a b => do
    let u ← asSortW m env fuel ctx (← inferOnly m env fuel ctx a)
    let v ← asSortW m env fuel (a :: ctx) (← inferOnly m env fuel (a :: ctx) b)
    pure (.sort (.imax u v))
  | .lam a b => do
    let tb ← inferOnly m env fuel (a :: ctx) b
    pure (.pi a tb)
  | .app f x => do
    let tf ← inferOnly m env fuel ctx f
    match whnf m env fuel ctx tf with
    | .pi _ b => pure (inst b x)
    | _ => throw "関数でないものに適用した"
  | .const n us => constType m env n us
  | .letE _ v b => inferOnly m env fuel ctx (inst b v)
  | .proj I k s => do projType m env fuel ctx I k s (← inferOnly m env fuel ctx s) false
  | .natLit _ => .ok (.const "Nat" [])
  | .strLit _ => .ok (.const "String" [])

/-- t が証明なら（型の型が Prop なら）、その型を返す -/
partial def proofType (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (t : Term) : Option Term :=
  match inferOnly m env fuel ctx t with
  | .ok ty =>
    match inferOnly m env fuel ctx ty with
    | .ok s => match whnf m env fuel ctx s with
      | .sort u => if isZero m u then some ty else none
      | _ => none
    | .error _ => none
  | .error _ => none

partial def isDefEq (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (s t : Term) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if s = t then true
    else
      let irrel : Bool :=
        match proofType m env fuel ctx s, proofType m env fuel ctx t with
        | some ts, some tt => isDefEq m env fuel ctx ts tt
        | _, _ => false
      if irrel then true
      else
        let s2 := whnf m env fuel ctx s
        let t2 := whnf m env fuel ctx t
        let direct : Option Bool :=
          match s2, t2 with
          | .var i, .var j => if i = j then some true else none
          | .sort u, .sort v => some (eqL m u v)
          | .const a us, .const b vs => if a = b && eqLs m us vs then some true else none
          | .pi a b, .pi a' b' => some (isDefEq m env fuel ctx a a' && isDefEq m env fuel (a :: ctx) b b')
          | .lam a b, .lam a' b' => some (isDefEq m env fuel ctx a a' && isDefEq m env fuel (a :: ctx) b b')
          | .app f x, .app f' x' =>
            if isDefEq m env fuel ctx f f' && isDefEq m env fuel ctx x x' then some true else none
          | .proj I k x, .proj I' k' y =>
            if I = I' && k = k' && isDefEq m env fuel ctx x y then some true else none
          | .natLit a, .natLit b => some (a = b)
          | .strLit a, .strLit b => some (a = b)
          | _, _ => none
        match direct with
        | some r => r
        | none => defEqFallback m env fuel ctx s2 t2 || defEqFallback m env fuel ctx t2 s2

/-- 形がそろわないときに試す: 数と文字列の値をほどく、関数の η、構造体の η -/
partial def defEqFallback (m : Mutant) (env : Env) (f : Nat) (ctx : List Term) (s t : Term) : Bool :=
  match s, t with
  | .natLit n, t => match t with
    | .natLit _ => false
    | _ => isDefEq m env f ctx (natLitToCtor m n) t
  | .strLit str, t => match t with
    | .strLit _ => false
    | _ => isDefEq m env f ctx (strLitToCtor str) t
  | .lam a b, t =>
    -- 関数の η: λ x, b と t は、b と t x が等しければ等しい
    match t with
    | .lam _ _ => false
    | _ => if m ≠ noEta then isDefEq m env f (a :: ctx) b (.app (shift 1 0 t) (.var 0)) else structEta m env f ctx s t
  | s, t => structEta m env f ctx s t

/-- 構造体の η: c ps a1 … ak と t は、各 aj と「t の j 番目の射影」が等しければ等しい -/
partial def structEta (m : Mutant) (env : Env) (f : Nat) (ctx : List Term) (s t : Term) : Bool :=
  if m = noStructEta then false
  else
    match spine s with
    | (.const c _, args) =>
      match env.get? c with
      | some d =>
        match d.kind with
        | .ctor I _ =>
          if !structLike env I then false
          else
            let np := numParams env I
            match inferOnly m env f ctx t with
            | .error _ => false
            | .ok tt0 =>
              match spine (whnf m env f ctx tt0) with
              | (.const n _, _) =>
                if n == I && args.length > np then
                  ((args.drop np).zip (List.range (args.length - np))).all fun (a, j) =>
                    isDefEq m env f ctx a (.proj I j t)
                else false
              | _ => false
        | _ => false
      | none => false
    | _ => false

end

/-- 型 actual の値を、型 expected の所に置けるか。Lean では等しいときだけ（累積しない） -/
def fits (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (actual expected : Term) : Bool :=
  isDefEq m env fuel ctx actual expected

/-! ## 11. どこへ除去できるか

入る宇宙がいつも 1 以上の帰納型は、どこへでも除去できる。0（Prop）になりうる帰納型は、
部分単一（構成子が無いか、構成子が 1 つで引数が全部証明）のときだけ、どこへでも除去できる。
Lean の再帰子では、これが「動機の宇宙を宇宙変数として持つか」に表れる。 -/

def argsAllProp (m : Mutant) (env : Env) (fuel : Nat) : List Term → List Term → Bool
  | _, [] => true
  | ctx, a :: rest =>
    (match inferOnly m env fuel ctx a with
     | .ok s => (match whnf m env fuel ctx s with | .sort u => isZero m u | _ => false)
     | .error _ => false)
    && argsAllProp m env fuel (a :: ctx) rest

def mentionsVar : Nat → Term → Bool
  | i, .var j => i == j
  | i, .pi a b => mentionsVar i a || mentionsVar (i + 1) b
  | i, .lam a b => mentionsVar i a || mentionsVar (i + 1) b
  | i, .app f x => mentionsVar i f || mentionsVar i x
  | i, .letE t v b => mentionsVar i t || mentionsVar i v || mentionsVar (i + 1) b
  | i, .proj _ _ s => mentionsVar i s
  | _, _ => false

/-- Prop に入りうる帰納型は、構成子が無いか、構成子が 1 つで、フィールドがどれも
証明か、結果の添字にそのまま出てくるときだけ、どこへでも除去できる -/
def largeElim (m : Mutant) (env : Env) (fuel : Nat) (i : IndDecl) (univ : Level) (pts : List Term) : Bool :=
  if isNotZero m univ then true
  else match i.ctors with
    | [] => true
    | [(_, cty)] =>
      let (bs, res) := unpi cty
      let fs := bs.drop i.np
      let k := fs.length
      let resIdx := (spine res).2.drop i.np
      let rec go (p : Nat) (ctx : List Term) : List Term → Bool
        | [] => true
        | a :: rest =>
          let inIdx := resIdx.contains (.var (k - 1 - p))
          (inIdx || argsAllProp m env fuel ctx [a]) && go (p + 1) (a :: ctx) rest
      go 0 pts.reverse fs
    | _ => false

/-! ## 12. 型検査 -/

partial def infer (m : Mutant) (env : Env) (fuel : Nat) : List Term → Term → Except String Term
  | ctx, .var i =>
    match ctx[i]? with
    | some t => .ok (shift (i + 1) 0 t)
    | none => .error "束縛されていない変数"
  | _, .sort u => .ok (.sort (.succ u))
  | ctx, .pi a b => do
    let u ← asSortW m env fuel ctx (← infer m env fuel ctx a)
    let v ← asSortW m env fuel (a :: ctx) (← infer m env fuel (a :: ctx) b)
    pure (.sort (.imax u v))
  | ctx, .lam a b => do
    let _ ← asSortW m env fuel ctx (← infer m env fuel ctx a)
    let tb ← infer m env fuel (a :: ctx) b
    pure (.pi a tb)
  | ctx, .app f x => do
    let tf ← infer m env fuel ctx f
    let tx ← infer m env fuel ctx x
    match whnf m env fuel ctx tf with
    | .pi a b =>
      if fits m env fuel ctx tx a then pure (inst b x)
      else throw "引数の型が合わない"
    | _ => throw "関数でないものに適用した"
  | _, .const n us =>
    if (env.get? n).isNone then .error s!"知らない名前 {n}"
    else if us.length ≠ arity env n then .error s!"{n} に当てはめた宇宙の数が合わない"
    else constType m env n us
  | ctx, .letE ty v b => do
    let _ ← asSortW m env fuel ctx (← infer m env fuel ctx ty)
    let tv ← infer m env fuel ctx v
    if m ≠ letNoValueCheck && !fits m env fuel ctx tv ty then throw "let の値の型が合わない"
    infer m env fuel ctx (inst b v)
  | ctx, .proj I k s => do projType m env fuel ctx I k s (← infer m env fuel ctx s) true
  | _, .natLit _ => .ok (.const "Nat" [])
  | _, .strLit _ => .ok (.const "String" [])

/-! ## 13. 宣言を足す -/

def fuel : Nat := 1000

def checkUnivParams (lparams : List String) (ts : List Term) (name : String) : Except String Unit :=
  let used := ts.foldl (fun acc t => univParamsOf t acc) []
  match used.find? (fun p => !lparams.contains p) with
  | some p => .error s!"{name} に宣言していない宇宙変数 {p} がある"
  | none => .ok ()

def addDecl (m : Mutant) (env : Env) (d : Decl) : Except String Env := do
  if (env.get? d.name).isSome then throw s!"{d.name} はもうある"
  checkUnivParams d.lparams (d.type :: d.value.toList) d.name
  let _ ← asSortW m env fuel [] (← infer m env fuel [] d.type)
  match d.kind, d.value with
  | .ax, none => pure ()
  | _, some v =>
    let tv ← infer m env fuel [] v
    if !fits m env fuel [] tv d.type then throw s!"{d.name} の値の型が合わない"
  | _, _ => throw "宣言の形がおかしい"
  pure (d :: env)

def addInd (m : Mutant) (env : Env) (i : IndDecl) : Except String Env := do
  let names := i.name :: (i.name ++ ".rec") :: i.ctors.map (·.1)
  for n in names do
    if (env.get? n).isSome then throw s!"{n} はもうある"
  checkUnivParams i.lparams (i.type :: i.ctors.map (·.2)) i.name
  let _ ← asSortW m env fuel [] (← infer m env fuel [] i.type)
  let (allBs, body) := unpi i.type
  if allBs.length ≠ i.np + i.ni then throw s!"{i.name} の型が、型の引数と添字の後で Sort になっていない"
  let pts := allBs.take i.np
  let univ ← match body with
    | .sort u => pure u
    | _ => throw s!"{i.name} の型が、型の引数と添字の後で Sort になっていない"
  let selfUs := i.lparams.map Level.param
  let indDecl : Decl := ⟨i.name, .ind (i.ctors.map (·.1)) i.np i.ni, i.type, none, i.lparams⟩
  let env1 := indDecl :: env
  for (c, cty) in i.ctors do
    let _ ← asSortW m env1 fuel [] (← infer m env1 fuel [] cty)
    let (bs, r) := unpi cty
    if bs.length < i.np then throw s!"{c} が型の引数を受け取らない"
    -- 型の引数の型が、帰納型の型の引数と同じか
    for j in List.range i.np do
      if bs[j]? != pts[j]? then throw s!"{c} の {j} 番目の型の引数が {i.name} と違う"
    let fields := bs.drop i.np
    let k := fields.length
    -- 結果が I ps e1 … e_ni（型の引数はそのまま、添字は I を含まない式）か
    let (h, xs) := spine r
    let okRes := match h with
      | .const n hus => n == i.name && hus == selfUs && xs.length == i.np + i.ni &&
          xs.take i.np == paramVars i.np k && !(xs.drop i.np).any (mentions i.name)
      | _ => false
    if !okRes then throw s!"{c} の結果が {i.name} に型の引数と添字を当てたものでない"
    let mut ctx := pts.reverse
    for (a, p) in fields.zip (List.range k) do
      if classify i.name a = .bad then
        throw s!"{c} の引数に {i.name} が正でない位置に出る"
      if !uniformAt i.name i.np p a then
        throw s!"{c} の引数で {i.name} の型の引数が変わっている"
      if !isZero m univ then
        let s ← asSortW m env1 fuel ctx (← infer m env1 fuel ctx a)
        if !leqL m s univ then throw s!"{c} の引数が {i.name} の宇宙に収まらない"
      ctx := a :: ctx
  let ctorDecls := (List.range i.ctors.length).map fun j =>
    let (c, cty) := i.ctors.getD j ("", .sort .zero)
    (⟨c, .ctor i.name j, cty, none, i.lparams⟩ : Decl)
  let large := largeElim m env1 fuel i univ pts
  -- K のような簡約をしてよい: Prop に入り、構成子が 1 つで、フィールドが無い
  let kk := isZero m univ && i.ctors.length == 1 &&
    (match i.ctors with | [(_, cty)] => (unpi cty).1.length == i.np | _ => false)
  let recDecl : Decl := ⟨i.name ++ ".rec", .recur i.name large kk, .sort .zero, none, []⟩
  pure (recDecl :: ctorDecls.reverse ++ env1)

def addItem (m : Mutant) (env : Env) : Item → Except String Env
  | .decl d => addDecl m env d
  | .ind i => addInd m env i

/-! ## 14. 書き出しを読む（step7 から。宇宙を式として読む） -/

/-- 落ちた理由。並びは、step12 で扱う順 -/
def reasons : List String :=
  ["入れ子", "相互", "商型", "opaque"]

/-- 項か、直せない理由 -/
abbrev Read := Except String Term

structure Tables where
  names : Std.HashMap Nat String := ({} : Std.HashMap Nat String).insert 0 ""
  levels : Std.HashMap Nat Level := ({} : Std.HashMap Nat Level).insert 0 .zero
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

def lookLevel (t : Tables) (i : Json) : Level := t.levels.getD (jnat i) .zero

def readLevel (t : Tables) (o : Json) : Level :=
  if jhas o "succ" then .succ (lookLevel t (jget o "succ"))
  else if jhas o "max" then
    let ab := jarr (jget o "max")
    .max (lookLevel t ab[0]!) (lookLevel t ab[1]!)
  else if jhas o "imax" then
    let ab := jarr (jget o "imax")
    .imax (lookLevel t ab[0]!) (lookLevel t ab[1]!)
  else if jhas o "param" then .param (t.names.getD (jnat (jget o "param")) "")
  else .zero

def lookExpr (t : Tables) (i : Json) : Read :=
  t.exprs.getD (jnat i) (.error "知らない式")

def readExpr (t : Tables) (o : Json) : Read :=
  if jhas o "bvar" then .ok (.var (jnat (jget o "bvar")))
  else if jhas o "sort" then .ok (.sort (lookLevel t (jget o "sort")))
  else if jhas o "const" then
    let v := jget o "const"
    .ok (.const (t.names.getD (jnat (jget v "name")) "") ((jarr (jget v "us")).toList.map (lookLevel t)))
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
  else if jhas o "letE" then do
    let v := jget o "letE"
    let ty ← lookExpr t (jget v "type")
    let val ← lookExpr t (jget v "value")
    let b ← lookExpr t (jget v "body")
    return .letE ty val b
  else if jhas o "proj" then do
    let v := jget o "proj"
    let s ← lookExpr t (jget v "struct")
    return .proj (t.names.getD (jnat (jget v "typeName")) "") (jnat (jget v "idx")) s
  else if jhas o "natVal" then .ok (.natLit (jstr (jget o "natVal")).toNat!)
  else if jhas o "strVal" then .ok (.strLit (jstr (jget o "strVal")))
  else .error "知らない式の形"

/-! ## 15. 依存の順に検査する（step7 と同じ。カーネルの変異を渡せるようにした） -/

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
  recChecks : Array (String × Bool) := #[]  -- 書き出しの再帰子と比べた結果（再帰子の名前、同じか）

/-- 項に出る定数を、前から順に（一度ずつ）集める -/
def constsOf : Term → Array String × Std.HashSet String → Array String × Std.HashSet String
  | .const n _, (out, seen) => if seen.contains n then (out, seen) else (out.push n, seen.insert n)
  | .pi a b, acc => constsOf b (constsOf a acc)
  | .lam a b, acc => constsOf b (constsOf a acc)
  | .app f x, acc => constsOf x (constsOf f acc)
  | .letE t v b, acc => constsOf b (constsOf v (constsOf t acc))
  | .proj I _ s, (out, seen) =>
    let acc := if seen.contains I then (out, seen) else (out.push I, seen.insert I)
    constsOf s acc
  | _, acc => acc

def firstReason (xs : List Read) : Option String :=
  xs.findSome? fun x => match x with | .error e => some e | .ok _ => none

def settle (m : Mutant) (st : State) (kind : String) (names : List String) (own : Option String)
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
        match addItem m st.env (mkItem ()) with
        | .ok env => (⟨kind, name, none, none, none, ""⟩, env)
        | .error e => (⟨kind, name, none, none, some "カーネル", e⟩, st.env)
  { st with env := env,
            status := names.foldl (fun m n => m.insert n res) st.status,
            results := st.results.push res }

def orSort (x : Read) : Term := x.toOption.getD (.sort .zero)

def passed (st : State) (n : String) : Bool :=
  match st.status.get? n with
  | some x => x.root.isNone
  | none => false

/-- 自分で作った再帰子の型を、書き出しの再帰子の型と比べる（一字一句同じか） -/
def compareRecs (m : Mutant) (st : State) (I : String) (recs : List Json) : State :=
  let t := st.tables
  recs.foldl (fun st r =>
    let us := (jarr (jget r "levelParams")).toList.map fun x => Level.param (t.names.getD (jnat x) "")
    let theirs := lookExpr t (jget r "type")
    let same := us.length == recArity st.env I &&
      (match theirs with | .ok th => recType m st.env I us == th | .error _ => false)
    { st with recChecks := st.recChecks.push (t.names.getD (jnat (jget r "name")) "", same) }) st

def readDecl (m : Mutant) (st : State) (o : Json) : State :=
  let t := st.tables
  let nm (j : Json) : String := t.names.getD (jnat j) ""
  let simple : List (String × String × Kind) :=
    [("def", "定義", .defn), ("thm", "定理", .thm), ("axiom", "公理", .ax)]
  match simple.find? (fun (key, _, _) => jhas o key) with
  | some (key, kind, k) =>
    let v := jget o key
    let name := nm (jget v "name")
    let ps := (jarr (jget v "levelParams")).toList.map nm
    let ty := lookExpr t (jget v "type")
    let val : Option Read := if jhas v "value" then some (lookExpr t (jget v "value")) else none
    let terms := match val with | some x => [ty, x] | none => [ty]
    settle m st kind [name] none terms fun _ => .decl ⟨name, k, orSort ty, val.map orSort, ps⟩
  | none =>
    if jhas o "opaque" then
      settle m st "opaque" [nm (jget (jget o "opaque") "name")] (some "opaque") [] fun _ => .ind ⟨"", [], 0, 0, .sort .zero, []⟩
    else if jhas o "quot" then
      settle m st "商型" [nm (jget (jget o "quot") "name")] (some "商型") [] fun _ => .ind ⟨"", [], 0, 0, .sort .zero, []⟩
    else if jhas o "inductive" then
      let v := jget o "inductive"
      let types := jarr (jget v "types")
      let ty0 := types[0]!
      let I := nm (jget ty0 "name")
      let names := (types.toList.map fun x => nm (jget x "name"))
        ++ ((jarr (jget v "ctors")).toList.map fun c => nm (jget c "name"))
        ++ ((jarr (jget v "recs")).toList.map fun x => nm (jget x "name"))
      let ps := (jarr (jget ty0 "levelParams")).toList.map nm
      let own : Option String :=
        if types.size > 1 then some "相互"
        else if jnat (jget ty0 "numNested") > 0 then some "入れ子"
        else none
      let ity := lookExpr t (jget ty0 "type")
      let ctors := (jarr (jget v "ctors")).toList.map fun c => (nm (jget c "name"), lookExpr t (jget c "type"))
      let terms := ity :: ctors.map (·.2)
      let st := settle m st "帰納型" names own terms fun _ =>
        .ind ⟨I, ps, jnat (jget ty0 "numParams"), jnat (jget ty0 "numIndices"), orSort ity, ctors.map fun (c, x) => (c, orSort x)⟩
      if passed st I then compareRecs m st I (jarr (jget v "recs")).toList else st
    else st

def readLine (m : Mutant) (st : State) (o : Json) : State :=
  let t := st.tables
  if jhas o "in" then
    { st with tables := { t with names := t.names.insert (jnat (jget o "in")) (readName t o) } }
  else if jhas o "il" then
    { st with tables := { t with levels := t.levels.insert (jnat (jget o "il")) (readLevel t o) } }
  else if jhas o "ie" then
    { st with tables := { t with exprs := t.exprs.insert (jnat (jget o "ie")) (readExpr t o) } }
  else if jhas o "meta" then st
  else readDecl m st o

def readExport (m : Mutant) (lines : Array String) : State :=
  lines.foldl (fun st l => match Json.parse l with
    | .ok o => readLine m st o
    | .error _ => st) {}

/-! ## 16. テストと、カーネルを壊した版 -/

def positives : List (String × String × List String) :=
  [ ("let・射影・数と文字列の値・η を使う定義と定理", "detail-fixtures/fx11.ndjson",
      ["letTwice", "letTwice_eq", "letUnused", "add_lit", "mul_big", "succ_lit", "pred", "pred_lit",
       "MyPair", "MyPair.snd", "proj_snd", "MyPair.fst", "pair_eta", "fun_eta", "hello", "MyBox", "MyBox.n", "unbox"])
  , ("step10 の添字のある帰納型", "index-fixtures/fx10.ndjson",
      ["MyEq", "myEq_symm", "myEq_subst", "myCast", "kNat", "k_red", "MyLe", "myLe_trans",
       "Vec", "vlen", "vlen_one", "Eq", "vlen_eq", "W5", "w5snd", "w5_eq",
       "MyEq.casesOn", "MyLe.casesOn", "Vec.casesOn"])
  , ("step9 の型の引数のある帰納型", "params-fixtures/fx9.ndjson",
      ["MyList", "len", "len_two", "MyProd", "myFst", "fst_eq", "MyTree", "leftmost", "leftmost_eq",
       "MyAnd", "and_left", "MyOr", "or_comm'", "MyList0", "Box1", "MyList.casesOn"])
  , ("step8 の宇宙変数を使う定義と定理", "univ-fixtures/fx8.ndjson",
      ["myid", "useId", "useIdProp", "constFn", "useConst", "allA", "MyType", "natIn",
       "MyPUnit", "fromUnit", "fromUnit_eq", "tt"])
  , ("step7 の自分で書いた定義と定理", "export-fixtures/fx.ndjson", ["Nat", "fst", "snd", "LEqN", "snd_eq"]) ]

def negatives : List (String × String × String) :=
  [ ("let の値の型が合わない", "detail-fixtures/fx11-letbad.ndjson", "letUnused")
  , ("命題の構造体から数を射影する", "detail-fixtures/fx11-propproj.ndjson", "MyBox.n")
  , ("step10: フィールドが添字にそのまま出ない命題からの除去", "index-fixtures/fx10-loose.ndjson", "w5snd")
  , ("step9: 型の引数を変えた再帰（MyList0 Nat）", "params-fixtures/fx9-nonuniform.ndjson", "MyList0")
  , ("step9: フィールドが入る宇宙より大きい", "params-fixtures/fx9-fieldlevel.ndjson", "Box1")
  , ("step8: 宇宙を 1 つ多く当てはめた", "univ-fixtures/fx8-arity.ndjson", "useId")
  , ("step8: Type を Type 2 の値にした", "univ-fixtures/fx8-cumul.ndjson", "tt")
  , ("step8: imax を max に書き換えた", "univ-fixtures/fx8-imax.ndjson", "allA")
  , ("step8: 宇宙変数の宣言を消した", "univ-fixtures/fx8-undecl.ndjson", "myid")
  , ("step7: snd の値を fst にすり替えた", "export-fixtures/fx-swap.ndjson", "snd_eq")
  , ("step7: Nat.succ を正でない型にした", "export-fixtures/fx-neg.ndjson", "Nat") ]

def showList (l : List String) : String :=
  if l.isEmpty then "-" else ", ".intercalate l

def describe (st : State) (n : String) : String :=
  let x := st.status.getD n default
  match x.root, x.own, x.dep with
  | none, _, _ => "通った"
  | _, some w, _ => s!"自分の形（{w}）で落ちた"
  | _, _, some d => s!"依存先 {d} が落ちた"
  | _, _, _ => s!"カーネルが拒んだ（{x.msg}）"

/-! ## 17. Init.Prelude を何割通せるか -/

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
  let diff := st.recChecks.toList.filter (!·.2)
  out := out ++ [s!"書き出しの再帰子と比べたもの {st.recChecks.size} 個のうち、同じだったもの {st.recChecks.size - diff.length} 個"]
  for (n, _) in diff do
    out := out ++ [s!"  違った: {n}"]
  return out

def main : IO Unit := do
  let base : System.FilePath := "experiments/mini-lean"
  let dir ← do
    if ← (base / "detail-fixtures").pathExists then pure base else pure "."
  let fixture (f : String) : IO (Array String) := IO.FS.lines (dir / f)
  let prelude ← IO.FS.lines (dir / "prelude.ndjson")
  for m in [Mutant.correct, .letNoValueCheck, .noEta, .noStructEta, .natLitOffByOne, .projFromProp] do
    IO.println m.name
    let mut posF : List String := []
    for (n, f, names) in positives do
      let st := readExport m (← fixture f)
      if !names.all (passed st) then posF := posF ++ [n]
    let st9 := readExport m (← fixture "detail-fixtures/fx11.ndjson")
    if !st9.recChecks.all (·.2) then posF := posF ++ ["再帰子の型が書き出しと同じ"]
    let mut negF : List String := []
    for (n, f, x) in negatives do
      if passed (readExport m (← fixture f)) x then negF := negF ++ [n]
    IO.println s!"  合格させるテストで落ちた: {showList posF}"
    IO.println s!"  落とさせるテストで通った: {showList negF}"
    if m = natLitOffByOne then
      -- 数の値をほどくたびに 1 ずつ増え、Nat.rec の計算が 0 に届かない。Init.Prelude では計算が終わらなかった
      IO.println "  Init.Prelude: 測らない（計算が終わらない）"
      continue
    let st := readExport m prelude
    let same := (st.recChecks.toList.filter (·.2)).length
    IO.println s!"  Init.Prelude で通った宣言: {(st.results.toList.filter (·.root.isNone)).length}、書き出しと同じ再帰子: {same}/{st.recChecks.size}"
  IO.println "観察"
  for (_, f, x) in negatives.take 2 do
    IO.println s!"  正しいカーネルで {f} の {x}: {describe (readExport .correct (← fixture f)) x}"
  IO.println s!"Init.Prelude（prelude.ndjson、{prelude.size} 行）を正しいカーネルで"
  for l in report (readExport .correct prelude) do
    IO.println l

#eval main

end MiniLean.Details
