/-
Lean のサブセットを自作する、の step12: Init.Prelude を通す（2026-12-09）。
実行: lean Finish.lean（リポジトリの根で）
  読む書き出しは prelude.ndjson。作り方:
  leanexport Init.Prelude > prelude.ndjson （Lean 4.36.0 の toolchain に入っている）
Python 版: finish.py
解説: https://scrapbox.io/etude-verification/mini-lean%C2%A712_Init.Prelude_%E3%82%92%E9%80%9A%E3%81%99

step11（Details.lean）からの違い
  - 商型: 組み込みの 4 つ（Quot・Quot.mk・Quot.lift・Quot.ind）を足し、Quot.lift f h (Quot.mk r a) を f a に、
    Quot.ind h (Quot.mk r a) を h a に計算する
  - opaque: 値の型は確かめるが、計算では展開しない定義
  - 相互の帰納型: いくつかの型をいっしょに定義する。再帰子は型の数だけ動機を受け取る
  - 入れ子の帰納型: List Rose のような所を補助の型に置き換えて相互の帰納型として検査し、再帰子の型を元の形に戻す
  - 変異は step12 の 5 つに入れ替えた（step11 の変異の切り替えは外した）
読み込みはファイルを読む（IO）ので、結果を decide で定理にはしていない。
-/
import Lean.Data.Json

open Lean (Json)

namespace MiniLean.Finish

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

/-- 入れ子の補助の型の元: 元の帰納型 J、J に当てた宇宙、型の引数の式（block の型の引数の内側で書く）、構成子の対応（J の構成子、補助の構成子） -/
structure AuxOf where
  J : String
  Jus : List Level
  asP : List Term
  cmap : List (String × String)
  deriving DecidableEq, Repr

inductive Kind where
  | defn | thm | ax
  | opq   -- opaque。値はあるが展開しない
  | quot (kind : String)  -- 商型の組み込み。kind は type・ctor・lift・ind（書き出しの quot の行の kind）
  /-- 帰納型。構成子の名前を順に、型の引数の数、添字の数、いっしょに定義する型の並び（block）、再帰子の名前。
  入れ子の補助の型なら auxOf -/
  | ind (ctors : List String) (np ni : Nat) (block : List String) (recName : String) (auxOf : Option AuxOf)
  /-- 構成子。何番目か。入れ子の帰納型の構成子なら、inner に入れ子を補助の型に置き換えた型（再帰子を作るときに使う）。
  フィールドの型を計算すると形が変わる構成子なら、reduced にフィールドの型を計算した形にした型（再帰するフィールドを決めるのに使う） -/
  | ctor (ind : String) (idx : Nat) (inner : Option Term) (reduced : Option Term)
  | recur (ind : String) (large k : Bool)  -- 再帰子。large なら動機の宇宙を宇宙変数として持つ。k なら K のような簡約をする
  deriving DecidableEq, Repr

structure Decl where
  name : String
  kind : Kind
  type : Term
  value : Option Term
  lparams : List String := []        -- 宇宙変数の名前
  deriving Repr

/-- いっしょに定義する型の 1 つ: 名前、添字の数、型（Π 型の引数… 添字…, Sort univ）、構成子の名前と型 -/
structure IndType where
  name : String
  ni : Nat
  type : Term
  ctors : List (String × Term)
  deriving Repr

/-- inductive 宣言の入力: 宇宙変数、型の引数の数（共通）、いっしょに定義する型の並び -/
structure IndDecl where
  lparams : List String
  np : Nat
  types : List IndType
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
  | quotNoReduce     -- Quot.lift・Quot.ind を計算しない
  | opaqueUnfold     -- opaque を、ふつうの定義のように展開する
  | mutualOwnOnly    -- 相互の帰納型で、自分の型だけを再帰と見る（ほかの型への再帰に帰納法の仮定を作らず、正値性も見ない）
  | nestedNoAux      -- 入れ子を補助の型に置き換えない
  | nestedNoUnNest   -- 入れ子の再帰子の型を、元の形（List Rose など）に戻さない
  deriving DecidableEq, Repr

open Mutant

def Mutant.name : Mutant → String
  | .correct => "correct"
  | .quotNoReduce => "quotNoReduce"
  | .opaqueUnfold => "opaqueUnfold"
  | .mutualOwnOnly => "mutualOwnOnly"
  | .nestedNoAux => "nestedNoAux"
  | .nestedNoUnNest => "nestedNoUnNest"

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

/-- t に i 番の変数が出てくるか（i は t の外側から数えた番号） -/
def mentionsVar : Nat → Term → Bool
  | i, .var j => i == j
  | i, .pi a b => mentionsVar i a || mentionsVar (i + 1) b
  | i, .lam a b => mentionsVar i a || mentionsVar (i + 1) b
  | i, .app f x => mentionsVar i f || mentionsVar i x
  | i, .letE t v b => mentionsVar i t || mentionsVar i v || mentionsVar (i + 1) b
  | i, .proj _ _ s => mentionsVar i s
  | _, _ => false

/-! ## 5. 構成子の引数の分類と、厳密正値性

構成子の引数の型は次のどれか。block は、いっしょに定義する帰納型の名前の並び（相互の帰納型、入れ子の補助の型を含む）。
  - plain: block の型を含まない
  - direct: block の k 番目の型そのもの（`cons : α → List α → List α` の 2 つめの引数 `List α`）
  - func: `Π (x1 : B1) … (xn : Bn), I_k …` で、B に block の型を含まない（無限に枝分かれする木）
  - bad: それ以外で block の型を含む。厳密正値性を破る -/

inductive ArgKind where
  | plain | direct | func (n : Nat) | bad
  deriving DecidableEq, Repr

def mentionsAny (names : List String) (t : Term) : Bool := names.any (mentions · t)

/-- 引数の型 a の分類と、再帰するなら block の何番目の型か -/
def classify (block : List String) (a : Term) : ArgKind × Nat :=
  if !mentionsAny block a then (.plain, 0)
  else
    let (bs, r) := unpi a
    let (h, xs) := spine r
    match h with
    | .const n _ =>
      if block.contains n && xs.all (fun x => !mentionsAny block x) && bs.all (fun b => !mentionsAny block b) then
        ((if bs.isEmpty then .direct else .func bs.length), block.idxOf n)
      else (.bad, 0)
    | _ => (.bad, 0)

def isRec : ArgKind → Bool
  | .direct => true
  | .func _ => true
  | _ => false

/-- 型の引数 p_0 … p_{np-1} を、その内側に depth 個の束縛がある所から指す番号 -/
def paramVars (np depth : Nat) : List Term :=
  (List.range np).map fun j => .var (depth + np - 1 - j)

/-- a の中の block の型が、型の引数をそのまま当てた形 `I p_0 … p_{np-1} …` で出ているか（後ろの添字は何でもよい） -/
def uniformAt (block : List String) (np depth : Nat) (a : Term) : Bool :=
  let (bs, r) := unpi a
  let (h, xs) := spine r
  let isB := match h with | .const n _ => block.contains n | _ => false
  if !isB then true else xs.take np == paramVars np (depth + bs.length)

/-! ## 6. 再帰子の型を作る

block の型 I_0 … I_{T-1}（型の引数 ps は共通、添字 is_j は型ごと）の、I_t の再帰子（Lean と同じ並び）:
`I_t.rec.{w, us} : Π (ps…), Π (motive_0 : Π (is_0…), I_0 ps is_0 → Sort w) … (motive_{T-1} : …),
                    minor_0 → … → minor_{N-1} → Π (is_t…), Π (x : I_t ps is_t), motive_t is_t x`
場合（minor）は block の全部の型の構成子の分を、型の順・構成子の順に並べる（N 個）。
構成子 c（I_j の構成子、全体で g 番目）の場合は
`Π (a1 : A1) … (ak : Ak), Π (帰納法の仮定 …), motive_j e1 … e_ni (c ps a1 … ak)`。
再帰するフィールド a : I_k ps e' の帰納法の仮定は `motive_k e' a`。
型が 1 つなら（T = 1）、step10 までの再帰子と同じ形になる。 -/

/-- t の外側の Π を n 個そのまま残し、中身を body にする（Π が n 個ないときは t のまま）。12.7 で足した -/
def keepPis : Nat → Term → Term → Term
  | 0, _, body => body
  | n + 1, .pi a b, body => .pi a (keepPis n b body)
  | _, t, _ => t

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

/-- block の j 番目の型の構成子 c（全体で g 番目）の場合の型。fields は構成子の型から型の引数の Π をはがしたもの。
rfields は、そのフィールドの型を計算した形（ctorType の reduced）。束縛に書く型は fields のまま、
再帰するフィールドと帰納法の仮定は rfields で決める。外側に（型の引数、）motive T 個、前の場合 g 個が束縛されている -/
def minorType (m : Mutant) (block : List String) (j : Nat) (c : String) (fields rfields : Term) (g : Nat)
    (indUs : List Level) (np : Nat) : Term :=
  let T := block.length
  let (args, res) := unpi fields
  let args := args.map stripAnnotation
  let rargs := (unpi rfields).1.map stripAnnotation
  let k := args.length
  let resIdx := (spine res).2.drop np   -- 構成子の結果の添字 e1 … e_ni（k 個のフィールドの内側）
  -- 再帰する引数の位置と、block の何番目の型か
  let recs := (List.range k).filterMap fun p =>
    let (kind, kk) := classify block (rargs.getD p (.sort .zero))
    if m = mutualOwnOnly && kk != j then none
    else if isRec kind then some (p, kk) else none
  let R := recs.length
  -- 帰納法の仮定の型（r 個目。k 個の引数と r 個の仮定の内側で書く）
  let ihType (r p kk : Nat) : Term :=
    let a := rargs.getD p (.sort .zero)
    let (bs, ar) := unpi (shift (Int.ofNat (k - p + r)) 0 a)
    let n := bs.length
    let idx := (spine ar).2.drop np
    piAll bs (ap (.var (g + (T - 1 - kk) + k + r + n)) (idx ++ [ap (.var (k - 1 - p + r + n)) (vars n)]))
  let ihs := (List.range R).map fun r => let (p, kk) := recs.getD r (0, 0); ihType r p kk
  let ps := paramVars np (k + R + g + T)
  let idx := resIdx.map (shift (Int.ofNat R) 0)
  let result := ap (.var (g + (T - 1 - j) + k + R)) (idx ++ [ap (.const c indUs) (ps ++ (vars (k + R)).take k)])
  piAll args (piAll ihs result)

structure IndInfo where
  ctors : List String
  np : Nat
  ni : Nat
  block : List String
  recName : String
  auxOf : Option AuxOf

def indKind (env : Env) (I : String) : Option IndInfo :=
  match env.get? I with
  | some d => match d.kind with
    | .ind cs np ni block rn aux => some ⟨cs, np, ni, block, rn, aux⟩
    | _ => none
  | none => none

def ctorsOf (env : Env) (I : String) : List String := ((indKind env I).map (·.ctors)).getD []
def numParams (env : Env) (I : String) : Nat := ((indKind env I).map (·.np)).getD 0
def numIndices (env : Env) (I : String) : Nat := ((indKind env I).map (·.ni)).getD 0
def blockOf (env : Env) (I : String) : List String := ((indKind env I).map (·.block)).getD [I]
def recNameOf (env : Env) (I : String) : String := ((indKind env I).map (·.recName)).getD (I ++ ".rec")

/-- 構成子の型に、帰納型の宇宙を当てはめたもの。入れ子の帰納型なら、補助の型に置き換えた型。
reduced なら、フィールドの型を計算した形（無ければ同じ型）。再帰するフィールドと帰納法の仮定は、この形で決める -/
def ctorType (env : Env) (c : String) (indUs : List Level) (reduced : Bool := false) : Term :=
  match env.get? c with
  | some d =>
    let ty := match d.kind with
      | .ctor _ _ inner red =>
        (match reduced, red, inner with
         | true, some r, _ => r
         | _, _, some x => x
         | _, _, none => d.type)
      | _ => d.type
    instUniv d.lparams indUs ty
  | none => .sort .zero

def isLarge (env : Env) (I : String) : Bool :=
  match env.get? (recNameOf env I) with
  | some d => match d.kind with | .recur _ large _ => large | _ => false
  | none => false

def isK (env : Env) (I : String) : Bool :=
  match env.get? (recNameOf env I) with
  | some d => match d.kind with | .recur _ _ k => k | _ => false
  | none => false

/-- 再帰子が受け取る宇宙の数 -/
def recArity (env : Env) (I : String) : Nat :=
  let n := match env.get? I with | some d => d.lparams.length | none => 0
  if isLarge env I then n + 1 else n

/-- 再帰子に当てはめた宇宙を、動機の宇宙と帰納型の宇宙に分ける -/
def recLevels (env : Env) (I : String) (us : List Level) : Level × List Level :=
  if isLarge env I then (us.headD .zero, us.drop 1) else (.zero, us)

/-- 型の引数の文脈（np 個の束縛の内側）で書いた e の、型の引数を ps に置き換える -/
def instParamsTerm (e : Term) (ps : List Term) : Term :=
  let np := ps.length
  let rec go (depth : Nat) : Term → Term
    | .var i =>
      if i < depth then .var i
      else
        let k := i - depth
        if k < np then shift (Int.ofNat depth) 0 (ps.getD (np - 1 - k) (.sort .zero)) else .var (i - np)
    | .pi a b => .pi (go depth a) (go (depth + 1) b)
    | .lam a b => .lam (go depth a) (go (depth + 1) b)
    | .app f x => .app (go depth f) (go depth x)
    | .letE t v b => .letE (go depth t) (go depth v) (go (depth + 1) b)
    | .proj I k s => .proj I k (go depth s)
    | t => t
  go 0 e

/-- 入れ子の補助の型と補助の構成子を、元の帰納型（List Rose など）の形に戻す -/
partial def unNest (m : Mutant) (env : Env) (block : List String) (lparams : List String) (indUs : List Level)
    (t : Term) : Term :=
  -- 名前 ↦ （元の名前、元に当てる宇宙、型の引数の式）
  let aux : List (String × (String × List Level × List Term)) := block.flatMap fun A =>
    match indKind env A with
    | some ⟨_, _, _, _, _, some ax⟩ => (A, (ax.J, ax.Jus, ax.asP)) :: ax.cmap.map fun (cJ, cA) => (cA, (cJ, ax.Jus, ax.asP))
    | _ => []
  if aux.isEmpty || m = nestedNoUnNest then t
  else
    let np := numParams env (block.headD "")
    let sub := lparams.zip indUs
    let rec go (t : Term) : Term :=
      let (h, args) := spine t
      let hit := match h with
        | .const n _ => if args.length ≥ np then aux.lookup n else none
        | _ => none
      match hit with
      | some (J, Jus, asP) =>
        let ps := (args.take np).map go
        ap (.const J (Jus.map (substL sub))) (asP.map (instParamsTerm · ps) ++ (args.drop np).map go)
      | none =>
        match t with
        | .pi a b => .pi (go a) (go b)
        | .lam a b => .lam (go a) (go b)
        | .app f x => .app (go f) (go x)
        | .letE ty v b => .letE (go ty) (go v) (go b)
        | .proj I k s => .proj I k (go s)
        | t => t
    go t

def recType (m : Mutant) (env : Env) (I : String) (us : List Level) : Term :=
  let (w, indUs) := recLevels env I us
  let block := blockOf env I
  let T := block.length
  let t := block.idxOf I
  let I0 := block.headD I
  let np := numParams env I
  let typeOf (n : String) : Term × List String := match env.get? n with
    | some d => (instUniv d.lparams indUs d.type, d.lparams)
    | none => (.sort .zero, [])
  let (ty0, lps0) := typeOf I0
  let pts := ((unpi ty0).1.take np).map stripAnnotation
  let motives := (List.range T).map fun j =>
    let Ij := block.getD j ""
    let nij := numIndices env Ij
    let its := ((unpi (typeOf Ij).1).1.drop np).take nij
    shift (Int.ofNat j) 0 (piAll its (.pi (ap (.const Ij indUs) (paramVars np nij ++ vars nij)) (.sort w)))
  let cs := block.flatMap fun Ij => (ctorsOf env Ij).map fun c => (block.idxOf Ij, c)
  let N := cs.length
  let minors := (List.range N).map fun g =>
    let (j, c) := cs.getD g (0, "")
    let fields := shift (Int.ofNat (T + g)) 0 (stripPis np (ctorType env c indUs))
    let rfields := shift (Int.ofNat (T + g)) 0 (stripPis np (ctorType env c indUs true))
    minorType m block j c fields rfields g indUs np
  let ni := numIndices env I
  let its := ((unpi (typeOf I).1).1.drop np).take ni
  let its2 := (List.range its.length).map fun jj => shift (Int.ofNat (T + N)) jj (its.getD jj (.sort .zero))
  let major := piAll its2 (.pi (ap (.const I indUs) (paramVars np (T + N + ni) ++ vars ni))
    (ap (.var (ni + N + (T - 1 - t) + 1)) (vars (ni + 1))))
  unNest m env block lps0 indUs (piAll pts (piAll motives (piAll minors major)))

/-! ## 7. ι 簡約

`I_t.rec ps motives minors is (c ps' a1 … ak)` を `minor_g a1 … ak (帰納法の仮定 …)` に置き換える（g は c の通し番号）。
帰納法の仮定は、フィールドの型 I_k の再帰子を、同じ ps・motives・minors と、フィールドの添字 e' で呼んだもの。
入れ子の補助の型の再帰子（Rose.rec_1 など）には、元の帰納型の構成子（List.cons など）が来るので、補助の構成子に読み替える。
K のような簡約（toCtorWhenK、8 節）は、値が構成子の形でないときに、値を構成子に置き換える。 -/

/-- 構成子の i 番目の引数の型に、実際の引数 a_0 … a_{i-1} を入れる -/
def instArgs (t : Term) (as : List Term) : Term :=
  (List.range as.length).reverse.foldl (fun t j => inst t (shift (Int.ofNat j) 0 (as.getD j (.sort .zero)))) t

def iotaStep (m : Mutant) (env : Env) (I : String) (us : List Level) (args : List Term) (major : Term) :
    Option Term := do
  let block := blockOf env I
  let T := block.length
  let N := (block.map fun Ij => (ctorsOf env Ij).length).sum
  let np := numParams env I
  let ps := args.take np
  let rest := args.drop np
  let motives := rest.take T
  let minors := (rest.drop T).take N
  let indUs := (recLevels env I us).2
  let (h, cargs0) := spine major
  let c0 ← match h with | .const c _ => some c | _ => none
  -- 補助の型: 元の帰納型 J の構成子を、補助の構成子に読み替える。J の型の引数を、block の型の引数に置き換える
  let (c, cargs) ← match indKind env I with
    | some ⟨_, _, _, _, _, some ax⟩ =>
      match ax.cmap.lookup c0 with
      | some cA => some (cA, ps ++ cargs0.drop (numParams env ax.J))
      | none => none
    | _ => some (c0, cargs0)
  let d ← env.get? c
  let idx ← match d.kind with | .ctor I' i _ _ => if I' == I then some i else none | _ => none
  let g := ((block.take (block.idxOf I)).map fun Ij => (ctorsOf env Ij).length).sum + idx
  let (atys, _) := unpi (ctorType env c indUs true)   -- フィールドの型を計算した形で、再帰するフィールドを決める
  if cargs.length != atys.length then none
  let minor := minors.getD g (.sort .zero)
  let recApp (kk shiftBy : Nat) (idx : List Term) (x : Term) : Term :=
    ap (.const (recNameOf env (block.getD kk "")) us)
      ((ps ++ motives ++ minors).map (shift (Int.ofNat shiftBy) 0) ++ idx ++ [x])
  let ihs := ((List.range atys.length).drop np).filterMap fun p =>
    let a := stripAnnotation (atys.getD p (.sort .zero))
    let x := cargs.getD p (.sort .zero)
    let (kind, kk) := classify block a
    if m = mutualOwnOnly && kk != block.idxOf I then none
    else match kind with
      | .direct =>
        let idx := (spine (instArgs a (cargs.take p))).2.drop np
        some (recApp kk 0 idx x)
      | .func _ =>
        let (bs, ar) := unpi (instArgs a (cargs.take p))
        let k := bs.length
        let idx := (spine ar).2.drop np
        some (lamAll bs (recApp kk k idx (ap (shift (Int.ofNat k) 0 x) (vars k))))
      | _ => none
  let lps := match env.get? (block.headD I) with | some d0 => d0.lparams | none => []
  some (unNest m env block lps indUs (ap minor (cargs.drop np ++ ihs)))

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

/-- reduceNat で計算する関数か -/
def isNatOp (n : String) : Bool := (natBinop n).isSome || (natPred n).isSome

/-- 数の値を 1 段ほどく: 0 は Nat.zero、n + 1 は Nat.succ n -/
def natLitToCtor (_m : Mutant) (n : Nat) : Term :=
  if n = 0 then .const "Nat.zero" []
  else .app (.const "Nat.succ" []) (.natLit (n - 1))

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
  | some d => match d.kind with | .ind cs _ ni _ _ _ => cs.length == 1 && ni == 0 | _ => false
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
        let natOp := match h with | .const n _ => isNatOp n | _ => false
        if natOp then whnfNatOp m env fuel ctx t t' h args else
        match quotReduce m env fuel ctx h args with
        | some q => whnf m env fuel ctx q
        | none =>
        match recInfo env h with
        | some (I, us) =>
          let block := blockOf env I
          let N := (block.map fun Ij => (ctorsOf env Ij).length).sum
          if args.length = numParams env I + block.length + N + numIndices env I + 1 then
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
    if isNatOp n then .const n us else  -- 引数がそろうまで展開しない（whnfNatOp で展開する）
    match env.get? n with
    | some d =>
      match d.kind, d.value with
      | .defn, some v => whnf m env fuel ctx (instUniv d.lparams us v)
      | .opq, some v => if m = opaqueUnfold then whnf m env fuel ctx (instUniv d.lparams us v) else .const n us
      | _, _ => .const n us
    | none => .const n us
  | _ + 1, t => t

/-- whnf で、関数の側を計算したら頭が Nat.add などになったとき。引数が 2 つそろってから、多倍長整数で計算できるかを見る。
計算できないときだけ定義を展開する（引数がそろう前に展開すると、1 ずつ数えることになる）。fuel は 1 減らしたもの -/
partial def whnfNatOp (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (t t' h : Term)
    (args : List Term) : Term :=
  match h with
  | .const n us =>
    if args.length < 2 then t'
    else
      let again := match (spine t).1 with   -- t の頭が同じなら、reduceNat はもう試した
        | .const n0 _ => n0 != n
        | _ => true
      match (if again then reduceNat m env fuel ctx t' else none) with
      | some r => r
      | none =>
        match env.get? n with
        | some d => match d.value with
          | some v => whnf m env fuel ctx (ap (instUniv d.lparams us v) args)
          | none => t'
        | none => t'
  | _ => t'

/-- 商型の計算: Quot.lift f h (Quot.mk r a) は f a、Quot.ind h (Quot.mk r a) は h a -/
partial def quotReduce (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (h : Term) (args : List Term) :
    Option Term := do
  if m = quotNoReduce then none
  let n ← match h with | .const n _ => some n | _ => none
  let d ← env.get? n
  let pos ← match d.kind with
    | .quot "lift" => some 5   -- 商型の値が何番目の引数か
    | .quot "ind" => some 4
    | _ => none
  if args.length ≤ pos then none
  let (qh, qargs) := spine (whnf m env fuel ctx (args.getD pos (.sort .zero)))
  let qn ← match qh with | .const n _ => some n | _ => none
  let qd ← env.get? qn
  if qd.kind != .quot "ctor" || qargs.length != 3 then none
  some (ap (args.getD 3 (.sort .zero)) (qargs.getD 2 (.sort .zero) :: args.drop (pos + 1)))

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
  if !structLike env I then major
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

/-- 型 a が命題か（a の型が Prop か）。本物の Lean のカーネルの is_prop（src/kernel/type_checker.cpp）にあたる -/
partial def isPropType (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (a : Term) : Except String Bool := do
  match whnf m env fuel ctx (← inferOnly m env fuel ctx a) with
  | .sort u => pure (isZero m u)
  | _ => pure false

/-- s : ts のとき、構造体 I の k 番目のフィールドの型。前のフィールドは射影で置き換える。
check なら、命題の構造体からの射影を確かめる（本物のカーネルの infer_proj と同じ規則）:
取り出すフィールドも、それより前にあって後ろのフィールドの型に出てくるフィールドも、命題でなければならない -/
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
  -- 命題の構造体からの射影を確かめるか
  let propStruct := check && (match env.get? I with
    | some d => (match (unpi (instUniv d.lparams hus d.type)).2 with | .sort u => isZero m u | _ => false)
    | none => false)
  for j in List.range k do
    match whnf m env fuel ctx cty with
    | .pi a b =>
      -- 後ろのフィールドの型が j 番目のフィールドに依存していて、そのフィールドが命題でないなら、ここより後ろは取り出せない
      if propStruct && mentionsVar 0 b then
        if !(← isPropType m env fuel ctx a) then
          throw s!"命題 {I} から、命題でないフィールドに依存するフィールドより後ろを射影した"
      cty := inst b (.proj I j s)
    | _ => throw s!"{I} の射影の番号が大きすぎる"
  let fieldTy ← match whnf m env fuel ctx cty with
    | .pi a _ => pure a
    | _ => throw s!"{I} の射影の番号が大きすぎる"
  if propStruct then
    if !(← isPropType m env fuel ctx fieldTy) then throw s!"命題 {I} から、命題でないフィールドを射影した"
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
    else if sameHeadArgs m env fuel ctx s t then true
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

/-- 両側が、同じ定義の定数を頭にした関数適用なら、展開する前に引数どうしを比べる。等しければ両側は等しい。
等しくなくても、まだ等しくないとは言えない（展開すれば等しくなることがある）ので、false は「この近道では決まらない」 -/
partial def sameHeadArgs (m : Mutant) (env : Env) (f : Nat) (ctx : List Term) (s t : Term) : Bool :=
  match s, t with
  | .app _ _, .app _ _ =>
    match spine s, spine t with
    | (.const a us, xs), (.const b vs, ys) =>
      if a = b && xs.length = ys.length && us.length = vs.length then
        match env.get? a with
        | some d =>
          match d.kind, d.value with
          | .defn, some _ => eqLs m us vs && (xs.zip ys).all fun (x, y) => isDefEq m env f ctx x y
          | _, _ => false
        | none => false
      else false
    | _, _ => false
  | _, _ => false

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
    | _ => isDefEq m env f (a :: ctx) b (.app (shift 1 0 t) (.var 0))
  | s, t => structEta m env f ctx s t || unitLike m env f ctx s t

/-- 構造体の η: c ps a1 … ak と t は、各 aj と「t の j 番目の射影」が等しければ等しい -/
partial def structEta (m : Mutant) (env : Env) (f : Nat) (ctx : List Term) (s t : Term) : Bool :=
    match spine s with
    | (.const c _, args) =>
      match env.get? c with
      | some d =>
        match d.kind with
        | .ctor I _ _ _ =>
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

/-- フィールドの無い構造体（Unit など）の値は、型が等しければどれも等しい。
本物の Lean のカーネルの is_def_eq_unit_like（src/kernel/type_checker.cpp）にあたる。12.7 で足した -/
partial def unitLike (m : Mutant) (env : Env) (f : Nat) (ctx : List Term) (s t : Term) : Bool :=
  match inferOnly m env f ctx s with
  | .error _ => false
  | .ok ts0 =>
    let ts := whnf m env f ctx ts0
    match spine ts with
    | (.const I _, _) =>
      if !structLike env I then false
      else
        match (ctorsOf env I).head? >>= env.get? with
        | none => false
        | some c =>
          if (unpi c.type).1.length != numParams env I then false
          else match inferOnly m env f ctx t with
            | .error _ => false
            | .ok tt => isDefEq m env f ctx ts tt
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

/-- Prop に入りうる帰納型は、型が 1 つで、構成子が無いか、構成子が 1 つでフィールドがどれも
証明か結果の添字にそのまま出てくるときだけ、どこへでも除去できる。相互の帰納型は Prop にしか除去できない -/
def largeElim (m : Mutant) (env : Env) (fuel : Nat) (i : IndDecl) (univ : Level) (pts : List Term) : Bool :=
  if isNotZero m univ then true
  else if i.types.length > 1 then false
  else match (i.types.headD ⟨"", 0, .sort .zero, []⟩).ctors with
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

/-- t に、内側から数えて depth 以上 depth + k 未満の番号の束縛（フィールドなど）が出てくるか -/
def hasLooseBelow (k : Nat) : Nat → Term → Bool
  | depth, .var i => depth ≤ i && i < depth + k
  | depth, .pi a b => hasLooseBelow k depth a || hasLooseBelow k (depth + 1) b
  | depth, .lam a b => hasLooseBelow k depth a || hasLooseBelow k (depth + 1) b
  | depth, .app f x => hasLooseBelow k depth f || hasLooseBelow k depth x
  | depth, .letE t v b => hasLooseBelow k depth t || hasLooseBelow k depth v || hasLooseBelow k (depth + 1) b
  | depth, .proj _ _ s => hasLooseBelow k depth s
  | _, _ => false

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
    if !fits m env fuel ctx tv ty then throw "let の値の型が合わない"
    infer m env fuel ctx (inst b v)
  | ctx, .proj I k s => do projType m env fuel ctx I k s (← infer m env fuel ctx s) true
  | _, .natLit _ => .ok (.const "Nat" [])
  | _, .strLit _ => .ok (.const "String" [])

/-! ## 13. 宣言を足す -/

def fuel : Nat := 1000

/-- 同じ宇宙変数を 2 度宣言していないか。本物の Lean のカーネルの check_duplicated_univ_params（src/kernel/environment.cpp）にあたる -/
def checkDupUnivParams (lparams : List String) (name : String) : Except String Unit :=
  match (List.range lparams.length).find? (fun k => (lparams.take k).contains (lparams.getD k "")) with
  | some k => .error s!"{name} の宇宙変数 {lparams.getD k ""} が重なっている"
  | none => .ok ()

def checkUnivParams (lparams : List String) (ts : List Term) (name : String) : Except String Unit :=
  let used := ts.foldl (fun acc t => univParamsOf t acc) []
  match used.find? (fun p => !lparams.contains p) with
  | some p => .error s!"{name} に宣言していない宇宙変数 {p} がある"
  | none => .ok ()

/-- 商型の 4 つの定数の宇宙変数と型。本物の Lean のカーネルは、これを自分で組み立て、書き出しの型は使わない
（Lean 4.36.0 の src/kernel/quot.cpp の add_quot）。12.7 で足した -/
def quotType (kind : String) : Except String (List String × Term) :=
  let u := Level.param "u"; let v := Level.param "v"; let prop := Term.sort .zero
  let rel := Term.pi (.var 0) (.pi (.var 1) prop)            -- α → α → Prop（α は 0 番）
  let quot (a r : Term) := Term.app (.app (.const "Quot" [u]) a) r
  match kind with
  | "type" => .ok (["u"], .pi (.sort u) (.pi rel (.sort u)))
  | "ctor" => .ok (["u"], .pi (.sort u) (.pi rel (.pi (.var 1) (quot (.var 2) (.var 1)))))
  | "lift" =>
    let h := Term.pi (.var 3) (.pi (.var 4) (.pi (.app (.app (.var 4) (.var 1)) (.var 0))
      (.app (.app (.app (.const "Eq" [v]) (.var 4)) (.app (.var 3) (.var 2))) (.app (.var 3) (.var 1)))))
    .ok (["u", "v"], .pi (.sort u) (.pi rel (.pi (.sort v) (.pi (.pi (.var 2) (.var 1)) (.pi h (.pi (quot (.var 4) (.var 3)) (.var 3)))))))
  | "ind" =>
    let mk := Term.pi (.var 2) (.app (.var 1) (.app (.app (.app (.const "Quot.mk" [u]) (.var 3)) (.var 2)) (.var 0)))
    .ok (["u"], .pi (.sort u) (.pi rel (.pi (.pi (quot (.var 1) (.var 0)) prop) (.pi mk (.pi (quot (.var 3) (.var 2)) (.app (.var 2) (.var 0)))))))
  | k => .error s!"商型の組み込みに {k} は無い"

def addDecl (m : Mutant) (env : Env) (d0 : Decl) : Except String Env := do
  -- 商型の 4 つは、書き出しの型を使わず、本物の Lean のカーネルと同じ型を自分で組み立てる。Eq が先に要る
  let d ← match d0.kind with
    | .quot k => do
      if (env.get? "Eq").isNone then throw "商型を足す前に Eq が要る"
      let (ps, ty) ← quotType k
      pure { d0 with type := ty, lparams := ps }
    | _ => pure d0
  if (env.get? d.name).isSome then throw s!"{d.name} はもうある"
  checkDupUnivParams d.lparams d.name
  checkUnivParams d.lparams (d.type :: d.value.toList) d.name
  let u ← asSortW m env fuel [] (← infer m env fuel [] d.type)
  -- 定理の型は命題でなければならない（本物のカーネルの add_theorem の is_prop。src/kernel/environment.cpp）
  if d.kind == .thm && !isZero m u then throw s!"定理 {d.name} の型が命題でない"
  match d.kind, d.value with
  | .ax, none => pure ()
  | .quot _, none => pure ()
  | _, some v =>
    let tv ← infer m env fuel [] v
    if !fits m env fuel [] tv d.type then throw s!"{d.name} の値の型が合わない"
  | _, _ => throw "宣言の形がおかしい"
  pure (d :: env)

/-! ## 13b. 入れ子の帰納型を、補助の型を足した相互の帰納型に直す

構成子のフィールドに `List Rose` のように、別の帰納型 J の型の引数に block の型が入った形（入れ子）があれば、
`List Rose` の代わりの補助の型 A を block に足す。A の構成子は J の構成子に Rose を当てたもの（List.nil・List.cons の写し）で、
その中にさらに入れ子があれば、また補助の型を足す。できた block を相互の帰納型として検査し、再帰子の型は元の形に戻す（unNest）。 -/

/-- 補助の型: 名前、元の帰納型 J、J に当てた宇宙、型の引数の式 -/
abbrev AuxEntry := String × String × List Level × List Term

/-- t の中の入れ子を補助の型に置き換える。depth は t の外側の束縛の数（型の引数の np 個を含む） -/
partial def replaceNested (env : Env) (names : List String) (selfUs : List Level) (np : Nat) :
    List AuxEntry → Nat → Term → Except String (Term × List AuxEntry)
  | auxes, depth, t => do
    let blockNames := names ++ auxes.map (·.1)
    let (h, args) := spine t
    let nested : Option (String × List Level × Nat) := match h with
      | .const n us =>
        if blockNames.contains n then none
        else match indKind env n with
          | some kJ =>
            if args.length ≥ kJ.np && (args.take kJ.np).any (mentionsAny blockNames) then some (n, us, kJ.np) else none
          | none => none
      | _ => none
    match nested with
    | some (J, Jus, npJ) =>
      let mut auxes := auxes
      let mut asJ : List Term := []
      for a in args.take npJ do
        let (a', aux') ← replaceNested env names selfUs np auxes depth a
        asJ := asJ ++ [a']
        auxes := aux'
      if asJ.any (hasLooseBelow (depth - np) 0) then throw s!"入れ子の {J} の型の引数に、フィールドの変数が出てくる"
      let asP := asJ.map (shift (-(Int.ofNat (depth - np))) 0)
      let A ← match auxes.find? (fun (_, J', Jus', asP') => J' == J && Jus' == Jus && asP' == asP) with
        | some (A, _) => pure A
        | none =>
          let A := s!"{names.headD ""}._nested.{J}_{auxes.length + 1}"
          auxes := auxes ++ [(A, J, Jus, asP)]
          pure A
      let mut rest : List Term := []
      for a in args.drop npJ do
        let (a', aux') ← replaceNested env names selfUs np auxes depth a
        rest := rest ++ [a']
        auxes := aux'
      return (ap (.const A selfUs) (paramVars np (depth - np) ++ rest), auxes)
    | none =>
      match t with
      | .pi a b =>
        let (a', x1) ← replaceNested env names selfUs np auxes depth a
        let (b', x2) ← replaceNested env names selfUs np x1 (depth + 1) b
        return (.pi a' b', x2)
      | .lam a b =>
        let (a', x1) ← replaceNested env names selfUs np auxes depth a
        let (b', x2) ← replaceNested env names selfUs np x1 (depth + 1) b
        return (.lam a' b', x2)
      | .app f x =>
        let (f', x1) ← replaceNested env names selfUs np auxes depth f
        let (x', x2) ← replaceNested env names selfUs np x1 depth x
        return (.app f' x', x2)
      | t => return (t, auxes)

/-- Π を受け取る型に、型の引数の式 asP を順に入れる -/
def instPis (t : Term) (asP : List Term) : Term :=
  asP.foldl (fun t a => match t with | .pi _ b => inst b a | t => t) t

/-- 入れ子を補助の型に置き換えた block と、補助の型の情報（名前、元の型の情報）を返す -/
def elimNested (m : Mutant) (env : Env) (i : IndDecl) : Except String (IndDecl × List (String × AuxOf)) := do
  if m = nestedNoAux then return (i, [])
  let names := i.types.map (·.name)
  let selfUs := i.lparams.map Level.param
  let np := i.np
  let pts := ((unpi (i.types.headD ⟨"", 0, .sort .zero, []⟩).type).1.take np)
  let mut auxes : List AuxEntry := []
  let mut newTypes : List IndType := []
  for t in i.types do
    let mut ctors : List (String × Term) := []
    for (c, cty) in t.ctors do
      let (r, aux') ← replaceNested env names selfUs np auxes np (stripPis np cty)
      auxes := aux'
      -- 構成子の型の引数は、構成子の型のものを残す（帰納型の型の引数と同じかは addInd が確かめる）
      ctors := ctors ++ [(c, keepPis np cty r)]
    newTypes := newTypes ++ [⟨t.name, t.ni, t.type, ctors⟩]
  let mut infos : List (String × AuxOf) := []
  let mut k := 0
  -- 補助の型を作る間に、さらに補助の型が足されることがある
  while k < auxes.length do
    let (A, J, Jus, asP) := auxes.getD k ("", "", [], [])
    let some dJ := env.get? J | throw s!"知らない名前 {J}"
    let some kJ := indKind env J | throw s!"{J} が帰納型でない"
    let jt := instPis (instUniv dJ.lparams Jus dJ.type) asP
    let mut ctors : List (String × Term) := []
    let mut cmap : List (String × String) := []
    for cJ in kJ.ctors do
      let some dc := env.get? cJ | throw s!"知らない名前 {cJ}"
      let ct := instPis (instUniv dc.lparams Jus dc.type) asP
      let cA := s!"{A}.{(cJ.splitOn ".").getLastD ""}"
      let (r, aux') ← replaceNested env names selfUs np auxes np ct
      auxes := aux'
      ctors := ctors ++ [(cA, piAll pts r)]
      cmap := cmap ++ [(cJ, cA)]
    infos := infos ++ [(A, ⟨J, Jus, asP, cmap⟩)]
    newTypes := newTypes ++ [⟨A, kJ.ni, piAll pts jt, ctors⟩]
    k := k + 1
  return (⟨i.lparams, np, newTypes⟩, infos)

/-- 構成子の型に出てくる block の型は、どれも、宣言の宇宙変数と型の引数をそのまま当てた形 `I.{us} p_0 … p_{np-1}` でなければならない。
計算すると消える所に出ていても拒む（字面で見る）。本物の Lean のカーネルの check_uniform_ind_occs（src/kernel/inductive.cpp）にあたる -/
def checkUniformOccs (i : IndDecl) : Except String Unit := do
  let names := i.types.map (·.name)
  let selfUs := i.lparams.map Level.param
  -- depth は t の外側の束縛の数（構成子の型の先頭から数える）
  let rec go (c : String) (depth : Nat) (t : Term) : Except String Unit := do
    let (h, args) := spine t
    let occ : Option (String × List Level) := match h with
      | .const n us => if names.contains n && args.length ≤ i.np then some (n, us) else none
      | _ => none
    match occ with
    | some (n, us) =>
      if !(args.length == i.np && depth ≥ i.np && us == selfUs && args == paramVars i.np (depth - i.np)) then
        throw s!"{c} の型で、{n} に宣言の宇宙変数と型の引数をそのまま当てていない"
    | none =>
      match t with
      | .pi a b => go c depth a; go c (depth + 1) b
      | .lam a b => go c depth a; go c (depth + 1) b
      | .app f x => go c depth f; go c depth x
      | .letE ty v b => go c depth ty; go c depth v; go c (depth + 1) b
      | .proj _ _ x => go c depth x
      | _ => pure ()
  for t in i.types do
    for (c, cty) in t.ctors do
      go c 0 cty

/-- a を計算し、Π になったら、その中身も同じように計算する（Π の左の型はそのまま）。
本物の Lean のカーネルは、構成子の引数の型をこうして計算しながら Π をほどき、再帰する引数かを決める
（src/kernel/inductive.cpp の check_positivity・is_rec_argument） -/
partial def whnfPis (m : Mutant) (env : Env) (fuel : Nat) (ctx : List Term) (a : Term) : Term :=
  match whnf m env fuel ctx a with
  | .pi d b => .pi d (whnfPis m env fuel (d :: ctx) b)
  | t => t

/-- 型の引数の型 bs を、帰納型の型の引数の型 pts と（計算して）比べ、最初に違う番号を返す。
本物の Lean のカーネルは is_def_eq で比べる（src/kernel/inductive.cpp）。12.7 で字面の比べから変えた -/
def paramMismatch (m : Mutant) (env : Env) (bs pts : List Term) : Option Nat :=
  (List.range pts.length).find? fun j =>
    match bs[j]?, pts[j]? with
    | some b, some p => !isDefEq m env fuel (pts.take j).reverse b p
    | _, _ => true

def addInd (m : Mutant) (env : Env) (i0 : IndDecl) : Except String Env := do
  checkUniformOccs i0
  let (i, auxes) ← elimNested m env i0
  let block := i.types.map (·.name)
  let I0 := block.headD ""
  let nOrig := i0.types.length
  checkDupUnivParams i.lparams I0
  let recNames := (i.types.zip (List.range i.types.length)).map fun (t, jdx) =>
    if jdx < nOrig then t.name ++ ".rec" else s!"{I0}.rec_{jdx - nOrig + 1}"
  -- 足す名前（型・構成子・再帰子）は、環境にまだ無く、互いにも違わなければならない
  -- （本物のカーネルは、型・構成子・再帰子を環境に足すたびに check_name で確かめる。src/kernel/inductive.cpp）
  let newNames := i.types.flatMap (fun t => t.name :: t.ctors.map (·.1)) ++ recNames
  for (n, k) in newNames.zip (List.range newNames.length) do
    if (env.get? n).isSome || (newNames.take k).contains n then throw s!"{n} はもうある"
  checkUnivParams i.lparams (i.types.map (·.type) ++ i.types.flatMap (fun t => t.ctors.map (·.2))) I0
  let mut univ : Level := .zero
  let mut pts? : Option (List Term) := none
  let mut indDecls : List Decl := []
  for (t, jdx) in i.types.zip (List.range i.types.length) do
    let _ ← asSortW m env fuel [] (← infer m env fuel [] t.type)
    let (allBs, body) := unpi t.type
    let u ← match body with
      | .sort u => if allBs.length = i.np + t.ni then pure u else throw s!"{t.name} の型が、型の引数と添字の後で Sort になっていない"
      | _ => throw s!"{t.name} の型が、型の引数と添字の後で Sort になっていない"
    match pts? with
    | none =>
      pts? := some (allBs.take i.np)
      univ := u
    | some p =>
      if (paramMismatch m env (allBs.take i.np) p).isSome || !eqL m u univ then throw s!"{t.name} の型の引数か入る宇宙が、{I0} と違う"
    indDecls := indDecls ++ [⟨t.name, .ind (t.ctors.map (·.1)) i.np t.ni block (recNames.getD jdx "") (auxes.lookup t.name),
      t.type, none, i.lparams⟩]
  let pts := pts?.getD []
  let selfUs := i.lparams.map Level.param
  let env1 := indDecls.reverse ++ env
  -- 構成子の名前 ↦ フィールドの型を計算した形にした型（計算しても変わらない構成子は入れない）
  let mut reducedOf : List (String × Term) := []
  for t in i.types do
    for (c, cty) in t.ctors do
      let _ ← asSortW m env1 fuel [] (← infer m env1 fuel [] cty)
      let (bs, r) := unpi cty
      if bs.length < i.np then throw s!"{c} が型の引数を受け取らない"
      -- 型の引数の型が、帰納型の型の引数と同じか
      if let some j := paramMismatch m env1 bs pts then throw s!"{c} の {j} 番目の型の引数が {t.name} と違う"
      let fields := bs.drop i.np
      let k := fields.length
      -- 結果が I ps e1 … e_ni（型の引数はそのまま、添字は block の型を含まない式）か
      let (h, xs) := spine r
      let okRes := match h with
        | .const n hus => n == t.name && hus == selfUs && xs.length == i.np + t.ni &&
            xs.take i.np == paramVars i.np k && !(xs.drop i.np).any (mentionsAny block)
        | _ => false
      if !okRes then throw s!"{c} の結果が {t.name} に型の引数と添字を当てたものでない"
      let mut ctx := pts.reverse
      let mut rfields : List Term := []   -- フィールドの型を計算した形
      for (a, p) in fields.zip (List.range k) do
        -- block の型がどこに出るかは、引数の型を計算してから見る（2026-12-16 に、字面で見るのから変えた）。
        -- block の型が出てこない型は、計算しても出てこないので、そのまま
        let ar := if mentionsAny block a then whnfPis m env1 fuel ctx a else a
        if (classify block ar).1 = .bad && !(m = mutualOwnOnly && !mentions t.name ar) then
          throw s!"{c} の引数に {I0} が正でない位置に出る"
        if !uniformAt block i.np p ar then
          throw s!"{c} の引数で型の引数が変わっている"
        if !isZero m univ then
          let s ← asSortW m env1 fuel ctx (← infer m env1 fuel ctx a)
          if !leqL m s univ then throw s!"{c} の引数が {t.name} の宇宙に収まらない"
        ctx := a :: ctx
        rfields := rfields ++ [ar]
      if rfields != fields then
        reducedOf := reducedOf ++ [(c, piAll (bs.take i.np ++ rfields) r)]
  let mut ctorDecls : List Decl := []
  for (t, jdx) in i.types.zip (List.range i.types.length) do
    for ((c, cty), j) in t.ctors.zip (List.range t.ctors.length) do
      if jdx < nOrig && !auxes.isEmpty then
        -- 環境には元の型（List Rose → Rose）をしまい、置き換えた型は再帰子を作るときだけ使う
        let orig := ((i0.types.getD jdx t).ctors.getD j (c, cty)).2
        ctorDecls := ctorDecls ++ [⟨c, .ctor t.name j (some cty) (reducedOf.lookup c), orig, none, i.lparams⟩]
      else
        ctorDecls := ctorDecls ++ [⟨c, .ctor t.name j none (reducedOf.lookup c), cty, none, i.lparams⟩]
  let large := largeElim m env1 fuel i univ pts
  -- K のような簡約をしてよい: 型が 1 つ、Prop に入り、構成子が 1 つで、フィールドが無い
  let kk := i.types.length == 1 && isZero m univ &&
    (match i.types with | [t0] => (match t0.ctors with | [(_, cty)] => (unpi cty).1.length == i.np | _ => false) | _ => false)
  let recDecls : List Decl := i.types.map fun t => ⟨recNameOf env1 t.name, .recur t.name large kk, .sort .zero, none, []⟩
  pure (recDecls.reverse ++ ctorDecls.reverse ++ env1)

def addItem (m : Mutant) (env : Env) : Item → Except String Env
  | .decl d => addDecl m env d
  | .ind i => addInd m env i

/-! ## 14. 書き出しを読む（step7 から。宇宙を式として読む） -/

/-- 落ちた理由（step12 で、読めない形は無くなった） -/
def reasons : List String := []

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

/-- 自分で作った再帰子を、書き出しの再帰子と比べる（型が一字一句同じか、k の印が同じか） -/
def compareRecs (m : Mutant) (st : State) (I : String) (recs : List Json) : State :=
  let t := st.tables
  recs.foldl (fun st r =>
    let us := (jarr (jget r "levelParams")).toList.map fun x => Level.param (t.names.getD (jnat x) "")
    let theirs := lookExpr t (jget r "type")
    let rn := t.names.getD (jnat (jget r "name")) ""
    -- 再帰子の名前から、block のどの型の再帰子かを探す（Rose.rec_1 は補助の型の再帰子）
    let same := match (blockOf st.env I).find? (fun Ij => recNameOf st.env Ij == rn) with
      | some Ik => us.length == recArity st.env Ik &&
        (match theirs with | .ok th => recType m st.env Ik us == th | .error _ => false) &&
        -- K のような簡約をしてよいかの印も比べる（本物の Lean は再帰子を丸ごと比べる。12.7 で足した）
        (match st.env.get? rn with
          | some d => match d.kind with
            | .recur _ _ k => k == ((jget r "k").getBool?.toOption.getD false)
            | _ => false
          | none => false)
      | none => false
    { st with recChecks := st.recChecks.push (rn, same) }) st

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
      let v := jget o "opaque"
      let name := nm (jget v "name")
      let ps := (jarr (jget v "levelParams")).toList.map nm
      let ty := lookExpr t (jget v "type")
      let val := lookExpr t (jget v "value")
      settle m st "opaque" [name] none [ty, val] fun _ => .decl ⟨name, .opq, orSort ty, some (orSort val), ps⟩
    else if jhas o "quot" then
      let v := jget o "quot"
      let name := nm (jget v "name")
      let ps := (jarr (jget v "levelParams")).toList.map nm
      let ty := lookExpr t (jget v "type")
      -- 型は addDecl が組み立てるので、書き出しの型の中の定数には依存しない（12.7 で [ty] から変えた）
      settle m st "商型" [name] none [] fun _ => .decl ⟨name, .quot (jstr (jget v "kind")), orSort ty, none, ps⟩
    else if jhas o "inductive" then
      let v := jget o "inductive"
      let types := jarr (jget v "types")
      let ty0 := types[0]!
      let I := nm (jget ty0 "name")
      let names := (types.toList.map fun x => nm (jget x "name"))
        ++ ((jarr (jget v "ctors")).toList.map fun c => nm (jget c "name"))
        ++ ((jarr (jget v "recs")).toList.map fun x => nm (jget x "name"))
      let ps := (jarr (jget ty0 "levelParams")).toList.map nm
      let ctorsJ := (jarr (jget v "ctors")).toList
      -- 型ごとに（名前、添字の数、型、その型の構成子）。構成子は induct で型に振り分ける
      let tys := types.toList.map fun x =>
        let k := jnat (jget x "name")
        (nm (jget x "name"), jnat (jget x "numIndices"), lookExpr t (jget x "type"),
         (ctorsJ.filter fun c => jnat (jget c "induct") == k).map fun c => (nm (jget c "name"), lookExpr t (jget c "type")))
      let terms := tys.map (·.2.2.1) ++ tys.flatMap fun x => x.2.2.2.map (·.2)
      let st := settle m st "帰納型" names none terms fun _ =>
        .ind ⟨ps, jnat (jget ty0 "numParams"),
          tys.map fun (n, ni, ty, cs) => ⟨n, ni, orSort ty, cs.map fun (c, x) => (c, orSort x)⟩⟩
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
  [ ("構成子の引数の型を計算すると、再帰する引数になる帰納型", "finish-fixtures/fxarena-reducector.ndjson",
      ["constType", "RedCtor", "redDepth", "redDepth_node", "redDepth_fn"])
  , ("インスタンスを通した 2 ^ 64 などの数の計算", "finish-fixtures/fx13-natpow.ndjson", ["pow64", "sub_add_pow32"])
  , ("商型・opaque・相互・入れ子を使う定義と定理", "finish-fixtures/fx12.ndjson",
      ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "isOdd", "isOdd_mk", "quot_ind_ex", "secret", "secret_refl",
       "IsEven", "IsOdd", "even_two", "Tree", "Forest", "treeSize", "treeSize_ex", "Rose", "roseSize", "roseSize_ex",
       "IsEven.casesOn", "Tree.casesOn", "Rose.casesOn"])
  , ("step11 の let・射影・数と文字列の値・η", "detail-fixtures/fx11.ndjson",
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
  [ ("opaque を展開しないと示せない定理", "finish-fixtures/fx12-opaque.ndjson", "secret_refl")
  , ("相互の帰納型で、別の型が正でない位置に出る", "finish-fixtures/fx12-mutualneg.ndjson", "Tree")
  , ("入れ子の所が正でない位置に出る", "finish-fixtures/fx12-nestedneg.ndjson", "Rose")
  , ("構成子の型の引数が、帰納型の型の引数と違う", "finish-fixtures/fx12-ctorparam.ndjson", "List")
  -- ここから 8 つは、Lean Kernel Arena のテストが見つけた抜け（2026-12-16 に直した）。観察には、上の 4 つとこの 8 つを出す
  , ("定理の型が命題でない", "finish-fixtures/fxarena-nonpropthm.ndjson", "notProp")
  , ("定義の宇宙変数が重なっている", "finish-fixtures/fxarena-duplevel-def.ndjson", "dupLevel")
  , ("帰納型の宇宙変数が重なっている", "finish-fixtures/fxarena-duplevel-ind.ndjson", "DupLevelInd")
  , ("再帰子と同じ名前の定義が先にある", "finish-fixtures/fxarena-duprec.ndjson", "DupRec")
  , ("構成子の名前が、自分の再帰子と同じ", "finish-fixtures/fxarena-ctorrec.ndjson", "CtorRec")
  , ("同じ名前の構成子が 2 つある", "finish-fixtures/fxarena-dupctor.ndjson", "DupCtor")
  , ("命題の構造体で、命題でないフィールドに依存するフィールドより後ろを射影する", "finish-fixtures/fxarena-projafter.ndjson", "projAfter")
  , ("計算すると消える所に、型の引数を変えた自分が出てくる", "finish-fixtures/fxarena-erasedocc.ndjson", "ErasedOcc")
  , ("step11: let の値の型が合わない", "detail-fixtures/fx11-letbad.ndjson", "letUnused")
  , ("step11: 命題の構造体から数を射影する", "detail-fixtures/fx11-propproj.ndjson", "MyBox.n")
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
    if ← (base / "finish-fixtures").pathExists then pure base else pure "."
  let fixture (f : String) : IO (Array String) := IO.FS.lines (dir / f)
  let prelude ← IO.FS.lines (dir / "prelude.ndjson")
  for m in [Mutant.correct, .quotNoReduce, .opaqueUnfold, .mutualOwnOnly, .nestedNoAux, .nestedNoUnNest] do
    IO.println m.name
    let mut posF : List String := []
    for (n, f, names) in positives do
      let st := readExport m (← fixture f)
      if !names.all (passed st) then posF := posF ++ [n]
    let mut recsSame := true
    for f in ["finish-fixtures/fx12.ndjson", "finish-fixtures/fxarena-reducector.ndjson"] do
      if !(readExport m (← fixture f)).recChecks.all (·.2) then recsSame := false
    if !recsSame then posF := posF ++ ["再帰子の型が書き出しと同じ"]
    let mut negF : List String := []
    for (n, f, x) in negatives do
      if passed (readExport m (← fixture f)) x then negF := negF ++ [n]
    IO.println s!"  合格させるテストで落ちた: {showList posF}"
    IO.println s!"  落とさせるテストで通った: {showList negF}"
    let st := readExport m prelude
    let same := (st.recChecks.toList.filter (·.2)).length
    IO.println s!"  Init.Prelude で通った宣言: {(st.results.toList.filter (·.root.isNone)).length}、書き出しと同じ再帰子: {same}/{st.recChecks.size}"
  IO.println "観察"
  for (_, f, x) in negatives.take 12 do
    IO.println s!"  正しいカーネルで {f} の {x}: {describe (readExport .correct (← fixture f)) x}"
  IO.println s!"Init.Prelude（prelude.ndjson、{prelude.size} 行）を正しいカーネルで"
  for l in report (readExport .correct prelude) do
    IO.println l

#eval main

end MiniLean.Finish
