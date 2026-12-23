import Simp
/-
Lean のサブセットの外側に、タクティク induction を足す（2026-12-24）。
実行（このファイルのあるディレクトリで。Surface.lean・Rw.lean・Simp.lean を 1 度コンパイルして読み込む）:
  D=$(mktemp -d); export LEAN_PATH=$D; for f in Surface Rw Simp; do lean -o $D/$f.olean $f.lean; done; lean Induction.lean
Python 版: induction.py

step6（Surface.lean）・rw（Rw.lean）・simp（Simp.lean）は変えずに読み込み、induction を足す。
  induction t
  induction t generalizing a b
  induction t with | leaf | node l v r ihl ihr
with の後ろは、場合ごとの名前だけを書く（本物の Lean のような => は無い）。場合ごとのゴールは、宣言の順に並ぶ。
-/

namespace MiniLean.Induction
open MiniLean.Surface MiniLean.Rw MiniLean.Simp

/-! ## 1. 構文: induction t generalizing a with | leaf | node l v r ihl ihr -/

inductive ITac where
  | old (t : STac)
  | induction (target : Syn) (gens : List String)
      (alts : Option (List (String × List String)))   -- (構成子, 引数と仮定の名前)。with が無ければ none

partial def splitBar (ts : List Tok) : List (List Tok) :=
  match ts.span (· ≠ .sym "|") with
  | (a, []) => [a]
  | (a, _ :: r) => a :: splitBar r

def parseIds : List Tok → Except String (List String)
  | [] => pure []
  | .id x :: r => do pure (x :: (← parseIds r))
  | _ => throw "名前が要る"

def parseAlt (ts : List Tok) : Except String (String × List String) := do
  match ← parseIds ts with
  | con :: xs => pure (con, xs)
  | [] => throw "構成子の名前が要る"

def parseTac (ts : List Tok) : Except String ITac :=
  match ts with
  | .id "induction" :: r => do
    let (head, w) := r.span (· ≠ .id "with")
    let (tgt, g) := head.span (· ≠ .id "generalizing")
    let alts ← if w.isEmpty then pure none
      else some <$> ((splitBar (w.drop 1)).drop 1).mapM parseAlt
    pure (.induction (← parseAll tgt) (← parseIds (g.drop 1)) alts)
  | _ => .old <$> Simp.parseTac ts

def parseDecl (s : String) : Except String (SDecl × Option (List ITac)) := do
  match (tokenize s.toList).span (· ≠ .id "by") with
  | (_, []) => pure (← Surface.parseDecl s, none)
  | (_, _ :: r) =>
    let d ← Surface.parseDecl ((s.splitOn ":= by").getD 0 "")
    pure (d, some (← (splitSemi r).mapM parseTac))

/-! ## 2. わざと壊す場所（変異） -/

inductive IndMutant where
  | correct
  | noRevert     -- 帰納法の変数に関係する仮定を、ゴールに戻さない
  | hypChanged   -- 戻さずに、仮定の型だけを新しい値の話に書き換える
  | noShift      -- motive の中で、外の変数の番号を 1 つずらし忘れる
  | ihSelf       -- 帰納法の仮定として、示したい結論そのものを渡す
  | dropCase     -- 最後の場合を、ゴールとして報告しない
  | noElimCheck  -- Prop の値からデータを作ってよいかを確かめない
  | propRec      -- 再帰子の宇宙を、いつも Prop にする
  deriving DecidableEq, Repr

/-! ## 3. motive: 変数ごとの主張を作る -/

/-- 外の変数の番号を f で付け替える。k は、途中で入った束縛の数 -/
def ren (f : Nat → Nat) (k : Nat) : Term → Term
  | .var i => .var (if i < k then i else f (i - k) + k)
  | .pi a b => .pi (ren f k a) (ren f (k + 1) b)
  | .lam a b => .lam (ren f k a) (ren f (k + 1) b)
  | .app g x => .app (ren f k g) (ren f k x)
  | t => t

/-- j 番の変数の型を、文脈の全部が見える所から読める形にする -/
def typeAt (ctx : List Term) (j : Nat) : Term := shift (Int.ofNat (j + 1)) 0 (ctx.getD j (.sort 0))

/-- ゴールに戻す変数。古い順（番号の大きい順）に見て、i か、もう選んだ変数に関係するものを選ぶ -/
def toRevert (m : IndMutant) (ctx : List Term) (i : Nat) (gens : List Nat) : List Nat := Id.run do
  let mut out : List Nat := []
  for j in (List.range ctx.length).reverse do
    if j = i then continue
    let dep := (i :: out).any fun k => hasLoose 1 k (typeAt ctx j)
    if gens.contains j || (dep && m ≠ .noRevert) then out := out ++ [j]
  return out

/-- fun (x : I) => (r1 : R1) → … → (rk : Rk) → G。r は rev を古い順に並べたもの -/
def mkMotive (m : IndMutant) (ctx : List Term) (I : String) (i : Nat) (rev : List Nat) (G : Term) : Term :=
  -- x と、r を p 個置いた中から見た、元の j 番の変数の番号
  let f (p j : Nat) : Nat :=
    if j = i then p
    else if (rev.take p).contains j then p - 1 - rev.idxOf j
    else if m = .noShift then j + p else j + p + 1
  let tys := (List.range rev.length).map fun p => ren (f p) 0 (typeAt ctx (rev.getD p 0))
  .lam (.const I 0) (piAll tys (ren (f rev.length) 0 G))

/-! ## 4. 場合ごとのゴール -/

/-- motive に値を入れた所 (fun x => …) v を計算する -/
partial def beta (t : Term) : Term :=
  match t with
  | .app f x =>
    let x' := beta x
    match beta f with
    | .lam _ b => beta (inst b x')
    | f' => .app f' x'
  | .pi a b => .pi (beta a) (beta b)
  | .lam a b => .lam (beta a) (beta b)
  | t => t

/-- 再帰子の型に motive を入れて、場合の型を順に取り出す -/
def minorTypes (env : Env) (I : String) (u : Nat) (motive : Term) : List Term := Id.run do
  let mut t := recType env I u
  let mut out : List Term := []
  if let .pi _ b := t then t := inst b motive
  for _ in ctorsOf env I do
    if let .pi a b := t then
      out := out ++ [beta a]
      t := inst b (.sort 0)   -- 後ろの型には出てこないので、何を入れてもよい
  return out

/-- 先頭の n 個の → を外す -/
def peel : Nat → Term → List Term × Term
  | n + 1, .pi a b => let (as, r) := peel n b; (a :: as, r)
  | _, t => ([], t)

def numIH (env : Env) (I con : String) : Nat :=
  ((unpi (ctorType env con)).1.filter fun a =>
    match classify I a with | .direct => true | .func _ => true | _ => false).length

/-- 場合の引数と仮定の名前。書いていないものは、使えない名前 x✝ にする -/
def altNames (alts : Option (List (String × List String))) (con : String) (n : Nat) : M (List String) := do
  match alts with
  | none => pure (List.replicate n "x✝")
  | some as =>
    match as.lookup con with
    | some xs =>
      if xs.length > n then throw s!"{con} の名前が多すぎる"
      pure (xs ++ List.replicate (n - xs.length) "x✝")
    | none => throw s!"{con} の場合が無い"

def runInduction (m : IndMutant) (g : Nat) (target : Syn) (gens : List String)
    (alts : Option (List (String × List String))) : M (List Nat) := do
  let env := (← get).env
  let d ← getMVar g
  let names := d.ctx.map (·.1)
  let ctx ← d.ctx.mapM fun p => instM p.2
  let G ← instM d.type
  -- 1. どの変数の、どの帰納型か
  let .ident x := target | throw "変数でないものには使えない"
  let some i := names.findIdx? (· = x) | throw "変数でないものには使えない"
  let .const I _ := whnf env fuel (typeAt ctx i) | throw "帰納型の変数ではない"
  let some ⟨_, .ind _, _, _⟩ := env.get? I | throw "帰納型の変数ではない"
  -- 2. ゴールに戻す変数を決めて、motive を作る
  let gens ← gens.mapM fun x => do
    match names.findIdx? (· = x) with
    | some j => if j = i then throw s!"{x} は generalizing できない" else pure j
    | none => throw s!"{x} は generalizing できない"
  let rev := toRevert m ctx i gens
  if hasMVar G || rev.any (fun j => hasMVar (ctx.getD j (.sort 0))) then throw "決まっていない穴が残っている"
  let full := mkMotive m ctx I i rev G
  let motive := if m = .hypChanged then mkMotive m ctx I i [] G else full
  -- 3. 再帰子の宇宙は、motive の返す型の宇宙
  let body := match motive with | .lam _ b => b | t => t
  let u ← sortOf (← liftE (inferOnly .correct env fuel (.const I 0 :: ctx) body))
  if m ≠ .noElimCheck && !elimAllowed .correct env fuel I u then throw s!"{I} は Prop なので、データは作れない"
  -- 4. 場合ごとに、引数・帰納法の仮定・戻した変数を置いて、新しいゴールを作る
  for (con, _) in alts.getD [] do
    if !(ctorsOf env I).contains con then throw s!"{con} は {I} の構成子ではない"
  let ctx2 := (List.range d.ctx.length).zip d.ctx |>.map fun (j, (x, ty)) =>
    (if j = i || rev.contains j then x ++ "✝" else x, ty)
  let mut minors : List Term := []
  let mut goals : List Nat := []
  for (con, tyF, tyM) in (ctorsOf env I).zip ((minorTypes env I u full).zip (minorTypes env I u motive)) do
    let k := (unpi (ctorType env con)).1.length
    let r := numIH env I con
    let (fields, rest) := peel k tyF
    let concl := (peel r rest).2
    let ihs := if m = .ihSelf then (List.range r).map fun q => shift (-(Int.ofNat (r - q))) 0 concl
      else (peel r (peel k tyM).2).1
    let (olds, newG) := peel rev.length concl
    let ns := (← altNames alts con (k + r)) ++ rev.map fun j => names.getD j ""
    let tys := fields ++ ihs ++ olds
    let g' ← newMVar ((ns.zip tys).reverse ++ ctx2) newG
    goals := goals ++ [g']
    if m = .hypChanged then
      let inner := ap (lamAll olds (mvTerm g')) (rev.map fun j => .var (j + k + r))
      minors := minors ++ [lamAll (fields ++ ihs) inner]
    else
      minors := minors ++ [lamAll tys (mvTerm g')]
  -- 5. 再帰子に、motive・場合・変数を渡す。戻した変数は、最後に渡し直す
  let rec_ := Term.const (I ++ ".rec") (if m = .propRec then 0 else u)
  let back := if m = .hypChanged then [] else rev.map Term.var
  assign g (ap rec_ ([motive] ++ minors ++ [.var i] ++ back))
  pure (if m = .dropCase then goals.dropLast else goals)

/-! ## 5. タクティクと宣言（simp に induction の場合を足したもの） -/

/-- タクティクを 1 つ動かして、残りのゴールを返す -/
def step (m : IndMutant) (goals : List Nat) (tac : ITac) : M (List Nat) := do
  let g :: gs := goals | throw "ゴールが無い"
  let d ← getMVar g
  match tac with
  | .old (.old (.old (.intro x))) =>
    match ← whnfE d.type with
    | .pi a b =>
      let g' ← newMVar ((x, a) :: d.ctx) b
      assign g (.lam a (mvTerm g'))
      pure (g' :: gs)
    | _ => throw "intro できない"
  | .old (.old (.old (.exact s))) =>
    assign g (← elabCheck E d.ctx s d.type)
    pure gs
  | .old (.old (.old (.apply s))) =>
    let (f, tf) ← elabTerm E d.ctx s none
    let ks ← applyLoop E g d f tf 10
    let open_ ← ks.filterM fun k => do return (← getMVar k).val.isNone
    pure (open_ ++ gs)
  | .old (.old (.rw rules)) => return (← runRw .correct g rules) ++ gs
  | .old (.simp rules) => return (← runSimp {} 2 g rules) ++ gs
  | .induction t gens alts => return (← runInduction m g t gens alts) ++ gs

def runTacs (m : IndMutant) (goals : List Nat) (tacs : List ITac) : M Unit := do
  let mut goals := goals
  for tac in tacs do goals ← step m goals tac
  if let g :: _ := goals then throw ("ゴールが残っている: " ++ (← showGoal g))

def elabDecl (m : IndMutant) (kernel : Bool) (d : SDecl) (tacs? : Option (List ITac)) : M Unit := do
  let (ty, tty) ← elabTerm E [] d.type none
  let _ ← sortOf tty
  let v? ← match tacs?, d.body with
    | some ts, _ => do
      let g ← newMVar [] ty
      runTacs m [g] ts
      pure (some (mvTerm g))
    | none, .term s => some <$> elabCheck E [] s ty
    | none, _ => pure none
  let ty ← instM ty
  let v? ← v?.mapM instM
  if hasMVar ty || v?.any hasMVar then throw "穴が埋まらない"
  let decl : Decl := ⟨d.name, d.kind, ty, v?⟩
  let st ← get
  let env' ← if kernel then liftE (addDecl .correct st.env decl) else pure (decl :: st.env)
  set { st with env := env', implicits := (d.name, implicitPrefix d.type) :: st.implicits }

/-- 表面の言語には inductive が無いので、テストで使う帰納型はカーネルに直接渡す -/
def types : List Item :=
  [ mkInd "Tree" 1 [("leaf", c "Tree"), ("node", arr (c "Tree") (arr N (arr (c "Tree") (c "Tree"))))]
  , mkInd "Inf" 1 [("stop", c "Inf"), ("sup", arr (arr N (c "Inf")) (c "Inf"))]   -- 枝が自然数の数だけある木
  , mkInd "TwoP" 0 [("lft", c "TwoP"), ("rgt", c "TwoP")] ]   -- Prop に置いた 2 択

def runSurface (m : IndMutant) (kernel : Bool) (src : List String) : Except String St := do
  let env ← runProgram .correct (prelude ++ types)
  let act : M Unit := src.forM fun line => do
    let (d, tacs?) ← liftE (parseDecl line)
    elabDecl m kernel d tacs?
  let (_, st) ← act.run ⟨env, [], [], 0⟩
  pure st

/-! ## 6. テスト -/

def natLib : List String :=
  [ "theorem add_zero : (m : Nat) → LEq Nat (add m zero) m := fun (m : Nat) (P : Nat → Prop) (h : P m) => h"
  , "theorem add_succ : (m : Nat) → (n : Nat) → LEq Nat (add m (succ n)) (succ (add m n)) := fun (m : Nat) (n : Nat) (P : Nat → Prop) (h : P (add m (succ n))) => h"
  , "theorem zero_add : (n : Nat) → LEq Nat (add zero n) n := by intro n; induction n with | zero | succ k ih; exact add_zero zero; rw [add_succ, ih]"
  , "theorem succ_add : (m : Nat) → (n : Nat) → LEq Nat (add (succ m) n) (succ (add m n)) := by intro m; intro n; induction n with | zero | succ k ih; simp [add_zero]; simp [add_succ, ih]"
  , "theorem add_assoc : (a : Nat) → (b : Nat) → (n : Nat) → LEq Nat (add (add a b) n) (add a (add b n)) := by intro a; intro b; intro n; induction n with | zero | succ k ih; simp [add_zero]; simp [add_succ, ih]" ]

def mirrorLib : List String :=
  [ "def mirror : Tree → Tree := by intro t; induction t with | leaf | node l v r a b; exact leaf; exact node b v a"
  , "theorem mirror_node : (l : Tree) → (v : Nat) → (r : Tree) → LEq Tree (mirror (node l v r)) (node (mirror r) v (mirror l)) := fun (l : Tree) (v : Nat) (r : Tree) (P : Tree → Prop) (h : P (mirror (node l v r))) => h" ]

def allZLib : List String :=
  [ "def AllZ : Tree → Prop := by intro t; induction t with | leaf | node l v r a b; exact TrueP; exact (C : Prop) → (a → LEq Nat v zero → b → C) → C" ]

def sizeLib : List String :=
  [ "def size : Tree → Nat := by intro t; induction t with | leaf | node l v r a b; exact zero; exact succ (add a b)"
  , "def sizeAcc : Tree → Nat → Nat := by intro t; induction t with | leaf | node l v r a b; intro x; exact x; intro x; exact a (succ (b x))"
  , "theorem size_leaf : LEq Nat (size leaf) zero := fun (P : Nat → Prop) (h : P zero) => h"
  , "theorem size_node : (l : Tree) → (v : Nat) → (r : Tree) → LEq Nat (size (node l v r)) (succ (add (size l) (size r))) := fun (l : Tree) (v : Nat) (r : Tree) (P : Nat → Prop) (h : P (size (node l v r))) => h"
  , "theorem acc_leaf : (x : Nat) → LEq Nat (sizeAcc leaf x) x := fun (x : Nat) (P : Nat → Prop) (h : P x) => h"
  , "theorem acc_node : (l : Tree) → (v : Nat) → (r : Tree) → (x : Nat) → LEq Nat (sizeAcc (node l v r) x) (sizeAcc l (succ (sizeAcc r x))) := fun (l : Tree) (v : Nat) (r : Tree) (x : Nat) (P : Nat → Prop) (h : P (sizeAcc (node l v r) x)) => h" ]

def mirrorThm : String :=
  "theorem mirror_mirror : (t : Tree) → LEq Tree (mirror (mirror t)) t := by intro t; induction t with | leaf | node l v r ihl ihr; intro P; intro h; exact h; simp [mirror_node, ihl, ihr]"

def allZThm : String :=
  "theorem allZ_mirror : (t : Tree) → AllZ t → AllZ (mirror t) := by intro t; intro h; induction t with | leaf | node l v r ihl ihr; exact h; intro C; intro k; exact h C (fun (hl : AllZ l) (hv : LEq Nat v zero) (hr : AllZ r) => k (ihr hr) hv (ihl hl))"

def accThm (gen : String) : String :=
  "theorem acc_size : (t : Tree) → (x : Nat) → LEq Nat (sizeAcc t x) (add (size t) x) := by intro t; intro x; induction t " ++ gen ++
  "with | leaf | node l v r ihl ihr; simp [acc_leaf, size_leaf, zero_add]; simp [acc_node, size_node, ihl, ihr, succ_add, add_succ, add_assoc]"

def positives : List (String × List String) :=
  [ ("0 + n = n", natLib.take 3)
  , ("足し算の結合律（外に a と b）", natLib.take 2 ++ natLib.drop 4)
  , ("変数が文脈の途中にある",
      natLib.take 2 ++
      [ "theorem mid : (a : Nat) → (n : Nat) → (b : Nat) → LEq Nat b a → LEq Nat (add (add a zero) n) (add a n) := by intro a; intro n; intro b; intro h; induction n with | zero | succ k ih; simp [add_zero]; simp [add_succ, ih]" ])
  , ("2 回ひっくり返すと元の木", mirrorLib ++ [mirrorThm])
  , ("変数に関係する仮定（木の値が全部 0）", mirrorLib ++ allZLib ++ [allZThm])
  , ("仮定が芋づるで関係する",
      [ "axiom T : Nat → Type"
      , "axiom F : (n : Nat) → T n → Prop"
      , "axiom H : (n : Nat) → T n → Prop"
      , "theorem chain : ((v : T zero) → F zero v → H zero v) → ((k : Nat) → ((v : T k) → F k v → H k v) → (v : T (succ k)) → F (succ k) v → H (succ k) v) → (n : Nat) → (v : T n) → F n v → H n v := by intro h0; intro hs; intro n; intro v; intro h; induction n with | zero | succ k ih; exact h0 v h; exact hs k ih v h" ])
  , ("generalizing（木の数え上げ）", natLib ++ sizeLib ++ [accThm "generalizing x "])
  , ("枝が無限にある木",
      [ "theorem inf : (P : Inf → Prop) → P stop → ((f : Nat → Inf) → ((n : Nat) → P (f n)) → P (sup f)) → (t : Inf) → P t := by intro P; intro h0; intro hs; intro t; induction t with | stop | sup f ih; exact h0; exact hs f ih" ])
  , ("場合が 0 個の型",
      [ "theorem ex_falso : (a : Nat) → (e : Empty) → LEq Nat a zero := by intro a; intro e; induction e" ])
  , ("データを作る",
      [ "def double : Nat → Nat := by intro n; induction n with | zero | succ k r; exact zero; exact succ (succ r)"
      , "theorem four : LEq Nat (double (succ (succ zero))) (succ (succ (succ (succ zero)))) := fun (P : Nat → Prop) (h : P (double (succ (succ zero)))) => h" ]) ]

/-- 偽の主張。どれも受け付けてはいけない -/
def negatives : List (String × List String) :=
  [ ("Q k を P k 抜きで使う",
      [ "theorem bad1 : (P : Nat → Prop) → (Q : Nat → Prop) → (P zero → Q zero) → ((k : Nat) → Q k → P (succ k) → Q (succ k)) → (n : Nat) → P n → Q n := by intro P; intro Q; intro h0; intro hs; intro n; intro h; induction n with | zero | succ k ih; exact h0 h; exact hs k ih h" ])
  , ("b = 0 から a = 0",
      [ "theorem bad2 : (a : Nat) → (b : Nat) → LEq Nat b zero → (n : Nat) → LEq Nat a zero := by intro a; intro b; intro hb; intro n; induction n with | zero | succ k ih; exact hb; exact hb" ])
  , ("全ての n が 0",
      [ "theorem bad3 : (n : Nat) → LEq Nat n zero := by intro n; induction n with | zero | succ k ih; intro P; intro h; exact h; exact ih" ])
  , ("Prop の 2 択から 0 = 1",
      [ "def pick : TwoP → Nat := by intro h; induction h with | lft | rgt; exact zero; exact succ zero"
      , "theorem irrel : (a : TwoP) → (b : TwoP) → LEq Nat (pick a) (pick b) := fun (a : TwoP) (b : TwoP) (P : Nat → Prop) (h : P (pick a)) => h"
      , "theorem bad4 : LEq Nat zero (succ zero) := irrel lft rgt" ])
  , ("全ての木は leaf（節の場合を書かない）",
      [ "theorem bad5 : (t : Tree) → LEq Tree t leaf := by intro t; induction t with | leaf | node l v r ihl ihr; intro P; intro h; exact h" ]) ]

/-- 偽ではないが、失敗するはずのもの -/
def fails : List (String × List String) :=
  [ ("generalizing を忘れる", natLib ++ sizeLib ++ [accThm ""])
  , ("変数でないもの",
      natLib.take 2 ++
      [ "theorem no2 : (a : Nat) → (b : Nat) → LEq Nat (add zero (add a b)) (add a b) := by intro a; intro b; induction (add a b) with | zero | succ k ih; exact add_zero zero; rw [add_succ, ih]" ])
  , ("帰納型でない変数",
      [ "theorem no3 : (f : Nat → Nat) → LEq (Nat → Nat) f f := by intro f; induction f" ])
  , ("Prop の 2 択から数を作る",
      [ "def no4 : TwoP → Nat := by intro h; induction h with | lft | rgt; exact zero; exact succ zero" ])
  , ("ゴールに決まっていない穴がある",
      [ "axiom trans : (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat a b → LEq Nat b c → LEq Nat a c"
      , "theorem no5 : (n : Nat) → LEq Nat n n := by intro n; apply trans n _ n; induction n" ]) ]

def why (m : IndMutant) (kernel : Bool) (src : List String) : String :=
  match runSurface m kernel src with
  | .ok _ => "通った"
  | .error e => e

def names (want : Bool) (m : IndMutant) (kernel : Bool) (ts : List (String × List String)) : String :=
  let l := ts.filterMap fun (n, src) => if (why m kernel src = "通った") = want then some n else none
  if l.isEmpty then "-" else " / ".intercalate l

def showDef (src : List String) (n : String) : String :=
  match runSurface .correct true src with
  | .ok st => (((st.env.get? n).bind (·.value)).map («show» [])).getD "無い"
  | .error e => e

def mname (m : IndMutant) : String := ((reprStr m).splitOn ".").getLastD ""

def allMutants : List IndMutant :=
  [.correct, .noRevert, .hypChanged, .noShift, .ihSelf, .dropCase, .noElimCheck, .propRec]

#eval do
  for m in allMutants do
    IO.println (mname m)
    IO.println s!"  カーネルあり: 合格させるテストで落ちた: {names false m true positives}"
    IO.println s!"  カーネルなし: 合格させるテストで落ちた: {names false m false positives}"
    IO.println s!"  カーネルあり: 偽の主張で通った: {names true m true negatives}"
    IO.println s!"  カーネルなし: 偽の主張で通った: {names true m false negatives}"
    IO.println s!"  カーネルあり: 失敗するはずのもので通った: {names true m true fails}"
    IO.println s!"  カーネルなし: 失敗するはずのもので通った: {names true m false fails}"
  IO.println "拒まれ方（正しい版）"
  for (n, src) in negatives ++ fails do
    IO.println s!"  {n}: {why .correct true src}"
  IO.println "拒まれ方（壊した版で、カーネルなしなら通る偽の主張）"
  for m in allMutants do
    for (n, src) in negatives do
      if why m false src = "通った" then
        IO.println s!"  {mname m}: {n}: {why m true src}"
  IO.println "作られた項"
  IO.println ("  mirror: " ++ showDef mirrorLib "mirror")
  IO.println ("  zero_add: " ++ showDef (natLib.take 3) "zero_add")
  IO.println ("  allZ_mirror: " ++ showDef (mirrorLib ++ allZLib ++ [allZThm]) "allZ_mirror")

end MiniLean.Induction
