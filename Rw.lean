import Surface
/-
Lean のサブセットの外側に、タクティク rw を足す（2026-12-24）。
実行（このファイルのあるディレクトリで。Surface.lean を 1 度コンパイルして読み込む）:
  D=$(mktemp -d); lean -o $D/Surface.olean Surface.lean; LEAN_PATH=$D lean Rw.lean
Python 版: rw.py

カーネル・パーサ・穴・単一化・エラボレータは step6（Surface.lean）のものをそのまま使い、書き写さない。
step6 のタクティクの型 Tac に場合を足せないので、タクティクの実行（runTacs）と宣言（elabDecl）だけは、
rw の場合を足した形でここに書き直した。この外側は信じない部分なので、step6 と同じく partial def で書いた。
-/

namespace MiniLean.Rw
open MiniLean.Surface

def E : EMutant := .correct   -- step6 の部分は壊さない

/-! ## 1. 構文: rw [h1, ← h2, …] -/

inductive RTac where
  | old (t : Tac)
  | rw (rules : List (Bool × Syn))   -- (← が付いているか, 等式)

partial def splitComma (ts : List Tok) : List (List Tok) :=
  match ts.span (· ≠ .sym ",") with
  | (a, []) => [a]
  | (a, _ :: r) => a :: splitComma r

def parseRule : List Tok → Except String (Bool × Syn)
  | .sym "←" :: r => do pure (true, ← parseAll r)
  | ts => do pure (false, ← parseAll ts)

def parseTac (ts : List Tok) : Except String RTac :=
  match ts with
  | .id "rw" :: .sym "[" :: r =>
    if r.getLast? = some (.sym "]") then .rw <$> (splitComma r.dropLast).mapM parseRule
    else .error "rw の ] が要る"
  | _ => .old <$> Surface.parseTac ts

/-- by の前までは step6 のパーサ。by の後だけ、rw を知っているパーサで読む -/
def parseDecl (s : String) : Except String (SDecl × Option (List RTac)) := do
  match (tokenize s.toList).span (· ≠ .id "by") with
  | (_, []) => pure (← Surface.parseDecl s, none)
  | (_, _ :: r) =>
    let d ← Surface.parseDecl ((s.splitOn ":= by").getD 0 "")
    pure (d, some (← (splitSemi r).mapM parseTac))

/-! ## 2. わざと壊す場所（変異） -/

inductive RwMutant where
  | correct
  | absNoShift     -- 抜き出すとき、外の変数の番号を 1 つずらし忘れる
  | ignoreBinder   -- 束縛の中に入ったことを忘れて、番号をそのまま比べる
  | headOnly       -- 頭の名前と引数の数だけ見て、引数を比べない
  | notFoundOk     -- 書き換える所が無くても成功にする
  | flipped        -- 等しさの向きを取り違えて、項を組み立てる
  | noMotiveCheck  -- 抜き出した述語に型が付くかを確かめない
  | rflNoCheck     -- 書き換えた後、両辺を比べずに反射律で閉じる
  deriving DecidableEq, Repr

/-! ## 3. 抜き出し: t の中の p を、新しい変数に置き換える -/

/-- c 重の束縛の中から見て、番号が c 以上 c + k 未満の変数が出るか -/
def hasLoose (k c : Nat) : Term → Bool
  | .var i => c ≤ i && i < c + k
  | .pi a b | .lam a b => hasLoose k c a || hasLoose k (c + 1) b
  | .app f x => hasLoose k c f || hasLoose k c x
  | _ => false

/-- 頭の名前と引数の数が合うときだけ、単一化する。外れたら、埋めた穴を戻す -/
def «matches» (r : RwMutant) (ctx : List Term) (p t : Term) : M Bool := do
  let p ← instM p
  let (hp, ps) := spine p
  let (ht, ts) := spine t
  if hp ≠ ht || ps.length ≠ ts.length then return false
  if r = .headOnly then return true
  let saved ← get
  if ← unify E ctx p t then return true
  set saved
  return false

/-- k は、いま入っている束縛の数。返すのは、抜き出した項と、1 つでも見つかったか -/
partial def kabs (r : RwMutant) (ctx : List Term) (p : Term) (k : Nat) (t : Term) : M (Term × Bool) := do
  let hit ←
    if r = .ignoreBinder then «matches» r ctx p t
    else if hasLoose k 0 t then pure false
    else «matches» r ctx p (shift (-(k : Int)) 0 t)
  if hit then return (.var k, true)
  match t with
  | .var i => return (.var (if i < k || r = .absNoShift then i else i + 1), false)
  | .pi a b =>
    let (a', fa) ← kabs r ctx p k a
    let (b', fb) ← kabs r ctx p (k + 1) b
    return (.pi a' b', fa || fb)
  | .lam a b =>
    let (a', fa) ← kabs r ctx p k a
    let (b', fb) ← kabs r ctx p (k + 1) b
    return (.lam a' b', fa || fb)
  | .app f x =>
    let (f', ff) ← kabs r ctx p k f
    let (x', fx) ← kabs r ctx p k x
    return (.app f' x', ff || fx)
  | _ => return (t, false)

/-! ## 4. rw の 1 歩 -/

structure EqInfo where
  e : Term           -- 等しさの証明（∀ の引数には穴が入っている）
  ty : Term          -- LEq A a b の A
  lhs : Term
  rhs : Term
  holes : List Nat   -- 作った穴

/-- e : ∀ …, LEq A a b の ∀ を穴で開く -/
partial def openEq (ctx : List (String × Term)) (e te : Term) : M EqInfo := do
  let te ← instM te
  match spine te, te with
  | (.const "LEq" _, [A, a, b]), _ => pure ⟨e, A, a, b, []⟩
  | _, .pi x b =>
    let k ← newMVar ctx x
    let i ← openEq ctx (.app e (mvTerm k)) (inst b (mvTerm k))
    pure { i with holes := k :: i.holes }
  | _, _ => throw "等しさではない"

/-- ゴール g を 1 回書き換える。新しいゴールと、∀ の引数の穴を返す -/
def rewrite (r : RwMutant) (g : Nat) (rev : Bool) (s : Syn) : M (Nat × List Nat) := do
  let d ← getMVar g
  let ctx ← d.ctx.mapM fun p => instM p.2
  let G ← instM d.type
  let env := (← get).env
  if (← sortOf (← liftE (inferOnly .correct env fuel ctx G))) ≠ 0 then throw "ゴールが命題ではない"
  let (e, te) ← elabTerm E d.ctx s none
  let q ← openEq d.ctx e te
  let (old, new) := if rev then (q.rhs, q.lhs) else (q.lhs, q.rhs)
  if (isMVar (spine (← instM old)).1).isSome then throw "左辺が穴なので、どこにでも合ってしまう"
  let (Gx, found) ← kabs r ctx old 0 G
  if !found && r ≠ .notFoundOk then throw "書き換える所が無い"
  let e ← instM q.e
  let A ← instM q.ty
  let new ← instM new
  let motive := Term.lam A Gx
  if r ≠ .noMotiveCheck && !hasMVar motive then
    if let .error _ := infer .correct env fuel ctx motive then throw "抜き出した述語に型が付かない"
  let g' ← newMVar d.ctx (inst Gx new)
  if rev != (r = .flipped) then
    -- e : P a → P b。P := λ x, G[x] で、G[a] から G[b] を作る
    assign g (ap e [motive, mvTerm g'])
  else
    -- P := λ x, (G[x] → G) で、G → G から G[b] → G を作る
    assign g (ap e [.lam A (.pi Gx (shift 2 0 G)), .lam G (.var 0), mvTerm g'])
  pure (g', q.holes)

/-- ゴールが LEq A a a の形（字面が同じ）なら、反射律 λ P h, h で閉じる -/
def closeRfl (r : RwMutant) (g : Nat) : M Bool := do
  match spine (← instM (← getMVar g).type) with
  | (.const "LEq" _, [A, a, b]) =>
    if a = b || r = .rflNoCheck then
      assign g (.lam (arr A P0) (.lam (.app (.var 0) (shift 1 0 a)) (.var 0)))
      pure true
    else pure false
  | _ => pure false

def runRw (r : RwMutant) (g : Nat) (rules : List (Bool × Syn)) : M (List Nat) := do
  let mut g := g
  let mut ks : List Nat := []
  for (rev, s) in rules do
    let (g', k) ← rewrite r g rev s
    g := g'
    ks := ks ++ k
  let rest ← ks.filterM fun k => do return (← getMVar k).val.isNone
  if ← closeRfl r g then pure rest else pure (g :: rest)

/-! ## 5. タクティクと宣言（step6 に rw の場合を足したもの） -/

partial def runTacs (r : RwMutant) (goals : List Nat) : List RTac → M Unit
  | [] => if goals.isEmpty then pure () else throw "ゴールが残っている"
  | tac :: rest => do
    match goals with
    | [] => throw "ゴールが無い"
    | g :: gs =>
      let d ← getMVar g
      match tac with
      | .old (.intro x) =>
        match ← whnfE d.type with
        | .pi a b =>
          let g' ← newMVar ((x, a) :: d.ctx) b
          assign g (.lam a (mvTerm g'))
          runTacs r (g' :: gs) rest
        | _ => throw "intro できない"
      | .old (.exact s) =>
        assign g (← elabCheck E d.ctx s d.type)
        runTacs r gs rest
      | .old (.apply s) =>
        let (f, tf) ← elabTerm E d.ctx s none
        let ks ← applyLoop E g d f tf 10
        let open_ ← ks.filterM fun k => do return (← getMVar k).val.isNone
        runTacs r (open_ ++ gs) rest
      | .rw rules => runTacs r ((← runRw r g rules) ++ gs) rest

def elabDecl (r : RwMutant) (kernel : Bool) (d : SDecl) (tacs? : Option (List RTac)) : M Unit := do
  let (ty, tty) ← elabTerm E [] d.type none
  let _ ← sortOf tty
  let v? ← match tacs?, d.body with
    | some ts, _ => do
      let g ← newMVar [] ty
      runTacs r [g] ts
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

def runSurface (r : RwMutant) (kernel : Bool) (src : List String) : Except String St := do
  let env ← runProgram .correct prelude
  let act : M Unit := src.forM fun line => do
    let (d, tacs?) ← liftE (parseDecl line)
    elabDecl r kernel d tacs?
  let (_, st) ← act.run ⟨env, [], [], 0⟩
  pure st

/-! ## 6. テスト -/

def positives : List (String × List String) :=
  [ ("0 + n = n",
      [ "theorem add_succ : (m : Nat) → (n : Nat) → LEq Nat (add m (succ n)) (succ (add m n)) := fun (m : Nat) (n : Nat) (P : Nat → Prop) (h : P (add m (succ n))) => h"
      , "theorem base : LEq Nat (add zero zero) zero := fun (P : Nat → Prop) (h : P zero) => h"
      , "theorem step : (k : Nat) → LEq Nat (add zero k) k → LEq Nat (add zero (succ k)) (succ k) := by intro k; intro ih; rw [add_succ, ih]"
      , "theorem zero_add : (n : Nat) → LEq Nat (add zero n) n := by intro n; exact Nat.rec (fun (n : Nat) => LEq Nat (add zero n) n) base step n" ])
  , ("推移律",
      [ "theorem trans : (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat a b → LEq Nat b c → LEq Nat a c := by intro a; intro b; intro c; intro h1; intro h2; rw [h1]; exact h2" ])
  , ("対称律",
      [ "theorem symm : (a : Nat) → (b : Nat) → LEq Nat a b → LEq Nat b a := by intro a; intro b; intro h; rw [h]" ])
  , ("逆向き",
      [ "theorem symm2 : (a : Nat) → (b : Nat) → LEq Nat a b → LEq Nat b a := by intro a; intro b; intro h; rw [← h]" ])
  , ("2 か所とも書き換える",
      [ "theorem two : (f : Nat → Nat → Nat) → (a : Nat) → (b : Nat) → LEq Nat a b → LEq Nat (f a a) (f b b) := by intro f; intro a; intro b; intro h; rw [h]" ])
  , ("∀ の引数は最初の所で決まる",
      [ "theorem first : (f : Nat → Nat) → (a : Nat) → (b : Nat) → ((x : Nat) → LEq Nat (f x) x) → LEq Nat a b → LEq Nat (f a) (f b) := by intro f; intro a; intro b; intro h; intro h2; rw [h]; rw [h]; exact h2" ])
  , ("束縛の中でも、束縛の変数を含まなければ",
      [ "theorem under : (a : Nat) → (b : Nat) → LEq Nat a b → (x : Nat) → LEq Nat (add a x) (add b x) := by intro a; intro b; intro h; rw [h]; intro x; intro P; intro p; exact p" ])
  , ("条件付きの等式",
      [ "theorem cond : (Q : Prop) → (a : Nat) → (b : Nat) → (Q → LEq Nat a b) → Q → LEq Nat a b := by intro Q; intro a; intro b; intro h; intro q; rw [h]; exact q" ])
  ]

/-- 偽の主張。どれも受け付けてはいけない -/
def negatives : List (String × List String) :=
  [ ("a = b から a = c",
      [ "theorem bad1 : (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat a b → LEq Nat a c := by intro a; intro b; intro c; intro h; rw [h]" ])
  , ("a = b と b = d から a = c",
      [ "theorem bad2 : (a : Nat) → (b : Nat) → (c : Nat) → (d : Nat) → LEq Nat a b → LEq Nat b d → LEq Nat a c := by intro a; intro b; intro c; intro d; intro h; intro h2; rw [h]; exact h2" ])
  , ("e = d から、全ての x が d に等しい",
      [ "theorem bad3 : (d : Nat) → (e : Nat) → LEq Nat e d → (x : Nat) → (y : Nat) → LEq Nat x d := by intro d; intro e; intro h; rw [h]; intro x; intro y; intro P; intro p; exact p" ])
  , ("f a = c から f b = c",
      [ "theorem bad4 : (f : Nat → Nat) → (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat (f a) c → LEq Nat (f b) c := by intro f; intro a; intro b; intro c; intro h; rw [h]" ])
  ]

/-- 偽ではないが、rw が失敗するはずのもの -/
def fails : List (String × List String) :=
  [ ("書き換える所が無い",
      [ "theorem no1 : (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat a b → LEq Nat c c := by intro a; intro b; intro c; intro h; rw [h]" ])
  , ("束縛の変数を含む所",
      [ "theorem no2 : (f : Nat → Nat) → ((x : Nat) → LEq Nat (f x) x) → (y : Nat) → LEq Nat (f y) y := by intro f; intro h; rw [h]; intro y; intro P; intro p; exact p" ])
  , ("述語に型が付かない",
      [ "axiom T : Nat → Type"
      , "axiom F : (n : Nat) → T n → Prop"
      , "theorem no3 : (a : Nat) → (b : Nat) → (v : T a) → LEq Nat a b → F a v → F a v := by intro a; intro b; intro v; intro h; rw [h]; intro p; exact p" ])
  ]

def wider : List String :=
  [ "def two : Nat := succ (succ zero)"
  , "theorem wider : (f : Nat → Nat) → (c : Nat) → LEq Nat (f (succ (succ zero))) c → LEq Nat (f two) c := by intro f; intro c; intro h; rw [h]" ]

def why (r : RwMutant) (kernel : Bool) (src : List String) : String :=
  match runSurface r kernel src with
  | .ok _ => "通った"
  | .error e => e

def accepted (r : RwMutant) (kernel : Bool) (src : List String) : Bool :=
  (runSurface r kernel src).isOk

def names (want : Bool) (r : RwMutant) (kernel : Bool) (ts : List (String × List String)) : String :=
  let l := ts.filterMap fun (n, src) => if accepted r kernel src = want then some n else none
  if l.isEmpty then "-" else " / ".intercalate l

/-! ## 7. 項を読める形で表示する -/

partial def fresh (used : List String) (base : String) (k : Nat := 0) : String :=
  let n := if k = 0 then base else s!"{base}{k}"
  if used.contains n then fresh used base (k + 1) else n

partial def «show» (ns : List String) : Term → String
  | .var i => (ns[i]?).getD s!"#{i}"
  | .sort u => if u = 0 then "Prop" else "Type"
  | .const n _ => n
  | .pi a b =>
    if !hasLoose 1 0 b then s!"({«show» ns a} → {«show» ("_" :: ns) b})"
    else
      let x := fresh ns "x"
      s!"(({x} : {«show» ns a}) → {«show» (x :: ns) b})"
  | .lam a b =>
    let x := fresh ns "x"
    s!"(fun ({x} : {«show» ns a}) => {«show» (x :: ns) b})"
  | t@(.app _ _) =>
    let (f, xs) := spine t
    "(" ++ " ".intercalate ((f :: xs).map («show» ns)) ++ ")"

def allMutants : List RwMutant :=
  [.correct, .absNoShift, .ignoreBinder, .headOnly, .notFoundOk, .flipped, .noMotiveCheck, .rflNoCheck]

#eval do
  for r in allMutants do
    IO.println (((reprStr r).splitOn ".").getLastD "")
    IO.println s!"  カーネルあり: 合格させるテストで落ちた: {names false r true positives}"
    IO.println s!"  カーネルなし: 合格させるテストで落ちた: {names false r false positives}"
    IO.println s!"  カーネルあり: 偽の主張で通った: {names true r true negatives}"
    IO.println s!"  カーネルなし: 偽の主張で通った: {names true r false negatives}"
    IO.println s!"  カーネルあり: rw が失敗するはずのもので通った: {names true r true fails}"
    IO.println s!"  カーネルなし: rw が失敗するはずのもので通った: {names true r false fails}"
  IO.println "拒まれ方（正しい版）"
  for (n, src) in negatives ++ fails do
    IO.println s!"  {n}: {why .correct true src}"
  -- 本物の rw より広く合う所: 引数は、定義 two を開けば同じなら合う
  IO.println "本物との違い: LEq Nat (f 2) c で、f two を書き換える"
  IO.println s!"  {why .correct true wider}"
  -- 通し例: step の証明の項
  IO.println "step の項"
  match runSurface .correct true (positives.getD 0 ("", [])).2 with
  | .ok st => IO.println ("  " ++ (((st.env.get? "step").bind (·.value)).map («show» [])).getD "無い")
  | .error e => IO.println e

end MiniLean.Rw
