import Rw
/-
Lean のサブセットの外側に、タクティク simp を足す（2026-12-24）。
実行（このファイルのあるディレクトリで。Surface.lean と Rw.lean を 1 度コンパイルして読み込む）:
  D=$(mktemp -d); lean -o $D/Surface.olean Surface.lean; LEAN_PATH=$D lean -o $D/Rw.olean Rw.lean; LEAN_PATH=$D lean Simp.lean
Python 版: simp.py

rw（Rw.lean）の抜き出しを使って、simp [h1, h2, …] を足す。渡した等式だけを使う（本物の simp only に当たる）。
合う所を探すのは、step6 の単一化ではなく、ここに書いた一方向の照合（pmatch）を使う。理由は 3 節。
-/

namespace MiniLean.Simp
open MiniLean.Surface MiniLean.Rw

/-! ## 1. 構文: simp [h1, h2, …] -/

inductive STac where
  | old (t : RTac)
  | simp (rules : List Syn)

def parseTac (ts : List Tok) : Except String STac :=
  match ts with
  | .id "simp" :: .sym "[" :: r =>
    if r.getLast? = some (.sym "]") then .simp <$> (splitComma r.dropLast).mapM parseAll
    else .error "simp の ] が要る"
  | _ => .old <$> Rw.parseTac ts

def parseDecl (s : String) : Except String (SDecl × Option (List STac)) := do
  match (tokenize s.toList).span (· ≠ .id "by") with
  | (_, []) => pure (← Surface.parseDecl s, none)
  | (_, _ :: r) =>
    let d ← Surface.parseDecl ((s.splitOn ":= by").getD 0 "")
    pure (d, some (← (splitSemi r).mapM parseTac))

/-! ## 2. わざと壊す場所（変異）と設定 -/

inductive SimpMutant where
  | correct
  | noHoleShift    -- 束縛の中で見つけた項を、番号を直さずに穴に入れる（step6 の単一化と同じ誤り）
  | nonLinear      -- 同じ穴が 2 度目に出たとき、1 度目と比べない
  | condSkip       -- 条件を示さずに、条件付きの等式を当てる
  | noOrder        -- 並べ替えの等式を、小さくなるかを見ずに当てる
  | backwards      -- 右から左に当てる
  | noProgressOk   -- 何も進まなくても成功にする
  deriving DecidableEq, Repr

structure Cfg where
  m : SimpMutant := .correct
  limit : Nat := 40   -- 歩数の上限

/-! ## 3. 一方向の照合: 等式の左辺 p の穴だけを埋めて、t に合わせる -/

/-- 穴を中身に置き換える。k 重の束縛の中では、中身の番号を k だけずらす（step6 の instM はずらさない） -/
partial def instS (m : SimpMutant) (k : Nat) (t : Term) : M Term := do
  match t with
  | .const _ _ =>
    match isMVar t with
    | none => pure t
    | some j =>
      match (← getMVar j).val with
      | none => pure t
      | some v =>
        let v ← instS m 0 v
        pure (if m = .noHoleShift then v else shift k 0 v)
  | .pi a b => return .pi (← instS m k a) (← instS m (k + 1) b)
  | .lam a b => return .lam (← instS m k a) (← instS m (k + 1) b)
  | .app f x => return .app (← instS m k f) (← instS m k x)
  | _ => pure t

/-- k は、左辺の中で入った束縛の数。穴に入れるのは、その束縛の変数を含まない項だけ -/
partial def pmatch (m : SimpMutant) (k : Nat) (p t : Term) : M Bool := do
  match isMVar p with
  | some j =>
    if (← getMVar j).val.isSome then
      return m = .nonLinear || (← instS m k p) = t
    if m = .noHoleShift then
      assign j t
      return true
    if hasLoose k 0 t then return false
    assign j (shift (-(k : Int)) 0 t)
    return true
  | none =>
    match p, t with
    | .pi a b, .pi a' b' | .lam a b, .lam a' b' =>
      if ← pmatch m k a a' then pmatch m (k + 1) b b' else pure false
    | .app f x, .app f' x' =>
      if ← pmatch m k f f' then pmatch m k x x' else pure false
    | _, _ => return p = t

/-! ## 4. 並べ替えの等式と、項の順序 -/

/-- 両辺が、穴の並びだけ違うか（a + b = b + a の形か） -/
partial def isPerm (a b : Term) : Bool :=
  if (isMVar a).isSome && (isMVar b).isSome then true
  else match a, b with
    | .pi x y, .pi x' y' | .lam x y, .lam x' y' | .app x y, .app x' y' => isPerm x x' && isPerm y y'
    | _, _ => a = b

def size : Term → Nat
  | .pi a b | .lam a b | .app a b => size a + size b + 1
  | _ => 1

def rank : Term → Nat
  | .var _ => 0
  | .sort _ => 1
  | .const _ _ => 2
  | .app _ _ => 3
  | .lam _ _ => 4
  | .pi _ _ => 5

/-- 大きさ、形、中身の順に比べる -/
partial def lt (a b : Term) : Bool :=
  if size a ≠ size b then size a < size b
  else if rank a ≠ rank b then rank a < rank b
  else match a, b with
    | .var i, .var j => i > j   -- 番号の大きい（先に置いた）変数を前にする
    | .sort u, .sort v => u < v
    | .const n u, .const n' v => decide (n < n') || (n = n' && u < v)
    | .app x y, .app x' y' | .lam x y, .lam x' y' | .pi x y, .pi x' y' => lt x x' || (x = x' && lt y y')
    | _, _ => false

/-! ## 5. simp の 1 歩と、繰り返し -/

def ctxOf (d : MVarDecl) : M (List Term) := d.ctx.mapM fun p => instM p.2

/-- 渡されたものの中に、ty そのものの証明があるか -/
def factProof (d : MVarDecl) (rules : List Syn) (ty : Term) : M (Option Term) := do
  for s in rules do
    let (e, te) ← elabTerm E d.ctx s none
    if (← instM te) = ty then return some e
  return none

/-- 両辺が同じか、渡されたものがゴールそのものなら閉じる -/
def close (g : Nat) (rules : List Syn) : M Bool := do
  if ← closeRfl .correct g then return true
  let d ← getMVar g
  match ← factProof d rules (← instM d.type) with
  | some p => assign g p; return true
  | none => return false

def showGoal (g : Nat) : M String := do
  let d ← getMVar g
  return «show» (d.ctx.map (·.1)) (← instM d.type)

mutual

/-- 決まった穴は型を確かめ、残った穴は、命題なら条件として示す -/
partial def holesOk (c : Cfg) (depth : Nat) (d : MVarDecl) (rules : List Syn) (ks : List Nat) : M Bool := do
  let ctx ← ctxOf d
  for k in ks do
    let h ← getMVar k
    let ty ← instS c.m 0 h.type
    let env := (← get).env
    match h.val with
    | some v =>
      if hasMVar ty then return false
      if !(← unify E ctx (← liftE (inferOnly .correct env fuel ctx (← instS c.m 0 v))) ty) then return false
    | none =>
      if hasMVar ty then return false
      if (← sortOf (← liftE (inferOnly .correct env fuel ctx ty))) ≠ 0 then return false
      if c.m = .condSkip then assign k (.const "intro" 0)
      else if !(← discharge c depth d rules k ty) then return false
  return true

/-- 条件 ty を simp 自身で示して、穴 k を埋める -/
partial def discharge (c : Cfg) (depth : Nat) (d : MVarDecl) (rules : List Syn) (k : Nat) (ty : Term) : M Bool := do
  if depth = 0 then return false
  let g ← newMVar d.ctx ty
  let closed ← try pure (← runSimp c (depth - 1) g rules).isEmpty catch _ => pure false
  if !closed then return false
  assign k (← instM (mvTerm g))
  return true

/-- 外側から順に、左辺に合って、順序と条件も通る所を探す。見つかれば穴が埋まる -/
partial def findAt (c : Cfg) (depth : Nat) (d : MVarDecl) (rules : List Syn) (old new : Term) (ks : List Nat)
    (k : Nat) (t : Term) : M Bool := do
  if !hasLoose k 0 t then
    let saved ← get
    if ← pmatch c.m 0 old (shift (-(k : Int)) 0 t) then
      let o ← instS c.m 0 old
      let n ← instS c.m 0 new
      if o ≠ n && (c.m = .noOrder || !isPerm old new || lt n o) then
        if ← holesOk c depth d rules ks then return true
    set saved
  match t with
  | .app f x =>
    if ← findAt c depth d rules old new ks k f then return true
    findAt c depth d rules old new ks k x
  | .pi a b | .lam a b =>
    if ← findAt c depth d rules old new ks k a then return true
    findAt c depth d rules old new ks (k + 1) b
  | _ => return false

/-- 等式を渡された順に試し、当たった 1 本で 1 回書き換える。新しいゴールを返す -/
partial def step (c : Cfg) (depth : Nat) (g : Nat) (rules : List Syn) : M (Option Nat) := do
  let d ← getMVar g
  let ctx ← ctxOf d
  let G ← instM d.type
  for s in rules do
    let saved ← get
    let (e, te) ← elabTerm E d.ctx s none
    -- 等しさでないものは、条件を示すときだけ使う
    let some q ← (try some <$> openEq d.ctx e te catch _ => pure none) | set saved; continue
    let (old, new) := if c.m = .backwards then (q.rhs, q.lhs) else (q.lhs, q.rhs)
    if (isMVar (spine old).1).isNone then
      if ← findAt c depth d rules old new q.holes 0 G then
        let e ← instS c.m 0 q.e
        let A ← instS c.m 0 q.ty
        let old ← instS c.m 0 old
        let new ← instS c.m 0 new
        let (Gx, _) ← kabs .correct ctx old 0 G
        if (infer .correct (← get).env fuel ctx (.lam A Gx)).isOk then
          let g' ← newMVar d.ctx (inst Gx new)
          if c.m = .backwards then assign g (ap e [.lam A Gx, mvTerm g'])
          else assign g (ap e [.lam A (.pi Gx (shift 2 0 G)), .lam G (.var 0), mvTerm g'])
          return some g'
    set saved
  return none

/-- 閉じたら []、進んで残ったら [新しいゴール]、何も進まなければ失敗 -/
partial def runSimp (c : Cfg) (depth : Nat) (g : Nat) (rules : List Syn) (n : Nat := 0) : M (List Nat) := do
  if n > c.limit then throw ("歩数の上限: " ++ (← showGoal g))
  if ← close g rules then return []
  match ← step c depth g rules with
  | some g' => runSimp c depth g' rules (n + 1)
  | none =>
    if n > 0 || c.m = .noProgressOk then return [g]
    throw "simp が何も進めない"

end

/-! ## 6. タクティクと宣言（rw に simp の場合を足したもの） -/

partial def runTacs (c : Cfg) (goals : List Nat) : List STac → M Unit
  | [] => do
    match goals with
    | [] => pure ()
    | g :: _ => throw ("ゴールが残っている: " ++ (← showGoal g))
  | tac :: rest => do
    match goals with
    | [] => throw "ゴールが無い"
    | g :: gs =>
      let d ← getMVar g
      match tac with
      | .old (.old (.intro x)) =>
        match ← whnfE d.type with
        | .pi a b =>
          let g' ← newMVar ((x, a) :: d.ctx) b
          assign g (.lam a (mvTerm g'))
          runTacs c (g' :: gs) rest
        | _ => throw "intro できない"
      | .old (.old (.exact s)) =>
        assign g (← elabCheck E d.ctx s d.type)
        runTacs c gs rest
      | .old (.old (.apply s)) =>
        let (f, tf) ← elabTerm E d.ctx s none
        let ks ← applyLoop E g d f tf 10
        let open_ ← ks.filterM fun k => do return (← getMVar k).val.isNone
        runTacs c (open_ ++ gs) rest
      | .old (.rw rules) => runTacs c ((← runRw .correct g rules) ++ gs) rest
      | .simp rules => runTacs c ((← runSimp c 2 g rules) ++ gs) rest

def elabDecl (c : Cfg) (kernel : Bool) (d : SDecl) (tacs? : Option (List STac)) : M Unit := do
  let (ty, tty) ← elabTerm E [] d.type none
  let _ ← sortOf tty
  let v? ← match tacs?, d.body with
    | some ts, _ => do
      let g ← newMVar [] ty
      runTacs c [g] ts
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

def runSurface (c : Cfg) (kernel : Bool) (src : List String) : Except String St := do
  let env ← runProgram .correct prelude
  let act : M Unit := src.forM fun line => do
    let (d, tacs?) ← liftE (parseDecl line)
    elabDecl c kernel d tacs?
  let (_, st) ← act.run ⟨env, [], [], 0⟩
  pure st

/-! ## 7. テスト -/

def positives : List (String × List String) :=
  [ ("通し例と、足し算の交換律の証明",
      [ "theorem add_zero : (m : Nat) → LEq Nat (add m zero) m := fun (m : Nat) (P : Nat → Prop) (h : P m) => h"
      , "theorem add_succ : (m : Nat) → (n : Nat) → LEq Nat (add m (succ n)) (succ (add m n)) := fun (m : Nat) (n : Nat) (P : Nat → Prop) (h : P (add m (succ n))) => h"
      , "theorem zero_step : (k : Nat) → LEq Nat (add zero k) k → LEq Nat (add zero (succ k)) (succ k) := by intro k; intro ih; simp [add_succ, ih]"
      , "theorem zero_add : (n : Nat) → LEq Nat (add zero n) n := by intro n; exact Nat.rec (fun (n : Nat) => LEq Nat (add zero n) n) (add_zero zero) zero_step n"
      , "theorem succ_base : (m : Nat) → LEq Nat (add (succ m) zero) (succ (add m zero)) := by intro m; simp [add_zero]"
      , "theorem succ_step : (m : Nat) → (k : Nat) → LEq Nat (add (succ m) k) (succ (add m k)) → LEq Nat (add (succ m) (succ k)) (succ (add m (succ k))) := by intro m; intro k; intro ih; simp [add_succ, ih]"
      , "theorem succ_add : (m : Nat) → (n : Nat) → LEq Nat (add (succ m) n) (succ (add m n)) := by intro m; intro n; exact Nat.rec (fun (n : Nat) => LEq Nat (add (succ m) n) (succ (add m n))) (succ_base m) (succ_step m) n"
      , "theorem comm_base : (m : Nat) → LEq Nat (add m zero) (add zero m) := by intro m; simp [add_zero, zero_add]"
      , "theorem comm_step : (m : Nat) → (k : Nat) → LEq Nat (add m k) (add k m) → LEq Nat (add m (succ k)) (add (succ k) m) := by intro m; intro k; intro ih; simp [add_succ, succ_add, ih]"
      , "theorem add_comm : (m : Nat) → (n : Nat) → LEq Nat (add m n) (add n m) := by intro m; intro n; exact Nat.rec (fun (n : Nat) => LEq Nat (add m n) (add n m)) (comm_base m) (comm_step m) n"
      , "theorem ex1 : (a : Nat) → (b : Nat) → LEq Nat (add (add zero a) (add zero b)) (add b a) := by intro a; intro b; simp [zero_add, add_comm]" ])
  , ("足し算の並べ替え",
      [ "theorem ac : ((x : Nat) → (y : Nat) → (z : Nat) → LEq Nat (add (add x y) z) (add x (add y z))) → ((m : Nat) → (n : Nat) → LEq Nat (add m n) (add n m)) → ((x : Nat) → (y : Nat) → (z : Nat) → LEq Nat (add x (add y z)) (add y (add x z))) → (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat (add c (add b a)) (add (add a b) c) := by intro assoc; intro comm; intro left; intro a; intro b; intro c; simp [assoc, comm, left]" ])
  , ("進んだがゴールが残る",
      [ "theorem rest : (f : Nat → Nat) → (a : Nat) → (b : Nat) → ((x : Nat) → LEq Nat (f x) x) → LEq Nat a b → LEq Nat (f a) (f b) := by intro f; intro a; intro b; intro h; intro h2; simp [h]; exact h2" ])
  , ("条件を、渡した仮定で示す",
      [ "theorem cond : (Q : Prop) → (a : Nat) → (b : Nat) → (Q → LEq Nat a b) → Q → LEq Nat a b := by intro Q; intro a; intro b; intro h; intro q; simp [h, q]" ])
  , ("条件を、simp で示す",
      [ "theorem cond2 : (f : Nat → Nat) → (a : Nat) → (b : Nat) → ((n : Nat) → LEq Nat (add zero n) n) → ((x : Nat) → LEq Nat (add zero x) x → LEq Nat (f x) b) → LEq Nat (f a) b := by intro f; intro a; intro b; intro z; intro h; simp [h, z]" ])
  , ("穴が左辺の fun の中",
      [ "theorem lam : (g : (Nat → Nat) → Nat) → ((a : Nat) → LEq Nat (g (fun (x : Nat) => add a x)) a) → (d : Nat) → (b : Nat) → LEq Nat (g (fun (x : Nat) => add b x)) b := by intro g; intro h; intro d; intro b; simp [h]" ])
  , ("同じ穴が 2 度出る等式",
      [ "theorem twice : (f : Nat → Nat → Nat) → (a : Nat) → (b : Nat) → ((x : Nat) → LEq Nat (f x x) x) → LEq Nat (f a (f b b)) (f a b) := by intro f; intro a; intro b; intro h; simp [h]" ])
  , ("束縛の中は、funext を手で使う",
      [ "axiom funext : (f : Nat → Nat) → (g : Nat → Nat) → ((x : Nat) → LEq Nat (f x) (g x)) → LEq (Nat → Nat) f g"
      , "theorem under : (g : (Nat → Nat) → Nat) → (f : Nat → Nat) → ((x : Nat) → LEq Nat (f x) x) → LEq Nat (g (fun (x : Nat) => f x)) (g (fun (x : Nat) => x)) := by intro g; intro f; intro h; simp [funext (fun (x : Nat) => f x) (fun (x : Nat) => x) h]" ]) ]

/-- 偽の主張。どれも受け付けてはいけない -/
def negatives : List (String × List String) :=
  [ ("条件の無い a = b",
      [ "theorem bad1 : (Q : Prop) → (a : Nat) → (b : Nat) → (Q → LEq Nat a b) → LEq Nat a b := by intro Q; intro a; intro b; intro h; simp [h]" ])
  , ("f x x = x から f a b = a",
      [ "theorem bad2 : (f : Nat → Nat → Nat) → (a : Nat) → (b : Nat) → ((x : Nat) → LEq Nat (f x x) x) → LEq Nat (f a b) a := by intro f; intro a; intro b; intro h; simp [h]" ])
  , ("fun の中の b を、隣の d と取り違える",
      [ "theorem bad3 : (g : (Nat → Nat) → Nat) → ((a : Nat) → LEq Nat (g (fun (x : Nat) => add a x)) a) → (d : Nat) → (b : Nat) → LEq Nat (g (fun (x : Nat) => add b x)) d := by intro g; intro h; intro d; intro b; simp [h]" ])
  , ("fun の変数 x が外に出る",
      [ "theorem bad4 : (g : (Nat → Nat) → Nat) → ((a : Nat) → LEq Nat (g (fun (x : Nat) => add a x)) a) → (d : Nat) → LEq Nat (g (fun (x : Nat) => add x x)) d := by intro g; intro h; intro d; simp [h]" ])
  , ("a = b から a = c",
      [ "theorem bad5 : (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat a b → LEq Nat a c := by intro a; intro b; intro c; intro h; simp [h]" ]) ]

/-- 偽ではないが、simp が失敗するはずのもの -/
def fails : List (String × List String) :=
  [ ("何も進まない",
      [ "theorem no1 : (a : Nat) → (b : Nat) → (c : Nat) → (d : Nat) → LEq Nat a b → LEq Nat c d → LEq Nat c d := by intro a; intro b; intro c; intro d; intro h; intro h2; simp [h]; exact h2" ])
  , ("f x = f (f x) は止まらない",
      [ "theorem no2 : (f : Nat → Nat) → (a : Nat) → (b : Nat) → ((x : Nat) → LEq Nat (f x) (f (f x))) → LEq Nat (f a) b → LEq Nat (f a) b := by intro f; intro a; intro b; intro h; intro h2; simp [h]; exact h2" ]) ]

/-- 歩数の上限を小さくして、途中のゴールを見る -/
def loopComm : List String :=
  [ "theorem loop : ((m : Nat) → (n : Nat) → LEq Nat (add m n) (add n m)) → (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat (add a b) c → LEq Nat (add a b) c := by intro comm; intro a; intro b; intro c; intro h; simp [comm]; exact h" ]

def order (name rules : String) : List String :=
  [ "theorem " ++ name ++ " : (f : Nat → Nat) → (g : Nat → Nat) → (a : Nat) → (b : Nat) → (c : Nat) → LEq Nat (f a) b → ((x : Nat) → LEq Nat (g (f x)) c) → LEq Nat (g (f a)) c := by intro f; intro g; intro a; intro b; intro c; intro h1; intro h2; simp [" ++ rules ++ "]" ]

/-- 1 歩ずつ見るときは、証明まで上限で止まらないように、使う 2 本を公理で置く -/
def steps : List String :=
  [ "axiom zero_add : (n : Nat) → LEq Nat (add zero n) n"
  , "axiom add_comm : (m : Nat) → (n : Nat) → LEq Nat (add m n) (add n m)"
  , "theorem ex1 : (a : Nat) → (b : Nat) → LEq Nat (add (add zero a) (add zero b)) (add b a) := by intro a; intro b; simp [zero_add, add_comm]" ]

def why (c : Cfg) (kernel : Bool) (src : List String) : String :=
  match runSurface c kernel src with
  | .ok _ => "通った"
  | .error e => e

def names (want : Bool) (c : Cfg) (kernel : Bool) (ts : List (String × List String)) : String :=
  let l := ts.filterMap fun (n, src) => if (why c kernel src = "通った") = want then some n else none
  if l.isEmpty then "-" else " / ".intercalate l

def rwWhy (kernel : Bool) (src : List String) : String :=
  Rw.why .correct kernel (src.map fun s => s.replace "simp [h]" "rw [h]")

def allMutants : List SimpMutant :=
  [.correct, .noHoleShift, .nonLinear, .condSkip, .noOrder, .backwards, .noProgressOk]

#eval do
  IO.println "rw の穴: ∀ の引数が、左辺の fun の中に出る"
  for (n, src) in [positives.getD 5 ("", []), negatives.getD 2 ("", []), negatives.getD 3 ("", [])] do
    IO.println s!"  {n}: カーネルあり: {rwWhy true src} / カーネルなし: {rwWhy false src}"
  for m in allMutants do
    let c : Cfg := { m }
    IO.println (((reprStr m).splitOn ".").getLastD "")
    IO.println s!"  カーネルあり: 合格させるテストで落ちた: {names false c true positives}"
    IO.println s!"  カーネルなし: 合格させるテストで落ちた: {names false c false positives}"
    IO.println s!"  カーネルあり: 偽の主張で通った: {names true c true negatives}"
    IO.println s!"  カーネルなし: 偽の主張で通った: {names true c false negatives}"
    IO.println s!"  カーネルあり: simp が失敗するはずのもので通った: {names true c true fails}"
    IO.println s!"  カーネルなし: simp が失敗するはずのもので通った: {names true c false fails}"
  IO.println "拒まれ方（正しい版、歩数の上限 3）"
  for (n, src) in negatives ++ fails do
    IO.println s!"  {n}: {why { limit := 3 } true src}"
  IO.println "通し例の 1 歩ずつ（歩数の上限を 0, 1, 2, … にして止める）"
  for i in List.range 4 do
    IO.println s!"  {i + 1}: {why { limit := i } false steps}"
  IO.println "交換律だけを、順序を見ずに当てる"
  for i in List.range 3 do
    IO.println s!"  {i + 1}: {why { m := .noOrder, limit := i } true loopComm}"
  IO.println "交換律だけを、順序を見て当てる"
  IO.println ("  " ++ why {} true loopComm)
  IO.println "当てる順: h1 : f a = b、h2 : ∀ x, g (f x) = c で、g (f a) = c を示す"
  IO.println ("  simp [h1, h2]: " ++ why {} true (order "o1" "h1, h2"))
  IO.println ("  simp [h2, h1]: " ++ why {} true (order "o2" "h2, h1"))
  IO.println "ex1 の項"
  match runSurface {} true (positives.getD 0 ("", [])).2 with
  | .ok st => IO.println ("  " ++ (((st.env.get? "ex1").bind (·.value)).map («show» [])).getD "無い")
  | .error e => IO.println e

end MiniLean.Simp
