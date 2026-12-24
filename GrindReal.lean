/-
本物の grind（Lean 4.36.0）を、grind_mini.py と同じ例で動かしたもの（2026-12-24）。
実行: lean GrindReal.lean（出力は results-grind-real.txt。import は Lean だけ）
エラーが出る所は、出るのが確かめたいこと。`-abstractProof` は、作った項を別の定理に切り出さずに見せる設定。
-/
import Lean

-- ## 項の大きさを数える: 木として数えた節の数と、同じ部分を 1 回だけ数えた数
open Lean Elab Command in
elab "#size " ids:ident* : command => do
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverload id
    let some v := (← getConstInfo n).value? (allowOpaque := true) | throwError "値が無い"
    let rec tree : Expr → Nat
      | .app f a => tree f + tree a + 1
      | .lam _ t b _ | .forallE _ t b _ => tree t + tree b + 1
      | .letE _ t v b _ => tree t + tree v + tree b + 1
      | .mdata _ b | .proj _ _ b => tree b + 1
      | _ => 1
    let rec dag (e : Expr) (s : Std.HashSet Expr) : Std.HashSet Expr :=
      if s.contains e then s else
      let s := s.insert e
      match e with
      | .app f a => dag a (dag f s)
      | .lam _ t b _ | .forallE _ t b _ => dag b (dag t s)
      | .letE _ t v b _ => dag b (dag v (dag t s))
      | .mdata _ b | .proj _ _ b => dag b s
      | _ => s
    logInfo m!"{n}: 木 {tree v}、重なりを除くと {(dag v {}).size}"

-- ## 1. 通し例。f・g を仮定の変数で
theorem through (f g : Nat → Nat) (a b c : Nat) (h1 : f a = b) (h2 : ∀ x, g (f x) = c) : g b = c := by
  grind -abstractProof
#print through
-- 仮定 h2 から登録された形を見る（当てはめを 0 回にして失敗させ、報告を読む）
example (f g : Nat → Nat) (a b c : Nat) (h1 : f a = b) (h2 : ∀ x, g (f x) = c) : g b = c := by grind (ematch := 0)

-- ## 2. 通し例。F・G を定数にし、等式を左辺の形 G (F x) で登録する
opaque F : Nat → Nat
opaque G : Nat → Nat
opaque C : Nat
axiom GF : ∀ x, G (F x) = C
set_option trace.grind.assert true in
set_option trace.grind.eqc true in
set_option trace.grind.debug.congr true in
set_option trace.grind.ematch.pattern true in
set_option trace.grind.ematch.instance true in
theorem throughC (a b : Nat) (h1 : F a = b) : G b = C := by grind -abstractProof only [= GF]
#print throughC
#print axioms throughC
-- F a = b が無いと、G b は G (F x) の形に当たらない
example (b : Nat) : G b = C := by grind only [= GF]
example (a b : Nat) (h1 : F a = b) : G b = C := by grind? [= GF]
example (a b : Nat) (h1 : F a = b) : G b = C := by grind (ematch := 0) only [= GF]

-- ## 3. 同じ例を simp と rw で
example (a b : Nat) (h1 : F a = b) : G b = C := by simp only [h1, GF]
example (a b : Nat) (h1 : F a = b) : G b = C := by simp_all [GF]
example (a b : Nat) (h1 : F a = b) : G b = C := by simp only [← h1, GF]
theorem viaRw (a b : Nat) (h1 : F a = b) : G b = C := by rw [← h1, GF]
theorem viaSimp (a b : Nat) (h1 : F a = b) : G b = C := by simp only [← h1, GF]

-- ## 4. 2 つの組をつなぐ
theorem join (a b c d : Nat) (h1 : a = b) (h2 : c = d) (h3 : a = c) : b = d := by grind -abstractProof
#print join

-- ## 5. simp では止まるか終わらず、grind で通る
example (a b c : Nat) (h1 : a = b) (h2 : a = c) : b = c := by simp only [h1, h2]
example (a b c : Nat) (h1 : a = b) (h2 : a = c) : b = c := by simp_all
example (a b c : Nat) (h1 : a = b) (h2 : a = c) : b = c := by grind
example (f : Nat → Nat) (a : Nat) (h : ∀ x, f x = f (f x)) : f a = f (f (f a)) := by simp only [h]
example (f : Nat → Nat) (a : Nat) (h : ∀ x, f x = f (f x)) : f a = f (f (f a)) := by grind
example (f : Nat → Nat) (a : Nat) (h1 : f (f (f a)) = a) (h2 : f (f (f (f (f a)))) = a) : f a = a := by simp only [h1, h2]
example (f : Nat → Nat) (a : Nat) (h1 : f (f (f a)) = a) (h2 : f (f (f (f (f a)))) = a) : f a = a := by simp_all
example (f : Nat → Nat) (a : Nat) (h1 : f (f (f a)) = a) (h2 : f (f (f (f (f a)))) = a) : f a = a := by grind

-- 形の中の定数 Z にも、同じ組なら当たる（x ^ e と e = 0 に似た形）
opaque P : Nat → Nat → Nat
opaque Z : Nat
axiom PZ : ∀ x, P x Z = C
example (x e : Nat) (h : e = Z) : P x e = C := by simp only [h, PZ]
example (x e : Nat) (h : e = Z) : P x e = C := by grind only [= PZ]

-- ## 6. simp で通り、grind で止まる
example (x e : Nat) (h : e = 0) : x ^ e = 1 := by simp only [h, Nat.pow_zero]
example (x e : Nat) (h : e = 0) : x ^ e = 1 := by grind
example (x e : Nat) (h : e = 0) : x ^ e = 1 := by grind [= Nat.pow_zero]
example (xs : List Nat) : xs.map (fun x => x) = xs := by simp
example (xs : List Nat) : xs.map (fun x => x) = xs := by grind
example (f : Nat → Nat) (xs : List Nat) (h : ∀ x, f x = x) : xs.map (fun x => f x) = xs := by simp [h]
example (f : Nat → Nat) (xs : List Nat) (h : ∀ x, f x = x) : xs.map (fun x => f x) = xs := by grind
-- fun の中: 関数どうしの等しさを場合分けで試す設定（funext）を切ると止まる
example (T : (Nat → Nat) → Nat) (f g : Nat → Nat) (c : Nat) (h : ∀ x, f x = g x)
    (h2 : T (fun x => g (x + 1)) = c) : T (fun x => f (x + 1)) = c := by simp only [h, h2]
example (T : (Nat → Nat) → Nat) (f g : Nat → Nat) (c : Nat) (h : ∀ x, f x = g x)
    (h2 : T (fun x => g (x + 1)) = c) : T (fun x => f (x + 1)) = c := by grind
example (T : (Nat → Nat) → Nat) (f g : Nat → Nat) (c : Nat) (h : ∀ x, f x = g x)
    (h2 : T (fun x => g (x + 1)) = c) : T (fun x => f (x + 1)) = c := by grind -funext

-- ## 7. 並べ替えの等式だけ。grind は順序を見ないので、両方向を書き足す
set_option trace.grind.ematch.instance true in
example (k : Nat → Nat → Nat) (a b c : Nat) (h : ∀ x y, k x y = k y x) : k c (k b a) = k (k a b) c := by grind
example (k : Nat → Nat → Nat) (a b c : Nat) (h : ∀ x y, k x y = k y x) : k c (k b a) = k (k a b) c := by simp only [h]

-- ## 8. 小さい版に無いもの: 条件付きの等式、succ を外す、0 + n = n
example (Q : Prop) (a b : Nat) (h : Q → a = b) (q : Q) : a = b := by grind
example (a b : Nat) (h : a.succ = b.succ) : a = b := by grind
example (n : Nat) : 0 + n = n := by grind
-- 偽の主張
example (f : Nat → Nat) (a b : Nat) : f a = f b := by grind
example (k : Nat → Nat → Nat) (a b c : Nat) (h : ∀ x, k x x = c) : k a b = c := by grind

-- ## 9. 作る項の大きさ
theorem commGrind (k : Nat → Nat → Nat) (a b c : Nat) (h : ∀ x y, k x y = k y x) : k c (k b a) = k (k a b) c := by
  grind -abstractProof
theorem commSimp (k : Nat → Nat → Nat) (a b c : Nat) (h : ∀ x y, k x y = k y x) : k c (k b a) = k (k a b) c := by
  simp only [h]
theorem commRw (k : Nat → Nat → Nat) (a b c : Nat) (h : ∀ x y, k x y = k y x) : k c (k b a) = k (k a b) c := by
  rw [h c, h b]
theorem fff (f : Nat → Nat) (a : Nat) (h1 : f (f (f a)) = a) (h2 : f (f (f (f (f a)))) = a) : f a = a := by
  grind -abstractProof
theorem fffRw (f : Nat → Nat) (a : Nat) (h1 : f (f (f a)) = a) (h2 : f (f (f (f (f a)))) = a) : f a = a := by
  rw [h1] at h2; rw [h2] at h1; exact h1
#print fff
#size viaRw viaSimp throughC commRw commSimp commGrind fffRw fff

-- ## 10. 当てるたびに新しい項が出る等式。回数の上限で止まる
set_option trace.grind.ematch.instance true in
example (f s : Nat → Nat) (a b : Nat) (h : ∀ x, f x = f (s x)) : f a = b := by grind

-- ## 11. reverse の検証条件（wiki の「grindは仮定と結論の否定を黒板に書いて矛盾を探す」の通し例）で、書いた順とまとめた順
set_option trace.grind.assert true in
set_option trace.grind.eqc true in
example {α : Type} (pref : List α) (cur : α) (b : List α) (h : b = pref.reverse) :
    cur :: b = (pref ++ [cur]).reverse := by grind

-- ## 12. 使う公理
theorem goalFalse (a b : Nat) (h1 : a = b) (h2 : a ≠ b) : False := by grind
theorem goalFalse2 (f : Nat → Nat) (a b : Nat) (h1 : a = b) (h2 : f a ≠ f b) : False := by grind
#print axioms goalFalse
#print axioms goalFalse2
#print axioms join
#print goalFalse2

-- ## 13. x ^ e = 1 が止まる理由（2026-12-24 に足した）
-- 自分の関数 P0 なら、形 P x 0 の 0 に、同じ組の e が当たって通る
opaque Q0 : Nat → Nat → Nat
axiom Q0z : ∀ x, Q0 x 0 = 1
set_option trace.grind.ematch.pattern true in
example (x e : Nat) (h : e = 0) : Q0 x e = 1 := by grind only [= Q0z]
-- ^ では、仮定として渡しても通らない。形 y ^ 0 が、登録する前に 1 に片付けられる（6 の「invalid pattern(s)」に出ている 1）
example (x e : Nat) (h : e = 0) (H : ∀ y : Nat, y ^ 0 = 1) : x ^ e = 1 := by grind
example (x e : Nat) (h : e = 0) : x ^ e = 1 := by subst h; grind
-- map は、定理を渡せば通る
example (xs : List Nat) : xs.map (fun x => x) = xs := by grind [List.map_id']
-- f x = f (f x) で、当てた回数
set_option trace.grind.ematch.instance true in
example (f : Nat → Nat) (a : Nat) (h : ∀ x, f x = f (f x)) : f a = f (f (f a)) := by grind
