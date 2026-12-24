"""
タクティク grind の小さい版（2026-12-24）。Python だけ。
実行: python3 grind_mini.py（出力は results-grind.txt）

mini-lean の step6（surface.py）と rw.py を読み込み、タクティク `grind [h1, h2]` を足す。どちらのファイルも変えていない。
作るのは 3 つだけ:
  1. 合同閉包: 等しいと分かった項を組にまとめ、a と b が同じ組なら f a と f b もまとめる
  2. 証明の取り出し: 組にまとめた理由を矢印で覚えておき、後でたどって項を作る
  3. E-matching: ∀ の付いた等式の左辺を、黒板の項に、組を見ながら当てる（回数に上限）
線形算術・環・場合分け・真偽の伝播・整える段は無い。本物はゴールの否定を黒板に書くが、これは両辺を書いて同じ組になるのを待つ。
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum, auto

import rw
import simp
from rw import R, show, splitComma
from surface import (
    App, Apply, BNone, BTactics, BTerm, Const, Decl, Exact, Id, Intro, Lam, Pi, SDecl, St, Sym, Syn, Term, Tok,
    TypeCheckError, Var, addDecl, ap, applyLoop, assign, correct, elabCheck, elabTerm, env_get, fuel, getMVar,
    hasMVar, implicitPrefix, inferOnly, inst, instM, mvTerm, newMVar, parseAll, parseDecl as parseDecl6, prelude,
    runProgram, shift, sortOf, span, spine, splitSemi, tokenize, whnf, whnfE,
)

E = rw.E
ROUNDS, INSTANCES, DEPTH = 5, 100, 60  # E-matching の回数、当てはめの数、理由をたどる深さの上限


# ## 1. 構文: grind [h1, h2]（仮定は書かなくても全部使う）


@dataclass(frozen=True)
class Grind:
    rules: list[Syn]


def parseTac(ts: list[Tok]):
    match ts:
        case [Id("grind")]:
            return Grind([])
        case [Id("grind"), Sym("["), *r] if r and r[-1] == Sym("]"):
            return Grind([parseAll(x) for x in splitComma(r[:-1])])
        case _:
            return rw.parseTac(ts)


def parseDecl(s: str) -> SDecl:
    match span(lambda t: t != Id("by"), tokenize(list(s))):
        case (_, []):
            return parseDecl6(s)
        case (_, [_, *r]):
            d = parseDecl6(s[:s.index(":= by")])
            return SDecl(d.kind, d.name, d.type, BTactics([parseTac(x) for x in splitSemi(r)]))
    raise AssertionError(s)


# ## 2. わざと壊す場所（変異）と、信じる段


class GrindMutant(Enum):
    correct = auto()
    funOnly = auto()       # 合同の確かめで、関数だけ見て引数を見ない
    argOnly = auto()       # 合同の確かめで、引数だけ見て関数を見ない
    funOnlyBoth = auto()   # funOnly に加えて、取り出しでも引数の違いに気付かない
    looseMatch = auto()    # ∀ の変数が 2 度出たとき、2 度目を 1 度目と比べない
    looseDirect = auto()   # looseMatch に加えて、当てた項を等式の左辺そのものとみなし、右辺に直接つなぐ
    noFlip = auto()        # 取り出しで、矢印の向きと理由の向きが逆なのを忘れる
    rootEdge = auto()      # 理由の矢印を、等しいと言われた項でなく、組の代表どうしに引く
    noReroot = auto()      # つなぐ前に、元の矢印を逆向きにしない（上書きして 1 本失う）
    noRecheck = auto()     # 組をまとめた後、それを引数に持つ項を見直さない


M = GrindMutant


class Level(Enum):
    board = auto()    # 黒板で同じ組になったら信じる（証明を作らない）
    extract = auto()  # 証明の項を取り出せたら信じる（カーネルに見せない）
    kernel = auto()   # 取り出した項をカーネルが検査する


# ## 3. 黒板

CONGR = "合同"  # 理由の欄の印。まとめたときは証明を作らず、取り出すときに引数の理由から作る


@dataclass
class Board:
    env: list
    ctx: list[Term]
    m: GrindMutant = M.correct
    typ: dict = field(default_factory=dict)      # 項 → 型
    root: dict = field(default_factory=dict)     # 項 → 組の代表
    members: dict = field(default_factory=dict)  # 代表 → 組の全員
    parents: dict = field(default_factory=dict)  # 代表 → 組の誰かを関数か引数に持つ項
    arrow: dict = field(default_factory=dict)    # 項 → (行き先, 理由, 逆向きか)
    table: dict = field(default_factory=dict)    # (関数の代表, 引数の代表) → 項
    todo: list = field(default_factory=list)     # これからまとめる (a, b, 理由)
    log: list = field(default_factory=list)

    def key(self, t: App):
        if self.m in (M.funOnly, M.funOnlyBoth):
            return self.root[t.f]
        if self.m == M.argOnly:
            return self.root[t.x]
        return self.root[t.f], self.root[t.x]

    def add(self, t: Term) -> None:
        """項と、その部分を全部黒板に書く。fun と → は中を見ず、1 つのかたまりとして扱う"""
        if t in self.root:
            return
        if isinstance(t, App):
            self.add(t.f)
            self.add(t.x)
        self.typ[t] = inferOnly(correct, self.env, fuel, self.ctx, t)
        self.root[t], self.members[t], self.parents[t] = t, [t], []
        if isinstance(t, App) and self.plain(t.f):
            for r in {self.root[t.f], self.root[t.x]}:
                self.parents[r].append(t)
            self.check(t)

    def plain(self, f: Term) -> bool:
        """結果の型が引数の値で変わらない関数か。変わるときは、合同でまとめない"""
        match whnf(self.env, fuel, self.typ[f]):
            case Pi(_, b):
                return not rw.hasLoose(1, 0, b)
        return False

    def check(self, t: App) -> None:
        """同じ (関数の組, 引数の組) を持つ項がもうあれば、まとめる予定に入れる"""
        u = self.table.setdefault(self.key(t), t)
        if self.root[u] != self.root[t]:
            self.todo.append((t, u, CONGR))

    def reroot(self, a: Term) -> None:
        """a から代表までの矢印を、全部逆向きにする"""
        prev, cur = None, a
        while cur is not None:
            nxt = self.arrow.get(cur)
            if prev is None:
                self.arrow.pop(cur, None)
            else:
                p, reason, flipped = prev
                self.arrow[cur] = (p, reason, not flipped)
            prev, cur = (cur, nxt[1], nxt[2]) if nxt else None, nxt[0] if nxt else None

    def merge(self, a: Term, b: Term, reason) -> None:
        ra, rb = self.root[a], self.root[b]
        if ra == rb:
            return
        self.log.append((a, b, reason))
        flipped = len(self.members[ra]) > len(self.members[rb])
        if flipped:
            a, b, ra, rb = b, a, rb, ra
        # 小さい組（a の側）を、大きい組（b の側）に入れる
        if self.m == M.rootEdge:
            self.arrow[ra] = (rb, reason, flipped)
        else:
            if self.m != M.noReroot:
                self.reroot(a)
            self.arrow[a] = (b, reason, flipped)
        ps = self.parents.pop(ra)
        for p in ps:
            if self.table.get(self.key(p)) == p:
                del self.table[self.key(p)]
        for t in self.members[ra]:
            self.root[t] = rb
        self.members[rb] += self.members.pop(ra)
        self.parents[rb] += [p for p in ps if p not in self.parents[rb]]
        for p in ps:
            if self.m == M.noRecheck:
                self.table.setdefault(self.key(p), p)
            else:
                self.check(p)

    def close(self) -> None:
        while self.todo:
            self.merge(*self.todo.pop(0))

    def same(self, a: Term, b: Term) -> bool:
        return self.root[a] == self.root[b]

    # ### 証明の取り出し

    def up(self, a: Term) -> list[Term]:
        """a から矢印をたどった道"""
        path = [a]
        while path[-1] in self.arrow:
            path.append(self.arrow[path[-1]][0])
            if len(path) > len(self.root):
                raise TypeCheckError("矢印が輪になっている")
        return path

    def explain(self, a: Term, b: Term, depth: int = 0) -> Term:
        """LEq A a b の証明の項を作る"""
        if depth > DEPTH:
            raise TypeCheckError("理由をたどると元に戻ってしまう")
        A = self.typ[a]
        if a == b:
            return ap(Const("Eq.refl", 0), [A, a])
        pa, pb = self.up(a), self.up(b)
        meet = next((x for x in pa if x in pb), None)
        if meet is None:
            raise TypeCheckError("理由の矢印がつながっていない")
        steps = [self.step(x, False, depth) for x in pa[:pa.index(meet)]]
        steps += [self.step(x, True, depth) for x in reversed(pb[:pb.index(meet)])]
        x, y, h = steps[0]
        for _, z, h2 in steps[1:]:
            h, y = ap(Const("Eq.trans", 0), [A, a, y, z, h, h2]), z
        return h

    def step(self, x: Term, back: bool, depth: int):
        """矢印 1 本分の (始点, 終点, 証明)。back なら、矢印を逆にたどる"""
        y, reason, flipped = self.arrow[x]
        s, t = (y, x) if back else (x, y)
        if reason == CONGR:
            return s, t, self.congr(s, t, depth + 1)
        if back != flipped and self.m != M.noFlip:
            return s, t, ap(Const("Eq.symm", 0), [self.typ[s], t, s, reason])
        return s, t, reason

    def congr(self, s: App, t: App, depth: int) -> Term:
        """f a = g b の証明を、f = g と a = b の証明から作る"""
        if not (isinstance(s, App) and isinstance(t, App)):
            raise TypeCheckError("合同でまとめたはずの項が、関数適用の形でない")
        match whnf(self.env, fuel, self.typ[s.f]):
            case Pi(A, B):
                B = shift(-1, 0, B)
        if self.m == M.funOnlyBoth and s.x != t.x:
            return ap(Const("Eq.refl", 0), [B, s])
        hx = self.explain(s.x, t.x, depth) if s.x != t.x else None
        if s.f == t.f:
            return ap(Const("congrArg", 0), [A, B, s.f, s.x, t.x, hx])
        hf = self.explain(s.f, t.f, depth)
        if hx is None:
            return ap(Const("congrFun", 0), [A, B, s.f, t.f, s.x, hf])
        return ap(Const("congr", 0), [A, B, s.f, t.f, s.x, t.x, hf, hx])


# ## 4. E-matching: 左辺の形を、黒板の項に、組を見ながら当てる


@dataclass(frozen=True)
class Rule:
    n: int       # ∀ の変数の数。形の中では Var(0)〜Var(n - 1)
    lhs: Term
    rhs: Term
    proof: Term  # n 個の引数を渡すと等式の証明になる項


def ematch(b: Board, n: int, p: Term, t: Term, s: tuple) -> list[tuple]:
    """形 p を項 t に当てる。s は変数の割り当て（None は未定）。当て方は 1 つとは限らない"""
    if isinstance(p, Var) and p.i < n:
        if s[p.i] is None:
            return [s[:p.i] + (t,) + s[p.i + 1:]]
        return [s] if b.m in (M.looseMatch, M.looseDirect) or b.same(s[p.i], t) else []
    if not rw.hasLoose(n, 0, p):  # 変数の無い所は、同じ組かどうかだけを見る
        return [s] if b.same(shift(-n, 0, p), t) else []
    if not isinstance(p, App):
        return []
    # t と同じ組の、どの「関数 引数」の形に当ててもよい
    return [s2 for u in list(b.members[b.root[t]]) if isinstance(u, App) for s2 in matchApp(b, n, p, u, s)]


def matchApp(b: Board, n: int, p: App, u: App, s: tuple) -> list[tuple]:
    return [s2 for s1 in ematch(b, n, p.f, u.f, s) for s2 in ematch(b, n, p.x, u.x, s1)]


def grounds(n: int, p: Term) -> list[Term]:
    """形の中の、変数の無い所"""
    if not rw.hasLoose(n, 0, p):
        return [shift(-n, 0, p)]
    return grounds(n, p.f) + grounds(n, p.x) if isinstance(p, App) else []


def substAll(n: int, t: Term, args: list[Term]) -> Term:
    """Var(0)〜Var(n - 1) を args に置き換える。args[0] が Var(0) の分"""
    for i in range(n):
        t = inst(t, shift(n - 1 - i, 0, args[i]))
    return t


def oneRound(b: Board, rules: list[Rule], done: set) -> bool:
    """黒板の全部の項に、全部の規則を 1 回ずつ当てる。新しい等式を書けたら True"""
    found = []
    for k, r in enumerate(rules):
        for u in [t for t in b.root if isinstance(t, App) and b.plain(t.f)]:
            for s in matchApp(b, r.n, r.lhs, u, (None,) * r.n):
                key = (k, tuple(b.root[a] for a in s))
                if key not in done and len(done) < INSTANCES:
                    done.add(key)
                    found.append((r, u, list(s)))
    for r, u, s in found:
        lhs, rhs = substAll(r.n, r.lhs, s), substAll(r.n, r.rhs, s)
        b.add(lhs)
        b.add(rhs)
        b.todo.append((u if b.m == M.looseDirect else lhs, rhs, ap(r.proof, list(reversed(s)))))
        b.close()
    return bool(found)


# ## 5. タクティク


def readEq(st: St, ctx: list[Term], proof: Term, ty: Term) -> Rule | None:
    """ty が ∀ …, LEq A a b の形なら規則にする。条件付きや、左辺から変数が決まらない等式は使わない"""
    n, t, c2 = 0, instM(st, ty), ctx
    while isinstance(t, Pi):
        n, c2, t = n + 1, [t.a, *c2], t.b
    match spine(t):
        case (Const("LEq", _), [_, l, r]):
            if n > 0 and (isinstance(spine(l)[0], Var) and spine(l)[0].i < n
                          or not all(occurs(i, l) for i in range(n))):
                return None
            return Rule(n, l, r, proof)
    return None


def occurs(i: int, t: Term) -> bool:
    match t:
        case Var(j):
            return i == j
        case App(f, x):
            return occurs(i, f) or occurs(i, x)
    return False


def runGrind(st: St, m: GrindMutant, level: Level, g: int, extra: list[Syn]) -> Board:
    d = getMVar(st, g)
    ctx = [instM(st, ty) for _, ty in d.ctx]
    match spine(instM(st, d.type)):
        case (Const("LEq", _), [_, s, t]):
            pass
        case _:
            raise TypeCheckError("ゴールが等式ではない")
    rules = []
    for j in reversed(range(len(ctx))):
        r = readEq(st, ctx, Var(j), shift(j + 1, 0, ctx[j]))
        if r is not None:
            rules.append(r)
    for e in extra:
        r = readEq(st, ctx, *elabTerm(st, E, d.ctx, e, None))
        if r is None:
            raise TypeCheckError("grind に渡せる形の等式ではない")
        rules.append(r)
    b = Board(st.env, ctx, m)
    b.add(s)
    b.add(t)
    for r in rules:
        if r.n == 0:
            b.add(r.lhs)
            b.add(r.rhs)
            b.todo.append((r.lhs, r.rhs, r.proof))
    b.close()
    rules = [r for r in rules if r.n > 0]
    for r in rules:
        for p in grounds(r.n, r.lhs):
            b.add(p)
    b.close()
    done: set = set()
    for _ in range(ROUNDS):
        if b.same(s, t) or not oneRound(b, rules, done):
            break
    if not b.same(s, t):
        raise TypeCheckError("両辺が同じ組にならない")
    assign(st, g, Const("信じる", 0) if level == Level.board else b.explain(s, t))
    return b


lemmas = [
    "theorem Eq.refl : (A : Type) → (a : A) → LEq A a a := fun (A : Type) (a : A) (P : A → Prop) (h : P a) => h",
    "theorem Eq.symm : (A : Type) → (a : A) → (b : A) → LEq A a b → LEq A b a := fun (A : Type) (a : A) (b : A) (h : LEq A a b) => h (fun (x : A) => LEq A x a) (Eq.refl A a)",
    "theorem Eq.trans : (A : Type) → (a : A) → (b : A) → (c : A) → LEq A a b → LEq A b c → LEq A a c := fun (A : Type) (a : A) (b : A) (c : A) (h1 : LEq A a b) (h2 : LEq A b c) (P : A → Prop) (p : P a) => h2 P (h1 P p)",
    "theorem congrArg : (A : Type) → (B : Type) → (f : A → B) → (a : A) → (b : A) → LEq A a b → LEq B (f a) (f b) := fun (A : Type) (B : Type) (f : A → B) (a : A) (b : A) (h : LEq A a b) (P : B → Prop) => h (fun (x : A) => P (f x))",
    "theorem congrFun : (A : Type) → (B : Type) → (f : A → B) → (g : A → B) → (a : A) → LEq (A → B) f g → LEq B (f a) (g a) := fun (A : Type) (B : Type) (f : A → B) (g : A → B) (a : A) (h : LEq (A → B) f g) (P : B → Prop) => h (fun (k : A → B) => P (k a))",
    "theorem congr : (A : Type) → (B : Type) → (f : A → B) → (g : A → B) → (a : A) → (b : A) → LEq (A → B) f g → LEq A a b → LEq B (f a) (g b) := fun (A : Type) (B : Type) (f : A → B) (g : A → B) (a : A) (b : A) (hf : LEq (A → B) f g) (hx : LEq A a b) => Eq.trans B (f a) (g a) (g b) (congrFun A B f g a hf) (congrArg A B g a b hx)",
]


def runTacs(st: St, m: GrindMutant, level: Level, goals: list[int], tacs: list) -> None:
    if not tacs:
        if goals:
            raise TypeCheckError("ゴールが残っている")
        return
    if not goals:
        raise TypeCheckError("ゴールが無い")
    tac, rest, g, gs = tacs[0], tacs[1:], goals[0], goals[1:]
    d = getMVar(st, g)
    match tac:
        case Grind(rules):
            runGrind(st, m, level, g, rules)
            return runTacs(st, m, level, gs, rest)
        case Intro(x):
            match whnfE(st, d.type):
                case Pi(a, b):
                    g2 = newMVar(st, [(x, a), *d.ctx], b)
                    assign(st, g, Lam(a, mvTerm(g2)))
                    return runTacs(st, m, level, [g2, *gs], rest)
                case _:
                    raise TypeCheckError("intro できない")
        case Exact(s):
            assign(st, g, elabCheck(st, E, d.ctx, s, d.type))
            return runTacs(st, m, level, gs, rest)
        case Apply(s):
            f, tf = elabTerm(st, E, d.ctx, s, None)
            ks = applyLoop(st, E, g, d, f, tf, 10)
            return runTacs(st, m, level, [k for k in ks if getMVar(st, k).val is None] + gs, rest)
        case rw.Rw(rules):
            return runTacs(st, m, level, rw.runRw(st, R.correct, g, rules) + gs, rest)
    raise AssertionError(tac)


def elabDecl(st: St, m: GrindMutant, level: Level, d: SDecl) -> None:
    ty, tty = elabTerm(st, E, [], d.type, None)
    sortOf(st, tty)
    match d.body:
        case BNone():
            v = None
        case BTerm(s):
            v = elabCheck(st, E, [], s, ty)
        case BTactics(ts):
            g = newMVar(st, [], ty)
            runTacs(st, m, level, [g], ts)
            v = mvTerm(g)
    ty = instM(st, ty)
    v = instM(st, v) if v is not None else None
    if hasMVar(ty) or (v is not None and hasMVar(v)):
        raise TypeCheckError("穴が埋まらない")
    decl = Decl(d.name, d.kind, ty, v)
    st.env = addDecl(correct, st.env, decl) if level == Level.kernel else [decl, *st.env]
    st.implicits = [(d.name, implicitPrefix(d.type)), *st.implicits]


base: St | None = None


def startSt() -> St:
    """prelude と補題 6 つ（補題はいつもカーネルに検査させる）"""
    global base
    if base is None:
        base = St(runProgram(correct, prelude), [], [], 0)
        for line in lemmas:
            elabDecl(base, M.correct, Level.kernel, parseDecl(line))
    return St(base.env, base.implicits, base.mvars, base.next)


def runSurface(m: GrindMutant, level: Level, src: list[str]) -> St:
    st = startSt()
    for line in src:
        elabDecl(st, m, level, parseDecl(line))
    return st


# ## 6. テスト


def thm(vars_: str, hyps: list[str], goal: str, tac: str = "grind") -> list[str]:
    """変数（"f:N>N a:N" の形）と仮定（h1, h2, …）から、宣言の文字列を作る"""
    ty = {"N": "Nat", "N>N": "Nat → Nat", "N>N>N": "Nat → Nat → Nat", "P": "Prop"}
    vs = [v.split(":") for v in vars_.split()]
    front = "".join(f"({x} : {ty[t]}) → " for x, t in vs) + "".join(f"({h}) → " for h in hyps)
    intros = "".join(f"intro {x}; " for x in [x for x, _ in vs] + [f"h{i + 1}" for i in range(len(hyps))])
    return [f"theorem t : {front}{goal} := by {intros}{tac}"]


def eq(a: str, b: str, A: str = "Nat") -> str:
    return f"LEq {A} ({a}) ({b})"


addSucc = rw.addSucc

through = thm("f:N>N g:N>N a:N b:N c:N", [eq("f a", "b"), "(x : Nat) → " + eq("g (f x)", "c")], eq("g b", "c"))

positives: list[tuple[str, list[str]]] = [
    ("通し例", through),
    ("f を 2 回", thm("f:N>N a:N b:N", [eq("a", "b")], eq("f (f b)", "f (f a)"))),
    ("向きの混ざった鎖", thm("a:N b:N c:N d:N", [eq("a", "b"), eq("c", "b"), eq("c", "d")], eq("a", "d"))),
    ("2 つの組をつなぐ", thm("a:N b:N c:N d:N", [eq("a", "b"), eq("c", "d"), eq("a", "c")], eq("b", "d"))),
    ("関数も等しい", thm("f:N>N g:N>N a:N b:N", [eq("f", "g", "(Nat → Nat)"), eq("a", "b")], eq("f a", "g b"))),
    ("引数が 2 つ", thm("k:N>N>N a:N b:N c:N d:N", [eq("a", "c"), eq("b", "d")], eq("k a b", "k c d"))),
    ("後から等しいと分かる", thm("f:N>N a:N b:N c:N d:N", [eq("f a", "c"), eq("f b", "d"), eq("a", "b")], eq("c", "d"))),
    ("f を 3 回と 5 回", thm("f:N>N a:N", [eq("f (f (f a))", "a"), eq("f (f (f (f (f a))))", "a")], eq("f a", "a"))),
    ("0 + succ k", [addSucc, *thm("k:N", [eq("add zero k", "k")], eq("add zero (succ k)", "succ k"), "grind [add_succ]")]),
    ("同じ変数が 2 度出る形", thm("k:N>N>N a:N b:N c:N", [eq("a", "b"), "(x : Nat) → " + eq("k x x", "c")], eq("k a b", "c"))),
    ("交換律だけで並べ替え", thm("k:N>N>N a:N b:N c:N", ["(x : Nat) → (y : Nat) → " + eq("k x y", "k y x")], eq("k c (k b a)", "k (k a b) c"))),
    ("当てはめを 2 回重ねる", thm("f:N>N g:N>N a:N c:N", ["(x : Nat) → " + eq("f x", "g x"), "(x : Nat) → " + eq("g x", "c")], eq("f a", "c"))),
]

# 偽の主張。どれも受け付けてはいけない
negatives: list[tuple[str, list[str]]] = [
    ("何も無しに f a = f b", thm("f:N>N a:N b:N", [], eq("f a", "f b"))),
    ("a = f a と b = f b から a = b", thm("f:N>N a:N b:N", [eq("a", "f a"), eq("b", "f b")], eq("a", "b"))),
    ("何も無しに f a = g a", thm("f:N>N g:N>N a:N", [], eq("f a", "g a"))),
    ("k x x = c から k a b = c", thm("k:N>N>N a:N b:N c:N", ["(x : Nat) → " + eq("k x x", "c")], eq("k a b", "c"))),
    ("f a = f b から a = b", thm("f:N>N a:N b:N", [eq("f a", "f b")], eq("a", "b"))),
    ("a = b と c = d から a = d", thm("a:N b:N c:N d:N", [eq("a", "b"), eq("c", "d")], eq("a", "d"))),
]

# 正しい主張だが、この小さい版の仕組みでは届かないもの
fails: list[tuple[str, list[str]]] = [
    ("条件付きの等式", thm("Q:P a:N b:N", [f"(q : Q) → {eq('a', 'b')}", "Q"], eq("a", "b"))),
    ("succ a = succ b から a = b", thm("a:N b:N", [eq("succ a", "succ b")], eq("a", "b"))),
    ("帰納法が要る 0 + n = n", [addSucc, *thm("n:N", [], eq("add zero n", "n"), "grind [add_succ]")]),
]


def why(m: GrindMutant, level: Level, src: list[str]) -> str:
    try:
        runSurface(m, level, src)
    except TypeCheckError as e:
        return str(e)
    return "通った"


# 壊した版を動かす前に書いた予想（2026-12-24）。(通るはず, 偽) の、通ると思う本数を、黒板 / 取り出し / カーネル の順に。
# 考えたこと:
#   funOnly・argOnly  黒板は偽を通すが、取り出しが「引数（関数）が等しい理由」を探しに行って見つからず、止まる
#   funOnlyBoth       取り出しも同じ勘違いをするので、偽の項ができる。カーネルが止める
#   looseMatch        当てはめを間違えても、書き足すのは定理の正しい例なので、偽は通らない
#   looseDirect       間違えた当てはめから、項が正しくない等式をつなぐので、カーネルだけが止める
#   noFlip・rootEdge・noReroot  黒板の組は正しいので、偽はどの段でも通らない。正しい主張の項が壊れる
#   noRecheck         見つけられる等しさが減るだけ
predicted: dict[str, tuple[tuple[int, int, int], tuple[int, int, int]]] = {
    "correct": ((12, 12, 12), (0, 0, 0)),
    "funOnly": ((12, 10, 10), (2, 0, 0)),
    "argOnly": ((12, 9, 9), (1, 0, 0)),
    "funOnlyBoth": ((12, 12, 3), (2, 2, 0)),
    "looseMatch": ((12, 12, 12), (0, 0, 0)),
    "looseDirect": ((12, 12, 12), (1, 1, 0)),
    "noFlip": ((12, 12, 5), (0, 0, 0)),
    "rootEdge": ((12, 10, 6), (0, 0, 0)),
    "noReroot": ((12, 9, 9), (0, 0, 0)),
    "noRecheck": ((7, 7, 7), (0, 0, 0)),
}


def counts(m: GrindMutant, tests) -> tuple[int, int, int]:
    return tuple(sum(why(m, lv, src) == "通った" for _, src in tests) for lv in Level)


def names(c, t: Term) -> str:
    s = show(c, t)
    return s[1:-1] if s.startswith("(") else s


def trace(title: str, src: list[str]) -> None:
    """黒板に書いた順、まとめた順、残った矢印、取り出した項を表示する"""
    print(title)
    st = startSt()
    for line in src[:-1]:
        elabDecl(st, M.correct, Level.kernel, parseDecl(line))
    d = parseDecl(src[-1])
    ty, _ = elabTerm(st, E, [], d.type, None)
    g = newMVar(st, [], ty)
    *pre, gr = d.body.ts
    for tac in pre:
        dd = getMVar(st, g)
        p = whnfE(st, dd.type)
        g2 = newMVar(st, [(tac.x, p.a), *dd.ctx], p.b)
        assign(st, g, Lam(p.a, mvTerm(g2)))
        g = g2
    ns = [x for x, _ in getMVar(st, g).ctx]
    b = runGrind(st, M.correct, Level.kernel, g, gr.rules)
    why_ = lambda r: r if r == CONGR else names(ns, r)
    print("  まとめた順:")
    for a, c, r in b.log:
        print(f"    {names(ns, a)} = {names(ns, c)}  （理由: {why_(r)}）")
    print("  残った矢印:")
    for x, (y, r, fl) in b.arrow.items():
        print(f"    {names(ns, x)} → {names(ns, y)}  （理由: {why_(r)}{'、逆向き' if fl else ''}）")
    v = instM(st, mvTerm(g))
    print("  取り出した項:")
    print("    " + show(ns, v))


def main() -> None:
    trace("通し例: f a = b と ∀ x, g (f x) = c から g b = c", through)
    trace("2 つの組をつなぐ: a = b、c = d、a = c から b = d", dict(positives)["2 つの組をつなぐ"])
    print("通し例を、mini-lean の simp と rw で")
    for tac in ("simp [h1, h2]", "simp [h2, h1]", "rw [← h1, h2]"):
        src = [through[0].replace("grind", tac)]
        try:
            simp.runSurface(simp.CORRECT, True, src)
            r = "通った"
        except TypeCheckError as e:
            r = str(e)
        print(f"  {tac}: {r}")
    print("正しい版で、通るはずの 12 本と、偽 6 本と、届かない 3 本")
    for n, src in positives + negatives + fails:
        print(f"  {n}: {why(M.correct, Level.kernel, src)}")
    print("当てるたびに新しい項が出る等式 ∀ x, f x = f (s x) で f a = b: "
          + why(M.correct, Level.kernel, thm("f:N>N s:N>N a:N b:N", ["(x : Nat) → " + eq("f x", "f (s x)")], eq("f a", "b")))
          + f"（{ROUNDS} 回で打ち切り）")
    print("壊した版ごとの、通った本数（黒板だけ / 取り出しまで / カーネルまで）")
    for m in M:
        r = counts(m, positives), counts(m, negatives)
        p = predicted[m.name]
        note = "予想どおり" if r == p else f"予想は {p[0]} と {p[1]}"
        print(f"  {m.name}: 通るはず {r[0]}、偽 {r[1]}  {note}")
    print("壊した版ごとの、通り方と止まり方（黒板は通ったのに、後で止まったもの）")
    for m in M:
        for n, src in positives + negatives:
            if why(m, Level.board, src) == "通った":
                e, k = why(m, Level.extract, src), why(m, Level.kernel, src)
                if k != "通った":
                    print(f"  {m.name} / {n}: 取り出し: {e} / カーネルまで: {k}")


if __name__ == "__main__":
    main()
