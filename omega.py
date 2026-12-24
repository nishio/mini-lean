"""小さい omega: 整数の一次不等式から矛盾を探す側と、その証拠を確かめる側（2026-12-24）
解説: https://scrapbox.io/etude-verification/omega%E3%81%AF%E4%B8%8D%E7%AD%89%E5%BC%8F%E3%82%92%E8%B6%B3%E3%81%97%E5%90%88%E3%82%8F%E3%81%9B%E3%81%A6%E7%9F%9B%E7%9B%BE%E3%82%92%E6%8E%A2%E3%81%97%E8%B6%B3%E3%81%97%E6%96%B9%E3%82%92%E8%A8%BC%E6%8B%A0%E3%81%A8%E3%81%97%E3%81%A6%E6%AE%8B%E3%81%99
実行: python3 omega.py          → results-omega.txt
      python3 omega.py --lean   → 証拠を omega を使わない Lean の証明に書き出し、Lean に検査させる（OmegaCert.lean、results-omega-cert.txt）
      python3 omega.py --real   → でたらめな主張を、本物の omega と比べる（results-omega-compare.txt）
主張は「仮定の並び ⊢ 結論」。どれも一次の = ≤ < ≥ > で、変数は整数。結論に = は使えない（否定が「または」になるため）。
壊した版の予想は、動かす前に results-omega-predictions.txt に書いた。"""
import itertools, math, random, re, sys
from fractions import Fraction

# ---- 主張の書き方。両辺を {変数: 係数, '': 定数} にするだけで、不等号の意味はここでは決めない
def side(s):
    e = {}
    for sign, k, x, c in re.findall(r'([+-]?)\s*(?:(\d+)\s*\*\s*)?(?:([a-z]\w*)|(\d+))', s):
        n = int(c or k or 1) * (-1 if sign == '-' else 1)
        e[x] = e.get(x, 0) + n
    return e
def parse(s):
    a, rel, b = re.split(r'(<=|>=|<|>|=)', s)
    return side(a), rel, side(b)
def claim(s):
    hyps, goal = s.split('|-')
    return [parse(h) for h in hyps.split(',') if h.strip()], (None if goal.strip() == 'False' else parse(goal))

# ==== 探す側。間違えてもよい。事実は「式 ≥ 0」の式を {変数: 係数, '': 定数} で持つ
def lin(p, e, q, f):                                  # p*e + q*f
    r = {x: p * e.get(x, 0) + q * f.get(x, 0) for x in {**e, **f}}
    return {x: c for x, c in r.items() if c or x == ''}
def variables(e): return sorted(x for x in e if x)

def search(hyps, goal, bug=None):
    """('証明した', 証拠) か ('反例あり', 値) か ('分からない', None)"""
    steps, facts, order = [], {}, []                  # facts: 変数の部分 → (定数, 証拠の番号)。order: 変数が出てきた順
    class Found(Exception): pass
    def add(e, step):
        """事実を 1 つ足す。割り切って締め、定数だけで負なら矛盾"""
        steps.append(step)
        order.extend(x for x in e if x and x not in order)
        xs = variables(e)
        if xs and bug != 'rational':
            g = math.gcd(*[e[x] for x in (xs[:2] if bug == 'divSome' else xs)])
            if g > 1:
                c = -(-e.get('', 0) // g) if bug == 'roundUp' else e.get('', 0) // g   # 切り捨てる
                e = {**{x: e[x] // g for x in xs}, '': c}
                steps.append(('div', len(steps) - 1, g))
        c, n = e.get('', 0), len(steps) - 1
        if not variables(e):
            if c < 0: raise Found
            return
        key = tuple((x, e[x]) for x in variables(e))
        if key not in facts or c < facts[key][0]: facts[key] = (c, n)   # 同じ左辺なら強い方だけ
    def read(a, rel, b):                              # 「a rel b」を「式 ≥ 0」に
        if rel in ('>', '>='): a, b, rel = b, a, {'>': '<', '>=': '<='}[rel]
        e = lin(1, b, -1, a)
        if rel == '<': e[''] = e.get('', 0) - (2 if bug == 'doubleStrict' else 1)
        return [e, lin(-1, e, 0, {})] if rel == '=' else [e]
    eliminated = []
    try:
        for i, (a, rel, b) in enumerate(hyps):
            if bug == 'swapHyp': a, b = b, a
            for k, e in enumerate(read(a, rel, b)): add(e, ('hyp', i, k))
        if goal:
            a, rel, b = goal
            add(read(a, {'<=': '>', '<': '>=', '>=': '<', '>': '<='}[rel], b)[0], ('goal',))
        while facts:
            # 消す変数を選ぶ。本物と同じ順: 新しい不等式が増えない → 整数でも正確 → 増える数が少ない
            def cost(x):
                lo = [dict(k)[x] for k in facts if dict(k).get(x, 0) > 0]
                hi = [dict(k)[x] for k in facts if dict(k).get(x, 0) < 0]
                exact = all(c == 1 for c in lo) or all(c == -1 for c in hi)
                return (len(lo) * len(hi) > 0, not exact, len(lo) * len(hi), order.index(x))
            x = min({v for k in facts for v, _ in k}, key=cost)
            old, facts = facts, {}
            fs = [({**dict(k), '': c}, n) for k, (c, n) in old.items()]
            use = [(e, n) for e, n in fs if x in e]
            eliminated.append((x, [e for e, _ in use]))
            for k, v in old.items():
                if x not in dict(k): facts[k] = v
            pairs = [(f, g) for f, g in itertools.combinations(use, 2) if f[0][x] * g[0][x] < 0 or bug == 'negMul']
            for (e, i), (f, j) in pairs[1:] if bug == 'skipPair' else pairs:
                p, q = abs(f[x]), abs(e[x])
                if e[x] * f[x] > 0: q = -q            # negMul のときだけ来る。負の数を掛けている
                add(lin(p, e, q, f), ('add', p, i, q, j))
    except Found:
        return '証明した', steps
    if bug == 'giveUp': return '証明した', steps
    # 矛盾が無かった。消した順の逆に、変数の値を 1 つずつ決めていく
    val = {'': 1}
    for x, es in reversed(eliminated):
        rest = lambda e: sum(c * val.get(y, 0) for y, c in e.items() if y != x)
        lo = [Fraction(-rest(e), e[x]) for e in es if e[x] > 0]
        hi = [Fraction(-rest(e), e[x]) for e in es if e[x] < 0]
        if bug == 'rational':
            v = (max(lo) + min(hi)) / 2 if lo and hi else max(lo) if lo else min(hi)
        else:
            lo, hi = [math.ceil(b) for b in lo], [math.floor(b) for b in hi]
            v = max(lo) if lo else min(hi)
            if hi and v > min(hi): return '分からない', None
        val[x] = v
    return '反例あり', {x: v for x, v in val.items() if x}

# ==== 確かめる側。上の関数は 1 つも使わない。証拠には「どれを何倍して足すか」しか無いので、式は自分で計算し直す
def check_proof(hyps, goal, steps):
    """証拠の最後が「負の数 ≥ 0」になれば None、だめなら理由"""
    def ge(a, b, k):                                  # a - b - k ≥ 0
        return {x: a.get(x, 0) - b.get(x, 0) - (k if x == '' else 0) for x in {*a, *b, ''}}
    done = []
    for s in steps:
        if s[0] in ('hyp', 'goal'):
            a, rel, b = hyps[s[1]] if s[0] == 'hyp' else goal
            if s[0] == 'goal': rel = {'<=': '>', '<': '>=', '>=': '<', '>': '<='}[rel]
            if rel == '=': e = ge(a, b, 0) if s[2] else ge(b, a, 0)
            else: e = {'<=': ge(b, a, 0), '<': ge(b, a, 1), '>=': ge(a, b, 0), '>': ge(a, b, 1)}[rel]
        elif s[0] == 'add':
            _, p, i, q, j = s
            if p < 0 or q < 0: return '負の数を掛けている'
            e = {x: p * done[i].get(x, 0) + q * done[j].get(x, 0) for x in {*done[i], *done[j]}}
        else:
            _, i, d = s
            if d <= 0 or any(c % d for x, c in done[i].items() if x): return '係数が割り切れない'
            e = {x: c // d for x, c in done[i].items()}   # 定数だけ端数を切り捨てる
        done.append(e)
    if done and not any(c for x, c in done[-1].items() if x) and done[-1][''] < 0: return None
    return '最後が「負の数 ≥ 0」でない'
def holds(p, val):
    a, rel, b = p
    u, v = (sum(c * (val[x] if x else 1) for x, c in e.items()) for e in (a, b))
    return {'<=': u <= v, '<': u < v, '=': u == v, '>=': u >= v, '>': u > v}[rel]
def check_counterexample(hyps, goal, val):
    names = {x for a, _, b in hyps + [goal] * bool(goal) for x in {**a, **b} if x}
    val = {**{x: 0 for x in names}, **val}            # 途中で消えて残らなかった変数は 0
    if any(v != int(v) for v in val.values()): return '整数でない'
    if not all(holds(h, val) for h in hyps): return '仮定が成り立たない'
    if goal and holds(goal, val): return '結論が成り立ってしまう'
    return None
def answer(c, bug=None, check=True):
    kind, ev = search(*c, bug)
    if check and kind != '分からない':
        why = (check_proof if kind == '証明した' else check_counterexample)(*c, ev)
        if why: return '分からない', why
    return kind, ev

# ==== 見せる
def show(e):
    out = ''
    for x in variables(e) + ['']:
        c = e.get(x, 0)
        if c == 0 and (x or out): continue
        t = str(abs(c)) if not x else x if abs(c) == 1 else f'{abs(c)}*{x}'
        out += (' - ' if c < 0 else ' + ') + t if out else ('-' if c < 0 else '') + t
    return out + ' ≥ 0'
def recompute(hyps, goal, steps):
    """表示のために、証拠の各段の式を出す（確かめる側と同じ計算。使われた段だけ残す）"""
    exprs = []
    for s in steps:
        if s[0] in ('hyp', 'goal'):
            a, rel, b = hyps[s[1]] if s[0] == 'hyp' else goal
            if s[0] == 'goal': rel = {'<=': '>', '<': '>=', '>=': '<', '>': '<='}[rel]
            if rel in ('>', '>=') or (rel == '=' and s[2]): a, b = b, a
            e = lin(1, b, -1, a); e[''] = e.get('', 0) - (rel in '<>')
        elif s[0] == 'add': e = lin(s[1], exprs[s[2]], s[3], exprs[s[4]])
        else: e = {x: c // s[2] for x, c in exprs[s[1]].items()}
        exprs.append(e)
    need, todo = set(), [len(steps) - 1]
    while todo:
        n = todo.pop(); need.add(n); s = steps[n]
        todo += [s[2], s[4]] if s[0] == 'add' else [s[1]] if s[0] == 'div' else []
    return exprs, sorted(need)
def trace(text):
    c = claim(text); kind, ev = answer(c)
    print(f'{text}\n  → {kind}')
    if kind == '反例あり': print('   ', ', '.join(f'{x} = {v}' for x, v in sorted(ev.items()))); return
    if kind != '証明した': return
    exprs, need = recompute(*c, ev); no = {n: k + 1 for k, n in enumerate(need)}
    for n in need:
        s = ev[n]
        why = {'hyp': lambda: f'仮定 {s[1] + 1}', 'goal': lambda: '結論の否定',
               'add': lambda: f'({no[s[2]]}) を {s[1]} 倍 + ({no[s[4]]}) を {s[3]} 倍', 'div': lambda: f'({no[s[1]]}) を {s[2]} で割って切り捨てる'}[s[0]]()
        print(f'    ({no[n]}) {show(exprs[n])}    {why}')

# ==== 証拠を Lean の証明に書き出す。omega は使わない。各段の式は Lean が自分で計算して比べる
LEAN_HEAD = """-- omega.py が書き出したもの。実行: python3 omega.py --lean（書き出して、本物の Lean に検査させる）
-- 式は係数の並びで持つ。先頭が定数、残りが変数の係数。値の並びの先頭は 1
def ev : List Int → List Int → Int
  | c :: cs, v :: vs => c * v + ev cs vs
  | _, _ => 0
def comb (p q : Int) : List Int → List Int → List Int
  | [], ys => ys.map (q * ·)
  | x :: xs, [] => p * x :: comb p q xs []
  | x :: xs, y :: ys => (p * x + q * y) :: comb p q xs ys
theorem ev_mul (d : Int) (xs v : List Int) : ev (xs.map (d * ·)) v = d * ev xs v := by
  induction xs generalizing v with
  | nil => simp [ev]
  | cons x xs ih => cases v <;> simp [ev, ih, Int.mul_add, Int.mul_assoc]
theorem ev_comb (p q : Int) (xs ys v : List Int) : ev (comb p q xs ys) v = p * ev xs v + q * ev ys v := by
  induction xs generalizing ys v with
  | nil => simp [comb, ev_mul, ev]
  | cons x xs ih =>
    cases ys <;> cases v <;> simp [ev, comb, ih, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.add_assoc, Int.add_left_comm]
-- 1 段ずつの正しさ。r は、書き出された次の式。Lean が計算した式と同じことを rfl で確かめる
theorem step_le {a b r v : List Int} (h : ev a v ≤ ev b v) (e : r = comb 1 (-1) b a) : 0 ≤ ev r v := by
  subst e; rw [ev_comb]; have := Int.sub_nonneg_of_le h; simpa [Int.sub_eq_add_neg, Int.neg_mul] using this
theorem step_lt {a b r v : List Int} (h : ev a (1 :: v) < ev b (1 :: v)) (e : r = comb 1 1 [-1] (comb 1 (-1) b a)) : 0 ≤ ev r (1 :: v) := by
  subst e; rw [ev_comb, ev_comb]; have := Int.sub_nonneg_of_le (Int.add_one_le_of_lt h)
  simpa [ev, Int.sub_eq_add_neg, Int.neg_mul, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm] using this
theorem step_add {x y r v : List Int} (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ ev x v) (hy : 0 ≤ ev y v)
    (e : r = comb p q x y) : 0 ≤ ev r v := by
  subst e; rw [ev_comb]; exact Int.add_nonneg (Int.mul_nonneg hp hx) (Int.mul_nonneg hq hy)
theorem step_div {xs r v : List Int} {c c' : Int} (d : Int) (hd : 0 < d) (h : 0 ≤ ev (c :: xs) (1 :: v))
    (e : xs = r.map (d * ·)) (e' : c' = c / d) : 0 ≤ ev (c' :: r) (1 :: v) := by
  subst e e'; simp only [ev, Int.mul_one, ev_mul] at *
  rw [← Int.add_mul_ediv_left c _ (Int.ne_of_gt hd)]; exact Int.ediv_nonneg h (Int.le_of_lt hd)
theorem step_end {v : List Int} {c : Int} (n : Nat) (h : 0 ≤ ev (c :: List.replicate n 0) (1 :: v)) (hc : c < 0) : False := by
  have z : ∀ (n : Nat) (v : List Int), ev (List.replicate n 0) v = 0 := by
    intro n; induction n with
    | zero => intro v; simp [ev]
    | succ n ih => intro v; cases v <;> simp [ev, List.replicate, ih]
  simp only [ev, z, Int.mul_one, Int.add_zero] at h; exact Int.not_le_of_gt hc h
"""
def to_lean(name, c, steps):
    hyps, goal = c
    vs = sorted({x for a, _, b in hyps + [goal] * bool(goal) for x in {**a, **b} if x})
    exprs, need = recompute(hyps, goal, steps)
    vec = lambda e: '[' + ', '.join(str(e.get(x, 0)) for x in [''] + vs) + ']'
    def term(e): return ' + '.join(([f'({c})*{x}' for x, c in e.items() if x and c]) + ([f'({e[""]})'] if e.get('') else [])) or '0'
    def prop(p, neg=False): return f'{term(p[0])} {({"<=": ">", "<": ">=", ">=": "<", ">": "<="}[p[1]] if neg else p[1]).replace("<=", "≤").replace(">=", "≥")} {term(p[2])}'
    V = '[' + ', '.join(['1'] + vs) + ']'
    out = [f'theorem {name} ({" ".join(vs)} : Int)' + ''.join(f' (h{i + 1} : {prop(h)})' for i, h in enumerate(hyps)) + f' : {prop(goal) if goal else "False"} := by']
    if goal: out += [f'  apply Decidable.byContradiction; intro g', f'  have g : {prop(goal, True)} := by ' + ({'<=': 'exact Int.lt_of_not_ge g', '<': 'exact Int.not_lt.mp g', '>=': 'exact Int.lt_of_not_ge g', '>': 'exact Int.not_lt.mp g'}[goal[1]])]
    for n in need:
        s = steps[n]
        if s[0] in ('hyp', 'goal'):
            a, rel, b = hyps[s[1]] if s[0] == 'hyp' else goal
            h = f'h{s[1] + 1}' if s[0] == 'hyp' else 'g'
            if s[0] == 'goal': rel = {'<=': '>', '<': '>=', '>=': '<', '>': '<='}[rel]
            if rel == '=': h = f'({"Int.le_of_eq " + h if not s[2] else "Int.le_of_eq " + h + ".symm"})'
            if rel in ('>', '>=') or (rel == '=' and s[2]): a, b = b, a
            strict = rel in '<>'
            tac = f'step_{"lt" if strict else "le"} (a := {vec(a)}) (b := {vec(b)}) (by simpa [ev, Int.add_comm, Int.add_left_comm, Int.add_assoc] using {h}) rfl'
        elif s[0] == 'add': tac = f'step_add {s[1]} ({s[3]}) (by decide) (by decide) s{s[2]} s{s[4]} rfl'
        else: tac = f'step_div {s[2]} (by decide) s{s[1]} rfl rfl'
        out.append(f'  have s{n} : 0 ≤ ev {vec(exprs[n])} {V} := {tac}')
    out.append(f'  exact step_end {len(vs)} s{need[-1]} (by decide)')
    return '\n'.join(out)
def run_lean(text, name):
    import pathlib, subprocess
    p = pathlib.Path(name); p.write_text(text)
    r = subprocess.run(['lean', '-DmaxErrors=1000000', str(p)],   # 既定では 100 個で打ち切られ、残りが通ったように見える
                       capture_output=True, text=True, timeout=600).stdout
    return r
def main_lean():
    here = __file__.rsplit('/', 1)[0] if '/' in __file__ else '.'
    parts = [LEAN_HEAD, '-- 1. 正しい版の証拠。全部通るはず']
    for i, t in enumerate(TRUE): parts.append(f'-- {t}\n' + to_lean(f'ok{i + 1}', claim(t), search(*claim(t))[1]))
    parts.append('#print axioms ok1\n-- 2. 壊した版が偽の主張に付けた証拠。全部エラーになるはず')
    bad = 0
    for bug in ('swapHyp', 'doubleStrict', 'negMul', 'divSome'):
        for t in FALSE:
            kind, ev = search(*claim(t), bug)
            if kind == '証明した': bad += 1; parts.append(f'-- {bug}: {t}\n' + to_lean(f'bad{bad}_{bug}', claim(t), ev))
    text = '\n'.join(parts) + '\n'
    r = run_lean(text, here + '/OmegaCert.lean'); lines = text.split('\n')
    where = {}
    for m in re.finditer(r'OmegaCert\.lean:(\d+):\d+: error: (.*)', r):
        th = next(l for l in reversed(lines[:int(m[1])]) if l.startswith('theorem ')).split()[1]
        where.setdefault(th, m[2])
    print(f'omega.py の証拠を、omega を使わない Lean の証明に書き出して、本物の Lean に検査させた（OmegaCert.lean）')
    print(f'  正しい版の証拠 {len(TRUE)} 本: エラーの出たもの {sum(k.startswith("ok") for k in where)}')
    print(f'  壊した版が偽の主張に付けた証拠 {bad} 本: エラーの出たもの {sum(k.startswith("bad") for k in where)}')
    for k, v in where.items(): print(f'    {k}: {v}')
    print('  そのほかのエラー:', sum(not k.startswith(('ok', 'bad')) for k in where)); print('  ' + next((l for l in r.split('\n') if 'axioms' in l), ''))
def main_real():
    """でたらめな主張を、本物の omega と比べる"""
    import tempfile
    rng = random.Random(1); cs = [rand_claim(rng, True) for _ in range(3000)][:1000]
    rng = random.Random(1); allc = [rand_claim(rng, True) for _ in range(3000)]
    names = lambda c: sorted({x for a, _, b in c[0] + [c[1]] for x in {**a, **b} if x})
    hard = [c for c in allc if answer(c)[0] == '分からない' and brute(c, names(c), 3) is None]
    for title, cs in (('はじめの 1,000 個', cs), ('小さい版が「分からない」と答えた、正しい主張の全部', hard)):
        def stmt(c):
            t = to_lean('t', c, search(*c, 'giveUp')[1]).split('\n')[0]
            return 'example' + t[len('theorem t'):] + ' omega'
        with tempfile.TemporaryDirectory() as d: r = run_lean('\n'.join(map(stmt, cs)) + '\n', d + '/t.lean')
        failed = {int(x) - 1 for x in re.findall(r't\.lean:(\d+):\d+: error: omega could not prove', r)}
        other = len(re.findall(r'error: (?!omega could not prove)', r))
        count = {}
        for i, c in enumerate(cs):
            key = (brute(c, names(c), 3) is None, answer(c)[0], '失敗' if i in failed else '証明'); count[key] = count.get(key, 0) + 1
        print(f'{title}（{len(cs)} 個、omega 以外のエラー {other}）')
        for (t, a, b), n in sorted(count.items(), key=str): print(f'  {"正しい" if t else "偽"}主張 / 小さい版: {a} / 本物の omega: {b}   {n}')

BUGS = ['swapHyp', 'doubleStrict', 'negMul', 'divSome', 'roundUp', 'rational', 'skipPair', 'giveUp']
BOXES = '4*k < n, n <= 4*m |- 4*k + 4 <= 4*m'
TRUE = [BOXES, 'a <= b, b < c |- a < c', 'x + y <= 5, y >= x |- 2*x <= 4', '2*x + 2*y = 7 |- False', 'x = 3 |- x >= 3',
        'x + y + z <= 4, x >= 1, y >= 2, z >= 1 |- x <= 1', '3*x <= 10, 3*y <= 10 |- x + y <= 6', '2*m <= a + b, a < b |- m < b',
        'x < y, y < z |- x + 2 <= z', '2*x + 3*y <= 6, x >= 0, y >= 0 |- x + y <= 3', '6*x + 4*y - 2*z = 3 |- False']
FALSE = ['4*k < n, n <= 4*m |- 4*k + 8 <= 4*m', '4*k < n, n <= 4*m |- 4*m <= 4*k + 4', 'a < b |- b < a', 'x <= y |- x < y', 'x < y |- x + 2 <= y',
         'x <= 3, y <= 5 |- x <= y', '2*x + 2*y + z <= 3, z >= 1 |- x + y <= 0', '2*x <= 5 |- x <= 1', '|- x >= 0',
         'x >= 1, x >= y |- y >= 1']   # 最後の 1 本は、negMul を手で書いた主張が捕まえないと分かってから足した
BIG = ('27 <= 11*x + 13*y, 11*x + 13*y <= 45, -10 <= 7*x - 9*y, 7*x - 9*y <= 4 |- False')

def rand_claim(rng, box):
    names = 'xyz'[:rng.choice([2, 3])]; n = lambda k: rng.randint(-k, k)
    def rel(ops):
        e = {x: c for x in names if (c := n(4))}
        return e, rng.choice(ops), {'': n(8)}
    hyps = [rel(['<=', '<', '>=', '>', '='] if rng.random() < .5 else ['<=', '<']) for _ in range(rng.randint(2, 4))]
    if box: hyps += [h for x in names for h in (({x: 1}, '<=', {'': 3}), ({x: 1}, '>=', {'': -3}))]
    return hyps, rel(['<=', '<', '>=', '>'])
def brute(c, names, B):
    """-B..B の範囲で、仮定が成り立ち結論が成り立たない値を探す"""
    return next((v for t in itertools.product(range(-B, B + 1), repeat=len(names))
                 if (v := dict(zip(names, t))) and all(holds(h, v) for h in c[0]) and not (c[1] and holds(c[1], v))), None)
KINDS = ['証明した', '反例あり', '分からない']

def main():
    print('## 1. 通し例'); trace(BOXES)
    print('\n## 2. 仕組みを 1 つ外すと、通し例はどうなるか')
    print('  締め付け（割って切り捨てる）を外す:', *[str(x) if isinstance(x, str) else {k: str(v) for k, v in x.items()} for x in search(*claim(BOXES), 'rational')])
    print('  結論の否定を入れない:'); trace('4*k < n, n <= 4*m |- False')
    print('\n## 3. 反例を出す・分からない'); trace('4*k < n, n <= 4*m |- 4*k + 8 <= 4*m'); trace(BIG)
    print('\n## 4. 手で書いた主張')
    print(f'  正しい主張 {len(TRUE)} 本、偽の主張 {len(FALSE)} 本。数は「検査なし → 検査あり」')
    for t in TRUE: assert not brute(claim(t), sorted({x for a, _, b in claim(t)[0] + [claim(t)[1]] * bool(claim(t)[1]) for x in {**a, **b} if x}), 6), t
    for t in FALSE: assert brute(claim(t), sorted({x for a, _, b in claim(t)[0] + [claim(t)[1]] for x in {**a, **b} if x}), 6), t
    for bug in [None] + BUGS:
        k = lambda ts, kind: ' → '.join(str(sum(answer(claim(t), bug, ch)[0] == kind for t in ts)) for ch in (False, True))
        print(f'  {bug or "正しい版":12} 正しい主張を証明 {k(TRUE, KINDS[0])}｜偽を証明 {k(FALSE, KINDS[0])}｜正しい主張に反例 {k(TRUE, KINDS[1])}｜偽に反例 {k(FALSE, KINDS[1])}')
        for t in FALSE:
            if bug and bug != 'giveUp' and answer(claim(t), bug, False)[0] == KINDS[0]: print(f'      偽なのに証明した: {t}   検査器: {answer(claim(t), bug)[1]}')
        for t in TRUE:
            if bug and answer(claim(t), bug, False)[0] == KINDS[1]: print(f'      正しいのに反例: {t}   {({x: str(v) for x, v in answer(claim(t), bug, False)[1].items()})}   検査器: {answer(claim(t), bug)[1]}')
    print('\n## 5. でたらめな主張 3,000 個。どの変数も -3 以上 3 以下、という仮定を入れてあるので、総当たりで正しいか偽かが決まる')
    rng = random.Random(1); cs = [rand_claim(rng, True) for _ in range(3000)]
    names = lambda c: sorted({x for a, _, b in c[0] + [c[1]] for x in {**a, **b} if x})
    truth = [brute(c, names(c), 3) is None for c in cs]
    print(f'  正しい主張 {sum(truth)}、偽の主張 {len(cs) - sum(truth)}')
    for bug in [None] + BUGS:
        r = {ch: [answer(c, bug, ch)[0] for c in cs] for ch in (False, True)}
        k = lambda t, kind: ' → '.join(str(sum(a == kind and b == t for a, b in zip(r[ch], truth))) for ch in (False, True))
        print(f'  {bug or "正しい版":12} 正しい主張を証明 {k(True, KINDS[0])}｜偽を証明 {k(False, KINDS[0])}｜正しい主張に反例 {k(True, KINDS[1])}｜偽に反例 {k(False, KINDS[1])}｜分からない（正しい主張） {k(True, KINDS[2])}｜（偽） {k(False, KINDS[2])}')
    print('\n## 6. でたらめな主張 3,000 個、範囲の仮定なし。総当たりは -8〜8 だけ')
    print('  「証明した」のに範囲の中に反例があれば間違い。範囲の中に反例が無くても、外にあるかもしれないので「正しい」とは数えない')
    rng = random.Random(2); cs = [rand_claim(rng, False) for _ in range(3000)]
    count = {}
    for c in cs:
        key = (answer(c)[0], brute(c, names(c), 8) is not None); count[key] = count.get(key, 0) + 1
    for kind in KINDS: print(f'  {kind}: 範囲の中に反例がある {count.get((kind, True), 0)}、無い {count.get((kind, False), 0)}')

if __name__ == '__main__': {'--lean': main_lean, '--real': main_real}.get(sys.argv[-1], main)()
