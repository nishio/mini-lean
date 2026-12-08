"""step7 のテストに使う書き出しを作る（2026-12-09）。
Fx.lean を Lean 4.36.0 で読み、leanexport で書き出し、一部を書き換えた版を作る。
実行: python3 make_fixtures.py（このディレクトリで。toolchain の lean・leanexport が PATH にあること）
"""
import json, os, subprocess, pathlib
here = pathlib.Path(__file__).resolve().parent
os.chdir(here)
prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
subprocess.check_call(['lean', '-o', 'Fx.olean', 'Fx.lean'])
env = dict(os.environ, LEAN_PATH=f'{here}:{prefix}/lib/lean')
def export(decls):
    out = subprocess.check_output(['leanexport', 'Fx', '--', *decls], env=env, text=True)
    return [json.loads(l) for l in out.splitlines()]
def write(name, lines):
    with open(name, 'w') as f:
        for o in lines:
            f.write(json.dumps(o, ensure_ascii=False, separators=(',', ':')) + '\n')
def names(lines):
    t = {0: ''}
    for o in lines:
        for k in ('str', 'num'):
            if k in o and 'in' in o:
                p = t[o[k]['pre']]
                s = o[k]['str'] if k == 'str' else str(o[k]['i'])
                t[o['in']] = (p + '.' if p else '') + s
    return t
def find_decl(lines, name):
    t = names(lines)
    for i, o in enumerate(lines):
        for k in ('def', 'thm'):
            if k in o and t[o[k]['name']] == name:
                return i, k
    raise KeyError(name)
def new_ie(lines):
    return max(o['ie'] for o in lines if 'ie' in o) + 1
def const_ie(lines, name):
    t = names(lines)
    for o in lines:
        if 'const' in o and t[o['const']['name']] == name and o['const']['us'] == []:
            return o['ie']
    raise KeyError(name)
def ind_index(lines):
    return next(i for i, o in enumerate(lines) if 'inductive' in o)

base = export(['fst', 'snd', 'LEqN', 'snd_eq'])
for o in base:
    if 'thm' in o and 'value' not in o['thm']:
        raise SystemExit('定理の値が書き出されていない')
write('fx.ndjson', base)

# 1. snd の値を fst の値にすり替える。snd_eq は計算すると LEqN 0 1 になり、拒まれるはず
swap = json.loads(json.dumps(base))
i_fst, _ = find_decl(swap, 'fst'); i_snd, _ = find_decl(swap, 'snd')
swap[i_snd]['def']['value'] = swap[i_fst]['def']['value']
write('fx-swap.ndjson', swap)

# 2. snd の宣言を最後（snd_eq より後）に動かす。snd_eq を検査するとき、使う定数がまだ無い
#    （名前・式の表の行は動かさない。表は宣言より前に出ていないと読めない）
order = json.loads(json.dumps(base))
i_snd, _ = find_decl(order, 'snd')
order.append(order.pop(i_snd))
write('fx-order.ndjson', order)

# 3. Nat.succ の型を (Nat → Nat) → Nat にする。Nat が矢印の左の左に出る（正でない）
neg = json.loads(json.dumps(base))
nat = const_ie(neg, 'Nat'); k = new_ie(neg)
bi = {'binderInfo': 'default', 'name': 0}
extra = [{'ie': k, 'forallE': dict(bi, type=nat, body=nat)},
         {'ie': k + 1, 'forallE': dict(bi, type=k, body=nat)}]
j = ind_index(neg)
neg[j]['inductive']['ctors'][1]['type'] = k + 1
neg[j:j] = extra
write('fx-neg.ndjson', neg)

# 4. 宇宙変数を使う myid と、それを使う useId。どちらも step7 では通らないはず
write('fx-univ.ndjson', export(['myid', 'useId']))

# 5. （観察）Nat を Prop に置き、snd の値も fst にすり替える。証明の無関係性で snd_eq が通るはず
prop = json.loads(json.dumps(swap))
k = new_ie(prop); j = ind_index(prop)
prop[j]['inductive']['types'][0]['type'] = k
prop[j:j] = [{'ie': k, 'sort': 0}]
write('fx-prop.ndjson', prop)
print('ok')
