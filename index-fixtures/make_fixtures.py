"""step10 のテストに使う書き出しを作る（2026-12-09）。
Fx10.lean を Lean 4.36.0 で読み、leanexport で書き出し、一部を書き換えた版を作る。
実行: python3 make_fixtures.py（このディレクトリで。toolchain の lean・leanexport が PATH にあること）
"""
import json, os, subprocess, pathlib
here = pathlib.Path(__file__).resolve().parent
os.chdir(here)
prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
subprocess.check_call(['lean', '-o', 'Fx10.olean', 'Fx10.lean'])
env = dict(os.environ, LEAN_PATH=f'{here}:{prefix}/lib/lean')
def export(decls):
    out = subprocess.check_output(['leanexport', 'Fx10', '--', *decls], env=env, text=True)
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
def find_ind(lines, name):
    t = names(lines)
    for i, o in enumerate(lines):
        if 'inductive' in o and t[o['inductive']['types'][0]['name']] == name:
            return i
    raise KeyError(name)
def by_ie(lines, ie):
    return next(o for o in lines if o.get('ie') == ie)
def new_index(lines, key):
    return max(o[key] for o in lines if key in o) + 1

pos = ['myEq_symm', 'myEq_subst', 'myCast', 'k_red', 'myLe_trans', 'vlen_one', 'vlen_eq', 'w5_eq',
       'MyEq.casesOn', 'MyLe.casesOn', 'Vec.casesOn']
write('fx10.ndjson', export(pos))

# 1. W5.mk の結果 W5 m n を W5 (Nat.succ m) n にする。フィールド m が添字にそのまま出なくなるので、
#    W5 は Prop にしか除去できなくなり、W5.rec.{1} を使う w5snd は拒まれるはず
lo = export(['w5_eq'])
j = find_ind(lo, 'W5')
t = names(lo)
mk = lo[j]['inductive']['ctors'][0]
f1 = by_ie(lo, mk['type'])                 # Π (n : Nat), …
f2 = by_ie(lo, f1['forallE']['body'])      # Π (m : Nat), W5 m n
res = by_ie(lo, f2['forallE']['body'])     # (W5 #0) #1
inner = by_ie(lo, res['app']['fn'])        # W5 #0
succ = next(o['ie'] for o in lo if 'const' in o and t[o['const']['name']] == 'Nat.succ')
k = new_index(lo, 'ie')
extra = [{'ie': k, 'app': {'fn': succ, 'arg': inner['app']['arg']}},     # Nat.succ m
         {'ie': k + 1, 'app': {'fn': inner['app']['fn'], 'arg': k}},       # W5 (Nat.succ m)
         {'ie': k + 2, 'app': {'fn': k + 1, 'arg': res['app']['arg']}},    # W5 (Nat.succ m) n
         {'ie': k + 3, 'forallE': dict(f2['forallE'], body=k + 2)},
         {'ie': k + 4, 'forallE': dict(f1['forallE'], body=k + 3)}]
mk['type'] = k + 4
lo[j:j] = extra
write('fx10-loose.ndjson', lo)
print('ok')
