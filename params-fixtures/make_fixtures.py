"""step9 のテストに使う書き出しを作る（2026-12-09）。
Fx9.lean を Lean 4.36.0 で読み、leanexport で書き出し、一部を書き換えた版を作る。
実行: python3 make_fixtures.py（このディレクトリで。toolchain の lean・leanexport が PATH にあること）
"""
import json, os, subprocess, pathlib
here = pathlib.Path(__file__).resolve().parent
os.chdir(here)
prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
subprocess.check_call(['lean', '-o', 'Fx9.olean', 'Fx9.lean'])
env = dict(os.environ, LEAN_PATH=f'{here}:{prefix}/lib/lean')
def export(decls):
    out = subprocess.check_output(['leanexport', 'Fx9', '--', *decls], env=env, text=True)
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
def by_il(lines, il):
    return next(o for o in lines if o.get('il') == il)
def new_index(lines, key):
    return max(o[key] for o in lines if key in o) + 1

pos = ['len_two', 'fst_eq', 'leftmost_eq', 'and_left', 'or_comm\'', 'MyList0', 'Box1', 'MyList.casesOn']
write('fx9.ndjson', export(pos))

# 1. MyList0.cons の tail の型 MyList0 α を MyList0 Nat にする（型の引数が変わる再帰）。
#    本物の Lean のカーネルは「型の引数をそのまま当てて使え」と拒む
nu = export(['LEqN', 'MyList0'])  # Nat を先に出すため LEqN も
j = find_ind(nu, 'MyList0')
t = names(nu)
cons = nu[j]['inductive']['ctors'][1]
# cons : (α : Type) → α → MyList0 α → MyList0 α 。3 つめの Π の型（MyList0 α）を差し替える
f1 = by_ie(nu, cons['type'])                 # Π (α : Type), …
f2 = by_ie(nu, f1['forallE']['body'])        # Π (a : α), …
f3 = by_ie(nu, f2['forallE']['body'])        # Π (t : MyList0 α), MyList0 α
nat = next(o['ie'] for o in nu if 'const' in o and t[o['const']['name']] == 'Nat')
myl = next(o['ie'] for o in nu if 'const' in o and t[o['const']['name']] == 'MyList0')
k = new_index(nu, 'ie')
extra = [{'ie': k, 'app': {'fn': myl, 'arg': nat}},
         {'ie': k + 1, 'forallE': dict(f3['forallE'], type=k)},
         {'ie': k + 2, 'forallE': dict(f2['forallE'], body=k + 1)},
         {'ie': k + 3, 'forallE': dict(f1['forallE'], body=k + 2)}]
cons['type'] = k + 3
nu[j:j] = extra
write('fx9-nonuniform.ndjson', nu)

# 2. Box1 (α : Type 1) : Type 1 の入る宇宙を Type（Sort 1）に下げる。フィールド a : α は Type 1 なので大きすぎる
fl = export(['Box1'])
j = find_ind(fl, 'Box1')
ty = by_ie(fl, fl[j]['inductive']['types'][0]['type'])   # Π (α : Type 1), Sort 2
k = new_index(fl, 'ie')
one = next(o['il'] for o in fl if o.get('succ') == 0)    # 宇宙 1
fl[j:j] = [{'ie': k, 'sort': one}, {'ie': k + 1, 'forallE': dict(ty['forallE'], body=k)}]
fl[j + 2]['inductive']['types'][0]['type'] = k + 1
write('fx9-fieldlevel.ndjson', fl)
print('ok')
