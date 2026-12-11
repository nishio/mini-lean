"""step12 のテストに使う書き出しを作る（2026-12-09）。
Fx12.lean を Lean 4.36.0 で読み、leanexport で書き出し、一部を書き換えた版を作る。
実行: python3 make_fixtures.py（このディレクトリで。toolchain の lean・leanexport が PATH にあること）
"""
import json, os, subprocess, pathlib
here = pathlib.Path(__file__).resolve().parent
os.chdir(here)
prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
subprocess.check_call(['lean', '-o', 'Fx12.olean', 'Fx12.lean'])
env = dict(os.environ, LEAN_PATH=f'{here}:{prefix}/lib/lean')
def export(decls):
    out = subprocess.check_output(['leanexport', 'Fx12', '--', *decls], env=env, text=True)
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
def find_ind(lines, name):
    t = names(lines)
    for i, o in enumerate(lines):
        if 'inductive' in o and name in [t[x['name']] for x in o['inductive']['types']]:
            return i
    raise KeyError(name)
def by_ie(lines, ie):
    return next(o for o in lines if o.get('ie') == ie)
def new_index(lines, key):
    return max(o[key] for o in lines if key in o) + 1
def const_ie(lines, name):
    t = names(lines)
    return next(o['ie'] for o in lines if 'const' in o and t[o['const']['name']] == name and o['const']['us'] == [])

pos = ['isOdd_mk', 'quot_ind_ex', 'secret_refl', 'even_two', 'treeSize_ex', 'roseSize_ex',
       'IsEven.casesOn', 'Tree.casesOn', 'Rose.casesOn']
write('fx12.ndjson', export(pos))

# 1. secret_refl の型 Eq secret secret の右を 0 にする。opaque は展開しないので、secret と 0 は等しくないはず
op = export(['secret_refl', 'isOdd_mk'])
i, k = find_decl(op, 'secret_refl')
ty = by_ie(op, op[i][k]['type'])          # (Eq Nat secret) secret
zero = next(o['ie'] for o in op if o.get('natVal') == '0')
n = new_index(op, 'ie')
d = op.pop(i)
d[k]['type'] = n
op += [{'ie': n, 'app': {'fn': ty['app']['fn'], 'arg': zero}}, d]
write('fx12-opaque.ndjson', op)

# 2. Forest.cons の 1 つめの引数 Tree を (Tree → Nat) にする。Tree が、作る材料の関数の引数に出る（正でない）
ng = export(['treeSize_ex'])
j = find_ind(ng, 'Tree')
t = names(ng)
ctor = next(c for c in ng[j]['inductive']['ctors'] if t[c['name']] == 'Forest.cons')
f1 = by_ie(ng, ctor['type'])               # Π (a : Tree), Forest → Forest
tree, nat = const_ie(ng, 'Tree'), const_ie(ng, 'Nat')
n = new_index(ng, 'ie')
extra = [{'ie': n, 'forallE': {'binderInfo': 'default', 'name': 0, 'type': tree, 'body': nat}},
         {'ie': n + 1, 'forallE': dict(f1['forallE'], type=n)}]
ctor['type'] = n + 1
ng[j:j] = extra
write('fx12-mutualneg.ndjson', ng)

# 3. Rose.node の引数 List Rose を (List Rose → Nat) にする。入れ子の所が正でない位置になる
rn = export(['roseSize_ex'])
j = find_ind(rn, 'Rose')
node = rn[j]['inductive']['ctors'][0]
f1 = by_ie(rn, node['type'])               # Π (a : List Rose), Rose
nat = const_ie(rn, 'Nat')
n = new_index(rn, 'ie')
extra = [{'ie': n, 'forallE': {'binderInfo': 'default', 'name': 0, 'type': f1['forallE']['type'], 'body': nat}},
         {'ie': n + 1, 'forallE': dict(f1['forallE'], type=n)}]
node['type'] = n + 1
rn[j:j] = extra
write('fx12-nestedneg.ndjson', rn)
# 4. List.nil の型の引数 {α : Type u} を {α : Type (u+1)} にする。構成子の型の引数が、帰納型の型の引数と違う（12.8 の 1）
cp = export(['roseSize_ex'])
j = find_ind(cp, 'List')
t = names(cp)
nil = next(c for c in cp[j]['inductive']['ctors'] if t[c['name']] == 'List.nil')
f1 = by_ie(cp, nil['type'])               # Π {α : Type u}, List α
lv = next(o for o in cp if o.get('ie') == f1['forallE']['type'])['sort']   # Type u の宇宙 u+1
il = new_index(cp, 'il')
n = new_index(cp, 'ie')
extra = [{'il': il, 'succ': lv}, {'ie': n, 'sort': il},
         {'ie': n + 1, 'forallE': dict(f1['forallE'], type=n)}]
nil['type'] = n + 1
cp[j:j] = extra
write('fx12-ctorparam.ndjson', cp)

# 5. step13: インスタンスを通した 2 ^ 64 など（通るはず。直す前の連載の検査器は、計算の深さの上限に届いて拒んでいた）
write('fx13-natpow.ndjson', export(['pow64', 'sub_add_pow32']))
print('ok')
