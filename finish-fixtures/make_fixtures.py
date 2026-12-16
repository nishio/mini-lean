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

# 6. 2026-12-16: Lean Kernel Arena（https://arena.lean-lang.org/ ）のテストが見つけた抜けを確かめる書き出し。
#    Arena のファイルは使わず、Fx12.lean の終わりに足した小さな宣言を書き出して、書き換える
def name_id(lines, name):
    return next(k for k, s in names(lines).items() if s == name)
def use_name(lines, old, new):
    """名前 old を使っている所（宣言の名前、定数、構成子の一覧）を、名前 new に付け替える。
    new の名前の行（と、その前の部分の行）が old の行より後ろにあれば、old の行の前へ動かす"""
    a, b = name_id(lines, old), name_id(lines, new)
    f = lambda x: b if x == a else x
    for o in lines:
        if 'const' in o and 'ie' in o:
            o['const']['name'] = f(o['const']['name'])
        for k in ('def', 'thm', 'opaque', 'axiom', 'quot'):
            if k in o:
                o[k]['name'] = f(o[k]['name'])
                if 'all' in o[k]:
                    o[k]['all'] = [f(x) for x in o[k]['all']]
        if 'inductive' in o:
            v = o['inductive']
            for x in v['types']:
                x['name'] = f(x['name']); x['all'] = [f(y) for y in x['all']]; x['ctors'] = [f(y) for y in x['ctors']]
            for c in v['ctors']:
                c['name'] = f(c['name']); c['induct'] = f(c['induct'])
            for r in v['recs']:
                r['name'] = f(r['name']); r['all'] = [f(y) for y in r['all']]
                for ru in r['rules']:
                    ru['ctor'] = f(ru['ctor'])
    line = lambda nid: next(i for i, o in enumerate(lines) if o.get('in') == nid)
    chain = []          # new の名前の行と、その前の部分の行（外側から）
    while b != 0:
        chain.insert(0, lines[line(b)])
        b = (chain[0].get('str') or chain[0].get('num'))['pre']
    for o in chain:
        i = lines.index(o)
        if i > line(a):
            lines.insert(line(a), lines.pop(i))

# 6.0 通るはず: 構成子の引数の型を計算すると、再帰する引数になる（constType RedCtor RedCtor、Nat → constType RedCtor Nat）
write('fxarena-reducector.ndjson', export(['redDepth_node', 'redDepth_fn']))

# 6.1 notProp : Nat := 0 を、定理（thm）として書き出した形にする。定理の型は命題でなければならない
nt = export(['notProp'])
i, k = find_decl(nt, 'notProp')
d = nt[i][k]
nt[i] = {'thm': {'name': d['name'], 'levelParams': d['levelParams'], 'type': d['type'], 'value': d['value'], 'all': d['all']}}
write('fxarena-nonpropthm.ndjson', nt)

# 6.2 dupLevel.{u} の宇宙変数を u, u にする（定義）
dl = export(['dupLevel'])
i, k = find_decl(dl, 'dupLevel')
dl[i][k]['levelParams'] = dl[i][k]['levelParams'] * 2
write('fxarena-duplevel-def.ndjson', dl)

# 6.3 DupLevelInd.{u} の宇宙変数を u, u にする（帰納型。構成子は無く、型に自分は出てこない）
di = export(['DupLevelInd'])
j = find_ind(di, 'DupLevelInd')
t0 = di[j]['inductive']['types'][0]
t0['levelParams'] = t0['levelParams'] * 2
write('fxarena-duplevel-ind.ndjson', di)

# 6.4 定義 dupRecDef の名前を DupRec.rec にする。後から来る帰納型 DupRec の再帰子と名前がぶつかる
dr = export(['dupRecDef', 'DupRec'])
use_name(dr, 'dupRecDef', 'DupRec.rec')
assert find_decl(dr, 'DupRec.rec')[0] < find_ind(dr, 'DupRec')
write('fxarena-duprec.ndjson', dr)

# 6.5 構成子 CtorRec.mk の名前を CtorRec.rec にする。自分の再帰子と名前がぶつかる
cr = export(['CtorRec'])
use_name(cr, 'CtorRec.mk', 'CtorRec.rec')
write('fxarena-ctorrec.ndjson', cr)

# 6.6 構成子 DupCtor.b の名前を DupCtor.a にする。同じ名前の構成子が 2 つになる
dc = export(['DupCtor'])
use_name(dc, 'DupCtor.b', 'DupCtor.a')
write('fxarena-dupctor.ndjson', dc)

# 6.7 projAfter の値 fun x => True.intro を、fun x => x.3（PropAfter の 3 番目のフィールド last の射影）にする。
#     last は証明で、型も data に依存しないが、前にある aboutData の型が、命題でないフィールド data に依存する
pa = export(['projAfter'])
i, k = find_decl(pa, 'projAfter')
lam = by_ie(pa, pa[i][k]['value'])        # fun (x : PropAfter) => True.intro
assert 'lam' in lam, lam
n = new_index(pa, 'ie')
extra = [{'ie': n, 'bvar': 0},
         {'ie': n + 1, 'proj': {'typeName': name_id(pa, 'PropAfter'), 'idx': 3, 'struct': n}},
         {'ie': n + 2, 'lam': dict(lam['lam'], body=n + 1)}]
pa[i][k]['value'] = n + 2
pa[i:i] = extra
write('fxarena-projafter.ndjson', pa)

# 6.8 ErasedOcc.mk の引数の型 constType Nat (ErasedOcc α) を constType Nat (ErasedOcc Nat) にする。
#     計算すると Nat になって消える所だが、型の引数を変えた形で自分が出てくる
eo = export(['ErasedOcc'])
j = find_ind(eo, 'ErasedOcc')
ctor = eo[j]['inductive']['ctors'][0]
f0 = by_ie(eo, ctor['type'])               # Π (α : Type), constType Nat (ErasedOcc α) → ErasedOcc α
f1 = by_ie(eo, f0['forallE']['body'])      # Π (a : constType Nat (ErasedOcc α)), ErasedOcc α
a1 = by_ie(eo, f1['forallE']['type'])      # constType Nat (ErasedOcc α)
occ = by_ie(eo, a1['app']['arg'])          # ErasedOcc α
n = new_index(eo, 'ie')
extra = [{'ie': n, 'app': {'fn': occ['app']['fn'], 'arg': const_ie(eo, 'Nat')}},   # ErasedOcc Nat
         {'ie': n + 1, 'app': {'fn': a1['app']['fn'], 'arg': n}},                  # constType Nat (ErasedOcc Nat)
         {'ie': n + 2, 'forallE': dict(f1['forallE'], type=n + 1)},
         {'ie': n + 3, 'forallE': dict(f0['forallE'], body=n + 2)}]
ctor['type'] = n + 3
eo[j:j] = extra
write('fxarena-erasedocc.ndjson', eo)
print('ok')
