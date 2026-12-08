"""step8 のテストに使う書き出しを作る（2026-12-09）。
Fx8.lean を Lean 4.36.0 で読み、leanexport で書き出し、一部を書き換えた版を作る。
実行: python3 make_fixtures.py（このディレクトリで。toolchain の lean・leanexport が PATH にあること）
"""
import json, os, subprocess, pathlib
here = pathlib.Path(__file__).resolve().parent
os.chdir(here)
prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
subprocess.check_call(['lean', '-o', 'Fx8.olean', 'Fx8.lean'])
env = dict(os.environ, LEAN_PATH=f'{here}:{prefix}/lib/lean')
def export(decls):
    out = subprocess.check_output(['leanexport', 'Fx8', '--', *decls], env=env, text=True)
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
        for k in ('def', 'thm', 'axiom', 'opaque'):
            if k in o and t[o[k]['name']] == name:
                return i, k
    raise KeyError(name)
def by_ie(lines, ie):
    return next(o for o in lines if o.get('ie') == ie)
def by_il(lines, il):
    return next(o for o in lines if o.get('il') == il)
def new_index(lines, key):
    return max(o[key] for o in lines if key in o) + 1

pos = ['useId', 'useIdProp', 'useConst', 'allA', 'natIn', 'fromUnit_eq', 'tt']
base = export(pos)
write('fx8.ndjson', base)

# 1. useId の中の myid に、宇宙を 2 つ当てはめる（myid の宇宙変数は 1 つ）
arity = json.loads(json.dumps(base))
i, k = find_decl(arity, 'useId')
t = names(arity)
def walk(ie, seen=set()):
    o = by_ie(arity, ie)
    if 'const' in o and t[o['const']['name']] == 'myid':
        return o
    for key in ('app', 'lam', 'forallE'):
        if key in o:
            for f in ('fn', 'arg', 'type', 'body'):
                if f in o[key]:
                    r = walk(o[key][f])
                    if r is not None:
                        return r
    return None
c = walk(arity[i][k]['value'])
c['const']['us'] = c['const']['us'] * 2
write('fx8-arity.ndjson', arity)

# 2. tt の型を Sort 2 から Sort 3 にする（Type : Type 2 と書く）。累積しないので拒まれるはず
cumul = json.loads(json.dumps(base))
i, k = find_decl(cumul, 'tt')
ty = by_ie(cumul, cumul[i][k]['type'])           # Sort 2
two = by_il(cumul, ty['sort'])                    # succ (succ zero)
il = new_index(cumul, 'il'); ie = new_index(cumul, 'ie')
cumul[i:i] = [{'il': il, 'succ': two['il']}, {'ie': ie, 'sort': il}]
cumul[i + 2][k]['type'] = ie
write('fx8-cumul.ndjson', cumul)

# 3. allA の型の宇宙 imax (u+1) u を max (u+1) u に書き換える。u が 0 のとき食い違うので拒まれるはず
imx = export(['allA'])
i, k = find_decl(imx, 'allA')
ty = by_ie(imx, imx[i][k]['type'])
lv = by_il(imx, ty['sort'])
assert 'imax' in lv, lv
il = new_index(imx, 'il'); ie = new_index(imx, 'ie')
imx[i:i] = [{'il': il, 'max': lv['imax']}, {'ie': ie, 'sort': il}]
imx[i + 2][k]['type'] = ie
write('fx8-imax.ndjson', imx)

# 4. myid の宇宙変数の宣言を消す。型と値の中の u が、宣言されていない宇宙変数になる
undecl = export(['myid'])
i, k = find_decl(undecl, 'myid')
undecl[i][k]['levelParams'] = []
write('fx8-undecl.ndjson', undecl)
print('ok')
