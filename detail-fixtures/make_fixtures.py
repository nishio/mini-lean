"""step11 のテストに使う書き出しを作る（2026-12-09）。
Fx11.lean を Lean 4.36.0 で読み、leanexport で書き出し、一部を書き換えた版を作る。
実行: python3 make_fixtures.py（このディレクトリで。toolchain の lean・leanexport が PATH にあること）
"""
import json, os, subprocess, pathlib
here = pathlib.Path(__file__).resolve().parent
os.chdir(here)
prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
subprocess.check_call(['lean', '-o', 'Fx11.olean', 'Fx11.lean'])
env = dict(os.environ, LEAN_PATH=f'{here}:{prefix}/lib/lean')
def export(decls):
    out = subprocess.check_output(['leanexport', 'Fx11', '--', *decls], env=env, text=True)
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
        if 'inductive' in o and t[o['inductive']['types'][0]['name']] == name:
            return i
    raise KeyError(name)
def by_ie(lines, ie):
    return next(o for o in lines if o.get('ie') == ie)
def new_index(lines, key):
    return max(o[key] for o in lines if key in o) + 1

pos = ['letTwice_eq', 'letUnused', 'add_lit', 'mul_big', 'succ_lit', 'pred_lit', 'proj_snd', 'pair_eta',
       'fun_eta', 'hello', 'unbox']
write('fx11.ndjson', export(pos))

# 1. letUnused の let の値 2 を Bool.true にする（型 Nat と合わない）。中身では x を使わないので、
#    値の型を確かめなければ通ってしまう
lt = export(['letUnused', 'Bool'])
i, k = find_decl(lt, 'letUnused')
v = by_ie(lt, lt[i][k]['value'])
assert 'letE' in v, v
t = names(lt)
tru = next(o['ie'] for o in lt if 'const' in o and t[o['const']['name']] == 'Bool.true')
n = new_index(lt, 'ie')
d = lt.pop(i)              # Bool.true の式は letUnused より後ろで出るので、宣言を最後に動かす
d[k]['value'] = n
lt += [{'ie': n, 'letE': dict(v['letE'], value=tru)}, d]
write('fx11-letbad.ndjson', lt)

# 2. MyBox の入る宇宙を Type から Prop にする。命題の証明から数を射影で取り出す unbox は拒まれるはず
pb = export(['unbox'])
j = find_ind(pb, 'MyBox')
k = new_index(pb, 'ie')
pb[j:j] = [{'ie': k, 'sort': 0}]
pb[j + 1]['inductive']['types'][0]['type'] = k
write('fx11-propproj.ndjson', pb)
print('ok')
