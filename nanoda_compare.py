"""step12: テストの書き出しと Init.Prelude を、別に書かれた検査器 nanoda_bin（Lean 4.36.0 の toolchain に入っている）にも検査させ、
連載の検査器の答え（合格させる書き出しは通る、落とさせる書き出しは拒む）と同じかを見る（2026-12-09）。
実行: python3 nanoda_compare.py（toolchain の nanoda_bin が PATH にあること）
nanoda_bin は、名前・宇宙・式の番号が、出てくる順に 0 から続いていることを求める。書き換えた書き出しは番号の並びが崩れているので、
出てくる順に振り直してから渡す（中身は変えない）。nanoda_bin は書き出しの全部を検査し、1 つでも拒めば書き出し全体を拒む。
"""
import json, os, subprocess, sys, tempfile, pathlib
here = pathlib.Path(__file__).resolve().parent


def renumber(lines: list[str]) -> list[str]:
    """番号を出てくる順に振り直す。同じ式の行が 2 度あれば 1 つにまとめる（書き出しは同じ式を 1 度しか書かない約束）"""
    objs = [json.loads(l) for l in lines]
    mp = {'in': {0: 0}, 'il': {0: 0}, 'ie': {}}
    seenExpr: dict = {}
    for o in objs:
        for k in ('in', 'il'):
            if k in o:
                mp[k][o[k]] = len(mp[k])
    N, L = (lambda i: mp['in'][i]), (lambda i: mp['il'][i])
    E = lambda i: mp['ie'][i]
    out = []
    for o in objs:
        o = json.loads(json.dumps(o))
        if 'in' in o:
            o['in'] = N(o['in'])
            for k in ('str', 'num'):
                if k in o:
                    o[k]['pre'] = N(o[k]['pre'])
        elif 'il' in o:
            o['il'] = L(o['il'])
            if 'succ' in o:
                o['succ'] = L(o['succ'])
            for k in ('max', 'imax'):
                if k in o:
                    o[k] = [L(x) for x in o[k]]
            if 'param' in o:
                o['param'] = N(o['param'])
        elif 'ie' in o:
            old = o.pop('ie')
            if 'sort' in o:
                o['sort'] = L(o['sort'])
            if 'const' in o:
                o['const'] = {'name': N(o['const']['name']), 'us': [L(x) for x in o['const']['us']]}
            if 'app' in o:
                o['app'] = {'fn': E(o['app']['fn']), 'arg': E(o['app']['arg'])}
            for k in ('lam', 'forallE'):
                if k in o:
                    o[k] = dict(o[k], name=N(o[k]['name']), type=E(o[k]['type']), body=E(o[k]['body']))
            if 'letE' in o:
                v = o['letE']
                o['letE'] = dict(v, name=N(v['name']), type=E(v['type']), value=E(v['value']), body=E(v['body']))
            if 'proj' in o:
                v = o['proj']
                o['proj'] = dict(v, typeName=N(v['typeName']), struct=E(v['struct']))
            key = json.dumps(o, sort_keys=True)
            if key in seenExpr:
                mp['ie'][old] = seenExpr[key]
                continue
            seenExpr[key] = mp['ie'][old] = len(seenExpr)
            o['ie'] = mp['ie'][old]
        else:
            for k in ('def', 'thm', 'opaque', 'axiom', 'quot'):
                if k in o:
                    v = o[k]
                    v['name'] = N(v['name'])
                    v['type'] = E(v['type'])
                    if 'value' in v:
                        v['value'] = E(v['value'])
                    v['levelParams'] = [N(x) for x in v['levelParams']]
                    if 'all' in v:
                        v['all'] = [N(x) for x in v['all']]
            if 'inductive' in o:
                v = o['inductive']
                for t in v['types']:
                    t['name'] = N(t['name']); t['type'] = E(t['type'])
                    t['levelParams'] = [N(x) for x in t['levelParams']]; t['all'] = [N(x) for x in t['all']]
                for c in v['ctors']:
                    c['name'] = N(c['name']); c['type'] = E(c['type']); c['induct'] = N(c['induct'])
                    c['levelParams'] = [N(x) for x in c['levelParams']]
                for r in v['recs']:
                    r['name'] = N(r['name']); r['type'] = E(r['type'])
                    r['levelParams'] = [N(x) for x in r['levelParams']]; r['all'] = [N(x) for x in r['all']]
                    for ru in r['rules']:
                        ru['ctor'] = N(ru['ctor']); ru['rhs'] = E(ru['rhs'])
        out.append(json.dumps(o, ensure_ascii=False, separators=(',', ':')))
    return out


def nanoda(lines: list[str]) -> tuple[bool, str]:
    with tempfile.TemporaryDirectory() as d:
        ex = pathlib.Path(d) / 'export.ndjson'
        ex.write_text('\n'.join(renumber(lines)) + '\n')
        cfg = pathlib.Path(d) / 'cfg.json'
        cfg.write_text(json.dumps({'export_file_path': str(ex), 'use_stdin': False, 'unsafe_permit_all_axioms': True,
                                   'unpermitted_axiom_hard_error': False, 'nat_extension': True,
                                   'string_extension': True, 'print_success_message': False}))
        p = subprocess.run(['nanoda_bin', str(cfg)], capture_output=True, text=True)
        # panic の行は「thread 'main' (番号) panicked at 場所:」と、次の行の中身。番号は実行ごとに変わるので落とす
        msg = (p.stdout + p.stderr).strip().splitlines()
        if msg and msg[0].startswith("thread 'main'") and 'panicked at ' in msg[0]:
            return p.returncode == 0, msg[0].split('panicked at ')[1] + ' ' + (msg[1] if len(msg) > 1 else '')
        return p.returncode == 0, (msg[0] if msg else '')


FIXTURES_POS = ['export-fixtures/fx.ndjson', 'univ-fixtures/fx8.ndjson', 'params-fixtures/fx9.ndjson',
                'index-fixtures/fx10.ndjson', 'detail-fixtures/fx11.ndjson', 'finish-fixtures/fx12.ndjson']
FIXTURES_NEG = ['export-fixtures/fx-swap.ndjson', 'export-fixtures/fx-order.ndjson', 'export-fixtures/fx-neg.ndjson',
                'univ-fixtures/fx8-arity.ndjson', 'univ-fixtures/fx8-cumul.ndjson', 'univ-fixtures/fx8-imax.ndjson',
                'univ-fixtures/fx8-undecl.ndjson', 'params-fixtures/fx9-nonuniform.ndjson',
                'params-fixtures/fx9-fieldlevel.ndjson', 'index-fixtures/fx10-loose.ndjson',
                'detail-fixtures/fx11-letbad.ndjson', 'detail-fixtures/fx11-propproj.ndjson',
                'finish-fixtures/fx12-opaque.ndjson', 'finish-fixtures/fx12-mutualneg.ndjson',
                'finish-fixtures/fx12-nestedneg.ndjson']
FIXTURES_OBS = ['export-fixtures/fx-prop.ndjson']   # 書き出しのとおりに検査すれば通る書き換え（step7.3 の観察）

if __name__ == '__main__':
    for kind, fs in (('合格させる', FIXTURES_POS), ('落とさせる', FIXTURES_NEG), ('観察', FIXTURES_OBS)):
        for f in fs:
            ok, msg = nanoda((here / f).read_text().splitlines())
            print(f'{kind}\t{f}\t{"通した" if ok else "拒んだ"}\t{"" if ok else msg[:120]}')
    ok, msg = nanoda((here / 'prelude.ndjson').read_text().splitlines())
    print(f'Init.Prelude\tprelude.ndjson\t{"通した" if ok else "拒んだ"}\t{"" if ok else msg[:120]}')
