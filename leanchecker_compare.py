"""step12: テストの書き出しと Init.Prelude を、本物の Lean のカーネル（Lean 4.36.0 の toolchain に入っている leanchecker の
--from-export）にも検査させ、連載の検査器の答えと比べる（2026-12-09）。
実行: python3 leanchecker_compare.py（toolchain の leanchecker が PATH にあること）
leanchecker は、拒むと「どの宣言を検査していて拒んだか」を出す。落とさせる書き出しは、それが狙った宣言かも見る。
nanoda_bin と違い、書き出しの番号の振り直しは要らなかったので、書き出しをそのまま渡す。
"""
import subprocess, pathlib, re, sys
here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here))   # 隣の nanoda_compare.py からテストの書き出しの一覧を借りる
from nanoda_compare import FIXTURES_POS, FIXTURES_NEG, FIXTURES_OBS

# 落とさせる書き出しの狙った宣言（finish.py の negatives と、step7 の fx-order）
TARGET = {'export-fixtures/fx-swap.ndjson': 'snd_eq', 'export-fixtures/fx-order.ndjson': 'snd_eq',
          'export-fixtures/fx-neg.ndjson': 'Nat', 'univ-fixtures/fx8-arity.ndjson': 'useId',
          'univ-fixtures/fx8-cumul.ndjson': 'tt', 'univ-fixtures/fx8-imax.ndjson': 'allA',
          'univ-fixtures/fx8-undecl.ndjson': 'myid', 'params-fixtures/fx9-nonuniform.ndjson': 'MyList0',
          'params-fixtures/fx9-fieldlevel.ndjson': 'Box1', 'index-fixtures/fx10-loose.ndjson': 'w5snd',
          'detail-fixtures/fx11-letbad.ndjson': 'letUnused', 'detail-fixtures/fx11-propproj.ndjson': 'MyBox.n',
          'finish-fixtures/fx12-opaque.ndjson': 'secret_refl', 'finish-fixtures/fx12-mutualneg.ndjson': 'Tree',
          'finish-fixtures/fx12-nestedneg.ndjson': 'Rose'}


def leanchecker(path: pathlib.Path) -> tuple[bool, str, str]:
    """通したか、拒んだときに検査していた宣言（出ないときは空）、理由の 1 行め"""
    p = subprocess.run(['leanchecker', '--from-export', str(path)], capture_output=True, text=True)
    out = (p.stdout + p.stderr).strip()
    if out.startswith('Lean default kernel accepts the solution'):
        return True, '', ''
    if 'rejects the solution: ' not in out:
        # elan の中継役が呼ばれたときなど。拒んだと数えないで止める（12.7 で足した）
        raise RuntimeError('leanchecker の答えが読めない: ' + out[:200])
    body = out.split('rejects the solution: ', 1)[-1]
    m = re.match(r"while replaying declaration '([^']+)':\n?(.*)", body, re.S)
    if m:
        return False, m.group(1), m.group(2).strip().split('\n')[0]
    return False, '', body.split('\n')[0]


if __name__ == '__main__':
    for kind, fs in (('合格させる', FIXTURES_POS), ('落とさせる', FIXTURES_NEG), ('観察', FIXTURES_OBS)):
        for f in fs:
            ok, decl, msg = leanchecker(here / f)
            t = TARGET.get(f)
            where = '' if ok else (f'{decl} で拒んだ' if decl else '宣言の名前なし')
            if t and not ok:
                where += '（狙った宣言）' if decl == t else f'（狙った宣言は {t}）'
            print(f'{kind}\t{f}\t{"通した" if ok else "拒んだ"}\t{where}\t{msg[:120]}')
    ok, decl, msg = leanchecker(here / 'prelude.ndjson')
    print(f'Init.Prelude\tprelude.ndjson\t{"通した" if ok else "拒んだ"}\t{decl}\t{msg[:120]}')
