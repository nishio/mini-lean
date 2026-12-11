"""12.7: python3 check_export.py <書き出し> [1 つの宣言の上限（秒）] [宣言の名前を書くファイル] [宣言ごとの時間を書くファイル]。連載の検査器（finish.py、壊していない版）に書き出しを 1 つ読ませ、report を出す。
宣言の表を引く所だけ fastenv.py で速くする。宣言 1,000 個ごとの進み具合と、5 秒を超えた宣言を標準エラーに出す"""
import sys, time, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))   # 隣の finish.py・fastenv.py
import finish, fastenv
lines = pathlib.Path(sys.argv[1]).read_text().splitlines()
t0 = time.perf_counter()
limit = float(sys.argv[2]) if len(sys.argv) > 2 else None   # 1 つの宣言の上限（秒）
trace = open(sys.argv[3], "w") if len(sys.argv) > 3 else None   # 検査を始める宣言の名前を書くファイル
times = open(sys.argv[4], "w") if len(sys.argv) > 4 else None   # 宣言ごとの時間を書くファイル（名前、種類、秒、落ちた理由）
st = fastenv.readExport(finish.correct, lines, progress=True, limit=limit, trace=trace, times=times)
print("seconds", round(time.perf_counter() - t0, 1))
for l in finish.report(st): print(l)
