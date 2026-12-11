"""連載の検査器（finish.py）の判定は変えずに、宣言の表を引く env_get だけを速くする。
finish.py の Env は「新しい宣言を前に足したリスト」で、env_get は前から順に探す。宣言が数万あると遅すぎるので、
読み終えた（確定した）宣言は名前の索引に入れ、確定した後に前に足された分（検査の途中で足した帰納型など）だけを順に探す。"""
import finish
_index: dict = {}
_committed = [0]
_orig_get = finish.env_get

def env_get(env, n):
    k = len(env) - _committed[0]
    if k < 0:
        return _orig_get(env, n)
    for d in env[:k]:
        if d.name == n:
            return d
    return _index.get(n)

def commit(env):
    """st.env が伸びたら呼ぶ。前に足された分を索引に入れる（同じ名前は前にある方＝新しい方が勝つ）"""
    k = len(env) - _committed[0]
    for d in reversed(env[:k]):
        _index[d.name] = d
    _committed[0] = len(env)

def reset():
    _index.clear(); _committed[0] = 0

finish.env_get = env_get

class TimeUp(BaseException):
    pass


def _alarm(signum, frame):
    raise TimeUp()


def readExport(m, lines, progress=False, limit=None, trace=None, times=None):
    """limit 秒を超えた宣言は検査を打ち切り、元の理由「時間切れ」で落とす（連載の検査器の答えではなく、測る側の都合）。
    trace にファイルを渡すと、検査を始める宣言の名前を 1 行ずつ書く"""
    import json, time, sys, signal
    if limit:
        signal.signal(signal.SIGALRM, _alarm)
    reset()
    st = finish.State(finish.Tables({0: ""}, {0: finish.LZero()}, {}), [], {}, [], [])
    t = st.tables
    for line in lines:
        o = json.loads(line)
        if "in" in o: t.names[o["in"]] = finish.readName(t, o)
        elif "il" in o: t.levels[o["il"]] = finish.readLevel(t, o)
        elif "ie" in o: t.exprs[o["ie"]] = finish.readExpr(t, o)
        elif "meta" in o: pass
        else:
            t0 = time.perf_counter()
            if trace:
                k = next(k for k in ("def", "thm", "opaque", "axiom", "quot", "inductive") if k in o)
                nid = o[k]["types"][0]["name"] if k == "inductive" else o[k]["name"]
                print(t.names.get(nid, nid), file=trace, flush=True)
            if limit:
                signal.setitimer(signal.ITIMER_REAL, limit)
            try:
                finish.readDecl(m, st, o)
            except TimeUp:
                k = next(k for k in ("def", "thm", "opaque", "axiom", "quot", "inductive") if k in o)
                v = o[k]
                names = [t.names[x["name"]] for x in v["types"]] + [t.names[c["name"]] for c in v["ctors"]] + \
                    [t.names[x["name"]] for x in v["recs"]] if k == "inductive" else [t.names[v["name"]]]
                res = finish.Result("時間切れ", names[0], "時間切れ", None, "時間切れ", f"{limit} 秒で終わらない")
                for n in names:
                    st.status[n] = res
                st.results.append(res)
            finally:
                if limit:
                    signal.setitimer(signal.ITIMER_REAL, 0)
            commit(st.env)
            dt = time.perf_counter() - t0
            if times and st.results:
                r = st.results[-1]
                print(f"{r.name}\t{next(k for k in ('def', 'thm', 'opaque', 'axiom', 'quot', 'inductive') if k in o)}\t{dt:.4f}\t{r.root or ''}", file=times, flush=True)
            if progress and st.results and st.results[-1].root == "カーネル":
                r = st.results[-1]
                print(f"{time.strftime('%H:%M:%S')} カーネルが拒んだ {r.name}: {r.msg[:150]}", file=sys.stderr, flush=True)
            if progress and dt > 5:
                r = st.results[-1]
                print(f"{time.strftime('%H:%M:%S')} 遅い宣言 {r.name} {dt:.0f} 秒（{'通った' if r.root is None else '落ちた: ' + r.root}）", file=sys.stderr, flush=True)
            if progress and len(st.results) % 1000 == 0:
                bad = sum(1 for r in st.results if r.root is not None)
                print(f"{time.strftime('%H:%M:%S')} 宣言 {len(st.results)} 個、落ちたもの {bad} 個", file=sys.stderr, flush=True)
    return st
