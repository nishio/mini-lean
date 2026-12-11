"""12.7: 本物の書き出しを 1 か所ずつ壊し、連載の検査器（finish.py、壊していない版）と本物の Lean のカーネル
（leanchecker --from-export）の答えが同じかを比べる（2026-12-09）。

実行: python3 fuzz_compare.py <書き出し> <出力.tsv> [試す数] [乱数の種]
- 書き出しの宣言を 1 つ選び（狙う宣言）、その型か値（帰納型なら型か構成子の型）の式の中の 1 か所を壊す
- 書き出しの他の行は変えない。壊した所から根までの式だけを新しい番号で書き足す（式は共有されているので、元の行は書き換えない）
- 渡すのは「狙う宣言の手前までの行 + 書き足した行 + 壊した宣言の行」。手前の宣言はどれも元のままなので、答えは狙う宣言で決まる
- 連載の検査器は、書き出しを 1 回だけ前から読み、狙う宣言の所で、壊した宣言を確定させずに試す
- 帰納型は、作り直した再帰子が書き出しの再帰子と違えば「拒む」に数える（leanchecker がそうするので）
"""
import json, random, sys, pathlib, signal, subprocess, tempfile, os, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))   # 隣の finish.py・fastenv.py
import finish, fastenv

# 本物の Lean のカーネル。PATH の並びで elan の中継役が呼ばれないよう、toolchain の中の実行ファイルを直に指す
LEANCHECKER = os.environ.get("LEANCHECKER", os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker"))
DECL_KEYS = ("def", "thm", "opaque", "axiom", "quot", "inductive")
CHILDREN = {"app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"),
            "letE": ("type", "value", "body"), "proj": ("struct",)}


def kindOf(o):
    for k in ("bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal"):
        if k in o:
            return k
    raise ValueError(o)


def children(o):
    k = kindOf(o)
    return [o[k][c] for c in CHILDREN.get(k, ())]


def roots(o):
    """壊してよい式の根: (説明, 行の中の場所を書き換える関数, 式の番号)"""
    k = next(k for k in DECL_KEYS if k in o)
    v = o[k]
    out = []
    if k == "inductive":
        for i, ty in enumerate(v["types"]):
            out.append((f"型{i}の型", ("types", i, "type"), ty["type"]))
        for i, c in enumerate(v["ctors"]):
            out.append((f"構成子{i}の型", ("ctors", i, "type"), c["type"]))
    else:
        out.append(("型", ("type",), v["type"]))
        if "value" in v:
            out.append(("値", ("value",), v["value"]))
    return k, out


def reach(exprs, r):
    seen, stack = [], [r]
    s = set()
    while stack:
        x = stack.pop()
        if x in s:
            continue
        s.add(x); seen.append(x)
        stack += children(exprs[x])
    return seen


class Gen:
    """新しい名前・宇宙・式の番号を配る"""
    def __init__(self, maxie, maxil):
        self.ie, self.il = maxie, maxil
        self.lines = []

    def expr(self, o):
        self.ie += 1
        o = dict(o); o["ie"] = self.ie
        self.lines.append(json.dumps(o, ensure_ascii=False, separators=(",", ":")))
        return self.ie

    def level(self, o):
        self.il += 1
        o = dict(o); o["il"] = self.il
        self.lines.append(json.dumps(o, ensure_ascii=False, separators=(",", ":")))
        return self.il


def mutateNode(rng, gen, exprs, o, pool, constNames):
    """式の行 o を 1 か所壊した行（番号なし）と説明を返す。壊せなければ None。
    pool は狙う宣言の中の式、constNames は狙う宣言より前にある宣言の名前"""
    k = kindOf(o)
    choices = ["swap"]  # どの形でも: 狙う宣言の中の別の式に差し替える
    if k == "bvar": choices += ["bvar"]
    if k == "sort": choices += ["sortSucc", "sortZero"]
    if k == "const": choices += ["constName", "constUnivSucc", "constUnivDrop", "constUnivAdd"]
    if k == "app": choices += ["dropArg"]
    if k in ("lam", "forallE"): choices += ["binderType", "lamPi"]
    if k == "letE": choices += ["letValue"]
    if k == "proj": choices += ["projIdx"]
    if k == "natVal": choices += ["natSucc"]
    if k == "strVal": choices += ["strAppend"]
    c = rng.choice(choices)
    if c == "swap":
        other = rng.choice(pool)
        return ("ref", other), f"別の式に差し替え（{k}→{kindOf(exprs[other])}）"
    if c == "bvar":
        i = o["bvar"]; j = i + 1 if i == 0 or rng.random() < 0.5 else i - 1
        return {"bvar": j}, f"束縛変数 {i}→{j}"
    if c == "sortSucc":
        return {"sort": gen.level({"succ": o["sort"]})}, "Sort の宇宙に +1"
    if c == "sortZero":
        if o["sort"] == 0: return None
        return {"sort": 0}, "Sort の宇宙を 0（Prop）に"
    if c == "constName":
        if not constNames: return None
        n = rng.choice(constNames)
        if n == o["const"]["name"]: return None
        return {"const": {"name": n, "us": o["const"]["us"]}}, "定数を別の定数に"
    us = list(o["const"]["us"]) if k == "const" else None
    if c == "constUnivSucc":
        if not us: return None
        i = rng.randrange(len(us)); us[i] = gen.level({"succ": us[i]})
        return {"const": {"name": o["const"]["name"], "us": us}}, "定数に当てた宇宙の 1 つに +1"
    if c == "constUnivDrop":
        if not us: return None
        us.pop(rng.randrange(len(us)))
        return {"const": {"name": o["const"]["name"], "us": us}}, "定数に当てた宇宙を 1 つ減らす"
    if c == "constUnivAdd":
        us.append(0)
        return {"const": {"name": o["const"]["name"], "us": us}}, "定数に当てた宇宙を 1 つ増やす"
    if c == "dropArg":
        return ("ref", o["app"]["fn"]), "関数適用の引数を落とす"
    if c == "binderType":
        v = dict(o[k]); v["type"] = rng.choice(pool)
        return {k: v}, f"{k} の引数の型を別の式に"
    if c == "lamPi":
        k2 = "forallE" if k == "lam" else "lam"
        return {k2: o[k]}, f"{k} を {k2} に"
    if c == "letValue":
        v = dict(o["letE"]); v["value"] = rng.choice(pool)
        return {"letE": v}, "let の値を別の式に"
    if c == "projIdx":
        v = dict(o["proj"]); i = v["idx"]; v["idx"] = i + 1 if i == 0 or rng.random() < 0.5 else i - 1
        return {"proj": v}, f"射影の番号 {i}→{v['idx']}"
    if c == "natSucc":
        return {"natVal": str(int(o["natVal"]) + 1)}, "数の値に +1"
    if c == "strAppend":
        return {"strVal": o["strVal"] + "x"}, "文字列の値に 1 文字足す"
    return None


def makeTrial(rng, lines, objs, exprs, declIdx, constNames, maxie, maxil):
    """狙う宣言の行番号 declIdx に対する、壊した宣言と書き足す行を作る"""
    o = objs[declIdx]
    k, rs = roots(o)
    label, path, r = rng.choice(rs)
    pool = reach(exprs, r)
    for _ in range(20):
        gen = Gen(maxie, maxil)
        # 根から下へたどって、壊す所を選ぶ
        walk = [r]
        while True:
            ch = children(exprs[walk[-1]])
            if not ch or rng.random() < 0.3:
                break
            walk.append(rng.choice(ch))
        target = walk[-1]
        res = mutateNode(rng, gen, exprs, exprs[target], pool, [n for i, n in constNames if i < declIdx])
        if res is None:
            continue
        new, desc = res
        cur = new[1] if isinstance(new, tuple) else gen.expr(new)
        if cur == target:
            continue
        # 根まで作り直す
        for parent, child in zip(reversed(walk[:-1]), reversed(walk[1:])):
            po = exprs[parent]; pk = kindOf(po)
            v = dict(po[pk])
            for f in CHILDREN[pk]:
                if v[f] == child:
                    v[f] = cur
                    break
            cur = gen.expr({pk: v})
        d = json.loads(json.dumps(o))
        x = d[k]
        for p in path[:-1]:
            x = x[p]
        x[path[-1]] = cur
        return {"decl": declIdx, "kind": k, "where": label, "desc": desc,
                "depth": len(walk) - 1, "new": gen.lines, "mutated": json.dumps(d, ensure_ascii=False, separators=(",", ":"))}
    return None


class Timeout(BaseException):
    pass


def _alarm(signum, frame):
    raise Timeout()


def seriesVerdict(st, trial, limit=20.0):
    """狙う宣言の手前まで読んだ st で、壊した宣言を確定させずに試す。(通したか, 理由)"""
    t = st.tables
    added = {"il": [], "ie": []}
    for l in trial["new"]:
        o = json.loads(l)
        if "il" in o:
            t.levels[o["il"]] = finish.readLevel(t, o); added["il"].append(o["il"])
        elif "ie" in o:
            t.exprs[o["ie"]] = finish.readExpr(t, o); added["ie"].append(o["ie"])
    tmp = finish.State(t, st.env, dict(st.status), [], [])
    o = json.loads(trial["mutated"])
    signal.signal(signal.SIGALRM, _alarm)
    signal.setitimer(signal.ITIMER_REAL, limit)
    try:
        finish.readDecl(finish.correct, tmp, o)
        r = tmp.results[-1]
        bad = [n for n, same in tmp.recChecks if not same]
        if r.root is not None:
            out = (False, (r.msg or r.root)[:150])
        elif bad:
            out = (False, "書き出しの再帰子と違う: " + ",".join(bad))
        else:
            out = (True, "")
    except Timeout:
        out = (None, f"{limit} 秒で終わらない")
    except RecursionError:
        out = (None, "再帰が深すぎる（RecursionError）")
    except Exception as ex:
        out = (None, f"例外 {type(ex).__name__}: {str(ex)[:100]}")
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    for l in added["il"]: del t.levels[l]
    for e in added["ie"]: del t.exprs[e]
    return out


def leanVerdict(lines, trial, limit=120):
    with tempfile.NamedTemporaryFile("w", suffix=".ndjson", delete=False) as f:
        f.write("\n".join(lines[:trial["decl"]]) + "\n")
        f.write("\n".join(trial["new"]) + ("\n" if trial["new"] else ""))
        f.write(trial["mutated"] + "\n")
        path = f.name
    try:
        p = subprocess.run([LEANCHECKER, "--from-export", path], capture_output=True, text=True, timeout=limit)
        out = (p.stdout + p.stderr).strip()
        if out.startswith("Lean default kernel accepts the solution"):
            return (True, "", "")
        if "rejects the solution: " not in out:
            return (None, "", "答えが読めない: " + out.split("\n")[0][:120])
        body = out.split("rejects the solution: ", 1)[-1]
        if body.startswith("while replaying declaration '"):
            decl = body.split("'")[1]
            msg = body.split("\n", 1)[1].strip().split("\n")[0] if "\n" in body else ""
            return (False, decl, msg[:150])
        return (False, "", body.split("\n")[0][:150])
    except subprocess.TimeoutExpired:
        return (None, "", f"{limit} 秒で終わらない")
    finally:
        os.unlink(path)


def main():
    src, outp = sys.argv[1], sys.argv[2]
    n = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    rng = random.Random(seed)
    lines = pathlib.Path(src).read_text().splitlines()
    objs = [json.loads(l) for l in lines]
    exprs = {o["ie"]: o for o in objs if "ie" in o}
    names = {o["in"]: o for o in objs if "in" in o}
    maxie = max(exprs); maxil = max(o["il"] for o in objs if "il" in o)
    declIdxs = [i for i, o in enumerate(objs) if any(k in o for k in DECL_KEYS)]
    # 別の定数に差し替えるときの候補: 狙う宣言より前にある宣言の名前（の番号）
    constNames = []
    for i in declIdxs:
        o = objs[i]; k = next(k for k in DECL_KEYS if k in o)
        if k == "inductive":
            constNames += [(i, x["name"]) for x in o[k]["types"]]
        else:
            constNames.append((i, o[k]["name"]))
    trials = []
    while len(trials) < n:
        tr = makeTrial(rng, lines, objs, exprs, rng.choice(declIdxs), constNames, maxie, maxil)
        if tr is not None:
            trials.append(tr)
    for tr in trials:
        o = objs[tr["decl"]]; k = tr["kind"]
        nm = o[k]["types"][0]["name"] if k == "inductive" else o[k]["name"]
        tr["nameId"] = nm
    trials.sort(key=lambda tr: tr["decl"])
    # 連載の検査器: 1 回だけ前から読む
    t0 = time.perf_counter()
    fastenv.reset()
    st = finish.State(finish.Tables({0: ""}, {0: finish.LZero()}, {}), [], {}, [], [])
    t = st.tables
    ti = 0
    for i, line in enumerate(lines):
        while ti < len(trials) and trials[ti]["decl"] == i:
            trials[ti]["series"] = seriesVerdict(st, trials[ti])
            trials[ti]["name"] = t.names[trials[ti]["nameId"]]
            ti += 1
        o = objs[i]
        if "in" in o: t.names[o["in"]] = finish.readName(t, o)
        elif "il" in o: t.levels[o["il"]] = finish.readLevel(t, o)
        elif "ie" in o: t.exprs[o["ie"]] = finish.readExpr(t, o)
        elif "meta" in o: pass
        else:
            finish.readDecl(finish.correct, st, o)
            fastenv.commit(st.env)
    t1 = time.perf_counter()
    # 本物の Lean のカーネル
    with ThreadPoolExecutor(max_workers=6) as ex:
        leans = list(ex.map(lambda tr: leanVerdict(lines, tr), trials))
    t2 = time.perf_counter()
    with open(outp, "w") as f:
        f.write("番号\t狙う宣言\t種類\t壊した式\t壊し方\t深さ\t連載\t連載の理由\t本物\t本物が拒んだ宣言\t本物の理由\n")
        for j, (tr, lv) in enumerate(zip(trials, leans)):
            sv = tr["series"]
            show = lambda v: "通す" if v is True else "拒む" if v is False else "不明"
            f.write("\t".join(map(str, [j, tr["name"], tr["kind"], tr["where"], tr["desc"], tr["depth"],
                                        show(sv[0]), sv[1].replace("\n", " "), show(lv[0]), lv[1], lv[2].replace("\n", " ")])) + "\n")
    print(f"試した数 {len(trials)}、連載 {t1 - t0:.0f} 秒、本物 {t2 - t1:.0f} 秒", file=sys.stderr)


if __name__ == "__main__":
    main()
