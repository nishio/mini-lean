# Stlc.lean と stlc.py を並べて読む（2026-12-07）

`Stlc.lean`（Lean 4.36.0、227 行）を `stlc.py`（Python 3.14、298 行）に書き写した。節の番号・関数の名前・テストの順番を同じにしてある。どちらも 1 節から順に読める。

- 実行: `lean Stlc.lean` と `python3 stlc.py`
- 出力: `#print axioms` の 2 行を除いて、一字も違わなかった（`diff` で確かめた）

## 対応表

| Lean | Python |
|---|---|
| `inductive Term` | frozen な dataclass 5 つと `Term = Var \| Lam \| ...` |
| `deriving DecidableEq` | dataclass が作る `==` |
| `match t with` | `match t:`（Python 3.10 から） |
| `Except String Ty` と do 記法の `←` | 例外 `TypeCheckError` が外へ素通りする |
| `Option Term` | `Term \| None` |
| `ctx[j]?` | `ctx[j] if j < len(ctx)` |
| `a :: ctx` | `[a, *ctx]` |
| `Int.toNat` | `max(0, ...)` |
| 燃料で構造的に再帰する `normalize` | `for` ループ |
| `theorem ... := by decide` | `assert` |

## 書いている間に分かった違い

### 1. 場合が抜けていても Python は黙る

`infer` から `zero` の行を 1 つ消して比べた。

- Lean: その場で「Missing cases: `_, Term.zero`」とエラーになり、先へ進まない
- Python: 走る。終わりに置いた `raise AssertionError(t)` が、`zero` に当たったときだけ落ちる
  - この最後の 1 行も無いと、関数は黙って `None` を返す。`None` は「型が付かなかった」と同じ形なので、場合が抜けた検査器は「拒んだ」ように見える。実際、正しい版で合格させるテストのうち 3 本（`2`、`succ を適用`、`K を 2 回適用`）が落ちたが、出力からは場合の抜けか型の誤りかが区別できない
  - 「場合が抜けたら拒む」は検査器にとって安全な方向の失敗だが、気づけるのはテストが `zero` を通ったときだけ

だから Python 版の `infer`・`shift`・`subst` の最後には、Lean では要らない `raise AssertionError(t)` を置いた。

### 2. 止まることを Lean は確かめる

Lean の `infer`・`shift`・`subst`・`step` は構造的な再帰（引数の部分項でだけ自分を呼ぶ）で、Lean はそれを確かめてから受け付ける。`partial` は使っていない。`normalize` は止まる保証が無いので、燃料（最大の歩数）を引数にして構造的な再帰にした。Python ではループで書くので、燃料を忘れても誰も止めない。

2 の段（依存型）では、型検査の途中で計算をするので、止まることを言うのが難しくなる。そこで Lean でも `partial def` に逃がすことになりそう（AI の読み）。

### 3. 失敗の流れ: do 記法と例外

```lean
| ctx, .app f x => do
    let tf ← infer m ctx f
    let tx ← infer m ctx x
```

```python
case App(f, x):
    tf = infer(m, ctx, f)
    tx = infer(m, ctx, x)
```

形はほぼ同じになる。違いは型に出るかどうかで、Lean の `infer` の型 `Except String Ty` は「失敗しうる」と書いてある。Python の `-> Ty` は失敗を書かない。テストの側で、Python は `tryInfer` で例外を捕まえて `Ty | None` に戻している。

### 4. 等しさ

- Lean: `Except String Ty` には `DecidableEq` が無く、`=` で比べて `if` に使えなかった（1 回目のエラー）。比べる関数 `sameResult` を足した
- Python: `None` 同士も `==` で比べられるので、要らなかった。ただし Python の `==` は何にでも使えるので、型の違うもの同士（例えば `Ty` と `Term`）を比べても黙って `False` になる

### 5. 重なるパターン

`step` の先頭の 2 行は、どちらの言語でも上から順に試す。

```lean
| .app (.lam _ b) x => some (beta m b x)
| .app f x => ...
```

```python
case App(Lam(_, b), x):
    return beta(m, b, x)
case App(f, x):
    ...
```

意味は同じ。Lean では、この重なりのせいで `step` に `propext` が付いた（`results.md`）。

### 6. 確かめの強さ

- Lean の `theorem noArgCheck_only_by_negatives ... := by decide` は、カーネルが計算して確かめた証明として残る。`#print axioms` で何を信じたかも見える
- Python の `assert` は、その実行で成り立ったことだけを言う
- ただし、ここで言っている中身はどちらも「この 7 本・6 本・3 本のテストについて」で、型検査器が一般に正しいことではない。一般の健全性（型の付いた項は計算しても型が変わらない、など）を Lean で証明するのは、まだやっていない

## step2（Dep.lean と dep.py）

- 出力は同じだった（`#print axioms` の行を除く）
- 燃料: Lean は燃料で構造的な再帰にして、止まることを Lean に示した。Python は燃料が無くても書ける（`whnf_nofuel`）が、`(λx. x x)(λx. x x)` で RecursionError になった。突き合わせのため、Python 版も同じ所に燃料を渡した
- `partial def` にすると、Lean は受け付けて `#eval` も動くが、`decide` は「failed to reduce」で止まった。`native_decide` は通った（`Partial.lean`）
- 型の比べ: 依存型では、型が付かなかったか、付いた型が計算すると等しいかで比べる（`sameType`）。Python でも `==` では足りず、同じ関数を書いた

