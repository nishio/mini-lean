# mini-lean

Lean のカーネル（証明を最後に検査する小さな部分）にあたるものを、Lean と Python で並べて小さく書いたものです。学ぶための実装で、本物の Lean の代わりに使うものではありません。

解説の連載は Cosense の etude-verification にあります: [Leanのサブセットを自作して学ぶ計画](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88%E3%82%92%E8%87%AA%E4%BD%9C%E3%81%97%E3%81%A6%E5%AD%A6%E3%81%B6%E8%A8%88%E7%94%BB)

## ファイル

| 回 | Lean | Python | 出力 |
|---|---|---|---|
| [step1 単純型付きラムダ計算の型検査](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step1_%E5%8D%98%E7%B4%94%E5%9E%8B%E4%BB%98%E3%81%8D%E3%83%A9%E3%83%A0%E3%83%80%E8%A8%88%E7%AE%97%E3%81%AE%E5%9E%8B%E6%A4%9C%E6%9F%BB) | `Stlc.lean` | `stlc.py` | `results.txt` |
| [step2 依存型の型検査](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step2_%E4%BE%9D%E5%AD%98%E5%9E%8B%E3%81%AE%E5%9E%8B%E6%A4%9C%E6%9F%BB) | `Dep.lean` | `dep.py` | `results-dep.txt` |
| [step3 定義と公理](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step3_%E5%AE%9A%E7%BE%A9%E3%81%A8%E5%85%AC%E7%90%86) | `Defs.lean` | `defs.py` | `results-defs.txt` |
| [step4 帰納型](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step4_%E5%B8%B0%E7%B4%8D%E5%9E%8B) | `Ind.lean` | `ind.py` | `results-ind.txt` |
| [step5 Prop](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step5_Prop) | `Props.lean` | `props.py` | `results-props.txt` |
| [step6 表面の言語](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step6_%E8%A1%A8%E9%9D%A2%E3%81%AE%E8%A8%80%E8%AA%9E) | `Surface.lean` | `surface.py` | `results-surface.txt` |
| [step7 本物の Lean の宣言を読む](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step7_%E6%9C%AC%E7%89%A9%E3%81%AE_Lean_%E3%81%AE%E5%AE%A3%E8%A8%80%E3%82%92%E8%AA%AD%E3%82%80) | `Export.lean` | `export.py` | `results-export.txt` |
| [step8 宇宙変数](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step8_%E5%AE%87%E5%AE%99%E5%A4%89%E6%95%B0) | `Univ.lean` | `univ.py` | `results-univ.txt` |
| [step9 型の引数のある帰納型](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step9_%E5%9E%8B%E3%81%AE%E5%BC%95%E6%95%B0%E3%81%AE%E3%81%82%E3%82%8B%E5%B8%B0%E7%B4%8D%E5%9E%8B) | `Params.lean` | `params.py` | `results-params.txt` |
| [step10 添字のある帰納型](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step10_%E6%B7%BB%E5%AD%97%E3%81%AE%E3%81%82%E3%82%8B%E5%B8%B0%E7%B4%8D%E5%9E%8B) | `Indices.lean` | `indices.py` | `results-indices.txt` |
| [step11 カーネルの細部](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step11_%E3%82%AB%E3%83%BC%E3%83%8D%E3%83%AB%E3%81%AE%E7%B4%B0%E9%83%A8) | `Details.lean` | `details.py` | `results-details.txt` |
| [step12 Init.Prelude を通す](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88_step12_Init.Prelude_%E3%82%92%E9%80%9A%E3%81%99) | `Finish.lean` | `finish.py`・`nanoda_compare.py`・`leanchecker_compare.py` | `results-finish.txt`・`results-nanoda.txt`・`results-leanchecker.txt` |

- `Partial.lean`: step2 の付録。燃料を渡さず `partial def` にすると、`decide` がカーネルの中で計算できないことを見せる例です。わざとエラーで止まります
- `compare.md`: step1 の Lean 版と Python 版の読み比べ
- `results.md`: 各回の結果のメモ（どのテストがどの変異を捕まえたか）
- `export-fixtures/`: step7 のテストに使う小さな書き出し。`Fx.lean` を `leanexport` で書き出したものと、それを書き換えたもの。作り直すには `python3 make_fixtures.py`（このディレクトリで）
- `univ-fixtures/`: step8 のテストに使う小さな書き出し。`Fx8.lean` を書き出したものと、それを書き換えたもの。作り直すには `python3 make_fixtures.py`（このディレクトリで）
- `params-fixtures/`: step9 のテストに使う小さな書き出し。`Fx9.lean` を書き出したものと、それを書き換えたもの。作り直すには `python3 make_fixtures.py`（このディレクトリで）
- `index-fixtures/`: step10 のテストに使う小さな書き出し。`Fx10.lean` を書き出したものと、それを書き換えたもの。作り直すには `python3 make_fixtures.py`（このディレクトリで）
- `detail-fixtures/`: step11 のテストに使う小さな書き出し。`Fx11.lean` を書き出したものと、それを書き換えたもの。作り直すには `python3 make_fixtures.py`（このディレクトリで）
- `finish-fixtures/`: step12 のテストに使う小さな書き出し。`Fx12.lean` を書き出したものと、それを書き換えたもの。作り直すには `python3 make_fixtures.py`（このディレクトリで）

各回のファイルは、検査器を 1 か所ずつわざと壊した版（変異）と、合格させるテスト・落とさせるテストを含みます。正しい版の結果の一部は `decide` で定理にしてあります。

## 動かし方

- Lean: [elan](https://github.com/leanprover/elan) を入れると、`lean-toolchain` の版（`leanprover/lean4:v4.36.0`）が使われます。`lean Stlc.lean` のようにファイルを 1 つずつ渡します。標準ライブラリ以外には依存しません
- Python: Python 3.10 以上（`match` 文を使います。確かめたのは 3.14）。`python3 stlc.py` のように動かします
- Python 版の出力は、`#print axioms` の行を除いて Lean 版と同じです（各回 `diff` で確かめました）
- step7〜12 は、本物の Lean が書き出した `Init.Prelude` を読みます。先に `leanexport Init.Prelude > prelude.ndjson` で書き出しを作ってください（4 MB。`leanexport` は Lean 4.36.0 の toolchain に入っています）。step7〜12 は Python 3.15 で確かめました
- step12 の `nanoda_compare.py` と `leanchecker_compare.py` は、同じ書き出しを、別に書かれた検査器 `nanoda_bin` と本物の Lean のカーネル（`leanchecker`）にも検査させて比べます（どちらも Lean 4.36.0 の toolchain に入っています）。toolchain の `bin` を PATH に入れてから動かしてください

## 書いた人

AI（Claude）が書き、作業用の非公開の repo の `experiments/mini-lean/` から写したものです（step1〜6 は 2026-12-07、step7〜12 は 2026-12-09）。
