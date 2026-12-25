# Lean のサブセットを自作する 1 段目: 単純型付きラムダ計算（Lean 4.36.0、2026-12-07）

実行: `lean Stlc.lean`。出力は `results.txt`。同じものを Python で書き写した `stlc.py` があり、出力は `#print axioms` の 2 行を除いて同じ。読み比べは `compare.md`。計画は https://scrapbox.io/etude-verification/Lean%E3%81%AE%E3%82%B5%E3%83%96%E3%82%BB%E3%83%83%E3%83%88%E3%82%92%E8%87%AA%E4%BD%9C%E3%81%97%E3%81%A6%E5%AD%A6%E3%81%B6%E8%A8%88%E7%94%BB。

## 作ったもの

- `Stlc.lean`（約 230 行）: 型は `nat` と矢印、項は de Bruijn 添字の変数・λ・適用・`zero`・`succ`
- 型検査 `infer`、計算 `shift`・`subst`・`beta`・`step`・`normalize`
- テスト 3 種
  - 合格させるテスト 7 本（期待の型まで比べる）
  - 落とさせるテスト 6 本（型が付いてはいけない）
  - 計算のテスト（正規形まで計算して型が変わらないか 7 本、正規形が期待どおりか 3 本）
- カーネルを 1 か所だけ壊した版（変異）を 6 つ

## どのテストが変異を捕まえたか

| 変異 | 合格させる | 落とさせる | 計算 |
|---|---|---|---|
| noArgCheck（引数の型を見ない） | - | 2 本 | - |
| appAnyFun（関数でないものへの適用を通す） | - | 1 本 | - |
| succNoCheck（succ の中身を見ない） | - | 1 本 | - |
| lamNoExtend（λ の中で文脈を伸ばさない） | 6 本 | - | - |
| varOffByOne（変数を 1 つずれて引く） | 6 本 | - | - |
| substNoShift（代入で番号をずらさない） | - | - | 1 本 |

- 正しい版は全部通った
- 6 つの変異は全部どれかに捕まった。ただし、どの 1 種のテストだけでも半分以上を見逃す
  - 合格させるテストだけなら、6 つのうち 4 つを見逃す（通すべきものを通すだけのテストは、通しすぎるカーネルを捕まえない）
  - 落とさせるテストだけなら、3 つを見逃す
  - `substNoShift` は型検査のテストでは捕まらず、「λz. (λx. λy. x) z」の 1 本の計算だけが捕まえた。正しくは λz. λy. z、変異では λz. λy. y（z が y に捕まる）になり、型が `nat → (nat → nat) → nat` から `nat → (nat → nat) → (nat → nat)` に変わった

## カーネルの decide での確かめ

正しい版が全部通ることと、表のうち 4 行（noArgCheck・appAnyFun・succNoCheck は合格させるテストでは捕まらず落とさせるテストで捕まる、substNoShift は計算のテストでだけ捕まる）を定理にし、`native_decide` ではなく `decide`（Lean のカーネルが計算する）で通した。ファイル全体の実行は約 7 秒。

`#print axioms` は `[propext]`。出どころを小さなファイルで切り分けた。
- `ctx[i]?`（List の `getElem?`）を使う関数に propext が付いた。`infer` の変数の引き当てがこれ
- `| _, _ => false` のように、前の行と重なる受け皿のパターンを書いた関数にも付いた（`sameResult`、`step`）。重ならないように全部の場合を書くと付かなかった
- `Except` の do 記法、構造的な再帰、`if b = true` だけでは付かなかった

## 途中で踏んだもの

- 1 回目は通らなかった。`Except String Ty` に DecidableEq が無く、型検査の結果を `=` で比べられない。結果を比べる Bool の関数 `sameResult` を足した

## step2: 依存型（Dep.lean・dep.py、2026-12-07）

実行: `lean Dep.lean`（出力は `results-dep.txt`）と `python3 dep.py`。出力は `#print axioms` の行を除いて同じ（diff で確かめた）。燃料の代わりに `partial def` にした場合は `Partial.lean`。

結果と読みは https://scrapbox.io/etude-verification/mini-lean%C2%A72_%E4%BE%9D%E5%AD%98%E5%9E%8B%E3%81%AE%E5%9E%8B%E6%A4%9C%E6%9F%BB、https://scrapbox.io/etude-verification/%E4%BE%9D%E5%AD%98%E5%9E%8B%E3%81%A7%E3%81%AF%E4%BB%A3%E5%85%A5%E3%81%AE%E8%AA%A4%E3%82%8A%E3%81%8C%E5%9E%8B%E6%A4%9C%E6%9F%BB%E3%81%A7%E6%8D%95%E3%81%BE%E3%82%8B、https://scrapbox.io/etude-verification/partial%E3%81%AB%E3%81%97%E3%81%9F%E9%96%A2%E6%95%B0%E3%81%AFdecide%E3%81%A7%E8%A8%88%E7%AE%97%E3%81%A7%E3%81%8D%E3%81%AA%E3%81%84。

- 初め、正しい版でも「計算の前後で型が変わった」が 1 本出た。型を字面で比べていたため。isDefEq で比べるように直した
- 燃料: 1 だと正しい版が「計算してから比べる」を拒んだ（落とさせるテストを通すことは無かった）。2 で型検査のテストは全部通った。正規形のテストは 5 では足りず 10 で通った。本番は 1000

## step3〜6（2026-12-07）

| step | Lean | Python | 出力 | 解説（Cosense） |
|---|---|---|---|---|
| 3 定義と公理 | Defs.lean（330 行） | defs.py（483 行） | results-defs.txt | [mini-lean§3 定義と公理](https://scrapbox.io/etude-verification/mini-lean%C2%A73_%E5%AE%9A%E7%BE%A9%E3%81%A8%E5%85%AC%E7%90%86) |
| 4 帰納型 | Ind.lean（492 行） | ind.py（939 行） | results-ind.txt | [mini-lean§4 帰納型](https://scrapbox.io/etude-verification/mini-lean%C2%A74_%E5%B8%B0%E7%B4%8D%E5%9E%8B) |
| 5 Prop | Props.lean（569 行） | props.py（862 行） | results-props.txt | [mini-lean§5 Prop](https://scrapbox.io/etude-verification/mini-lean%C2%A75_Prop) |
| 6 表面の言語 | Surface.lean（957 行） | surface.py（1,753 行） | results-surface.txt | [mini-lean§6 表面の言語](https://scrapbox.io/etude-verification/mini-lean%C2%A76_%E8%A1%A8%E9%9D%A2%E3%81%AE%E8%A8%80%E8%AA%9E) |

- Python 版は、AI の別の作業者（サブエージェント）が Lean 版から写し、`#print axioms` の行を除いて出力が Lean と一字も違わないことを diff で確かめた。こちらでも diff を取り直して確かめた
- ind.py・surface.py の行数の多くは、Lean の Repr の表示（120 桁で折り返す整形）を写した部分
- step4: 初めの再帰子の型の生成に誤り（succ の場合の結果が motive (succ ih)）。正しい版で「0 + n = n を帰納法で」だけが落ちたことで気づき、生成した Nat.rec の型を表示して直した
- step3: String の `==` で `#print axioms` に Classical.choice が付いたので、`decide (a = b)` に替えた
- step5: Prop : Prop の版で、命題 `LEq Nat 0 1` が「Prop の証明」と判定され、TrueP と FalseP が等しくなることを、proofType と isDefEq を直接呼んで確かめた
- step6: エラボレータは partial def なので、結果を decide で定理にしていない（#eval だけ）


## step6 の続き: タクティク rw（Rw.lean・rw.py、2026-12-24）

実行: このディレクトリで `D=$(mktemp -d); lean -o $D/Surface.olean Surface.lean; LEAN_PATH=$D lean Rw.lean` と `python3 rw.py`。出力は `results-rw.txt`。Lean 版と Python 版の出力は一字も違わない（diff で確かめた）。step6 のファイルを読み込んで使い、書き写していない。

- 本物の Lean の `rw` で同じ形を動かしたものが `RwReal.lean`、出力が `results-rw-real.txt`。エラー 6 つは、出るのが確かめたいこと

## step7: 本物の Lean の宣言を読む（Export.lean・export.py、2026-12-09）

実行: `leanexport Init.Prelude > prelude.ndjson` で書き出しを作ってから（4 MB、git には入れない）、`lean Export.lean` と `python3 export.py`。出力は `results-export.txt`。Lean 版と Python 版の出力は一字も違わない（diff で確かめた）。

| step | Lean | Python | 出力 | 解説（Cosense） |
|---|---|---|---|---|
| 7 本物の Lean の宣言を読む | Export.lean（750 行） | export.py（1,055 行） | results-export.txt | [mini-lean§7 本物の Lean の宣言を読む](https://scrapbox.io/etude-verification/mini-lean%C2%A77_%E6%9C%AC%E7%89%A9%E3%81%AE_Lean_%E3%81%AE%E5%AE%A3%E8%A8%80%E3%82%92%E8%AA%AD%E3%82%80) |

- 1〜12 節は step5 のカーネルの写し。新しいのは書き出しの読み込みと、依存の順の検査
- テストの書き出しは `export-fixtures/`。`Fx.lean` を書き出したものと、それを書き換えたもの（`make_fixtures.py` で作る。toolchain の `lean`・`leanexport` を使う）
- `Init.Prelude` の宣言 1,840 個のうち通ったのは 12 個。カーネルが拒んだものは 0 個
- 1 回目で Python 版は「定理を使う定義より前に置いた」書き出しで落ちた（宣言の行を、それが使う名前の表の行より前に動かしていた）。名前・式の表の行は動かさず、`snd` の宣言を最後に動かす形に直した
- 読み込みを壊した版 2 つ（束縛の番号を 1 つずらす、宇宙変数を 0 と読む）は、どちらもテストに捕まった。番号のずれでは `snd`（`λ x y, y`）が `λ x y, x` として通った。型が合うので、カーネルには見えない

## step8: 宇宙変数（Univ.lean・univ.py、2026-12-09）

実行: step7 と同じ `prelude.ndjson` を置いてから、`lean Univ.lean` と `python3 univ.py`。出力は `results-univ.txt`。Lean 版と Python 版の出力は一字も違わない（diff で確かめた）。

| step | Lean | Python | 出力 | 解説（Cosense） |
|---|---|---|---|---|
| 8 宇宙変数 | Univ.lean（833 行） | univ.py（1,183 行） | results-univ.txt | [mini-lean§8 宇宙変数](https://scrapbox.io/etude-verification/mini-lean%C2%A78_%E5%AE%87%E5%AE%99%E5%A4%89%E6%95%B0) |

- カーネルの宇宙を数から式（zero・succ・max・imax・宇宙変数）にした。宇宙の比べ方は、宇宙変数ごとに 0 と 1 以上に分けて、max の項ごとに比べる
- テストの書き出しは `univ-fixtures/`（`Fx8.lean` から `make_fixtures.py` で作る）と、step7 の `export-fixtures/`
- `Init.Prelude` で通る宣言は 12 → 74。カーネルが拒んだものは 0。通った帰納型 8 つで、自分で作った再帰子の型が、書き出しの再帰子の型と一字一句同じだった（その場で書いた確かめ。ファイルには入れていない）
- 変異 3 つ（宇宙変数が 0 の場合を調べない、累積させる、展開で宇宙を当てはめない）は、どれもテストに捕まった。`Init.Prelude` で通る数はどの変異でも 74 のままで、数からは見えなかった

## step9: 型の引数のある帰納型（Params.lean・params.py、2026-12-09）

実行: step7 と同じ `prelude.ndjson` を置いてから、`lean Params.lean` と `python3 params.py`。出力は `results-params.txt`。Lean 版と Python 版の出力は一字も違わない（diff で確かめた）。

| step | Lean | Python | 出力 | 解説（Cosense） |
|---|---|---|---|---|
| 9 型の引数のある帰納型 | Params.lean（918 行） | params.py（1292 行） | results-params.txt | [mini-lean§9 型の引数のある帰納型](https://scrapbox.io/etude-verification/mini-lean%C2%A79_%E5%9E%8B%E3%81%AE%E5%BC%95%E6%95%B0%E3%81%AE%E3%81%82%E3%82%8B%E5%B8%B0%E7%B4%8D%E5%9E%8B) |

- 帰納型・構成子・再帰子が型の引数を持てるようにした。宣言を足すとき、型の引数が同じか、結果が `I ps` か、再帰する所で型の引数が変わっていないか、フィールドが入る宇宙に収まるかを調べる
- 書き出しの再帰子の型と、自分で作った再帰子の型を比べる仕組みをファイルに入れた（step8 ではその場のプログラムだった）
- 1 回目は 94 個のうち 29 個が違った。29 個とも型の引数の型が `outParam T`（22）か `semiOutParam T`（7）で、書き出しの再帰子ではこの印が外れていた。再帰子を作るとき型の引数の型から外すようにして、94 個とも一字一句同じになった
- `Init.Prelude` で通る宣言は 74 → 414（定理 11 個が初めて通った）。カーネルが拒んだものは 0
- 変異 4 つはどれもテストに捕まった。ただし「再帰子の場合の型で構成子に型の引数を当てない」は、はじめは書き出しの再帰子との比べだけが捕まえた。テストの動機がどれも定数の関数で、誤りが計算で消えたため。動機が値によって変わる `MyList.casesOn` を合格させるテストに足し、こちらでも捕まるようにした

## step10: 添字のある帰納型（Indices.lean・indices.py、2026-12-09）

実行: step7 と同じ `prelude.ndjson` を置いてから、`lean Indices.lean` と `python3 indices.py`。出力は `results-indices.txt`。Lean 版と Python 版の出力は一字も違わない（diff で確かめた）。

| step | Lean | Python | 出力 | 解説（Cosense） |
|---|---|---|---|---|
| 10 添字のある帰納型 | Indices.lean（1006 行） | indices.py（1380 行） | results-indices.txt | [mini-lean§10 添字のある帰納型](https://scrapbox.io/etude-verification/mini-lean%C2%A710_%E6%B7%BB%E5%AD%97%E3%81%AE%E3%81%82%E3%82%8B%E5%B8%B0%E7%B4%8D%E5%9E%8B) |

- 帰納型が添字を持てるようにした。動機は添字も受け取り、場合の型と帰納法の仮定に添字を渡す
- Prop に入りうる帰納型の除去: 構成子 1 つで、フィールドがどれも証明か、結果の添字にそのまま出るなら、どこへでも除去できる（W5 で確かめた）
- K のような簡約: Prop・構成子 1 つ・フィールド無しの帰納型（Eq・HEq・True）の再帰子は、値が構成子の形でなくても、型が構成子の型と等しければ計算する。whnf が値の型を求めるので文脈を渡し、Lean では whnf・inferOnly・isDefEq を partial def のまとまりにした
- 1 回目は、型の引数がそのまま当たっているかの検査（step9 の uniformAt）が添字まで比べていて、MyLe と Vec を拒んだ。型の引数の分だけ比べるように直した
- `Init.Prelude` で通る宣言は 414 → 563（定理 11 → 30。Eq.symm・Eq.trans・congrArg など）。カーネルが拒んだものは 0。書き出しの再帰子とは 98 個とも同じ
- 変異 4 つはどれもテストに捕まった。K を外した版と、ι 簡約で添字を数えない版は、`Init.Prelude` で通る数を変えなかった（563 のまま）

## step11: カーネルの細部（Details.lean・details.py、2026-12-09）

実行: step7 と同じ `prelude.ndjson` を置いてから、`lean Details.lean` と `python3 details.py`。出力は `results-details.txt`。Lean 版と Python 版の出力は一字も違わない（Lean の警告の行を除いて diff で確かめた）。Lean 版は約 2 分半、Python 版は約 2 分かかる。

| step | Lean | Python | 出力 | 解説（Cosense） |
|---|---|---|---|---|
| 11 カーネルの細部 | Details.lean（1263 行） | details.py（1658 行） | results-details.txt | [mini-lean§11 カーネルの細部](https://scrapbox.io/etude-verification/mini-lean%C2%A711_%E3%82%AB%E3%83%BC%E3%83%8D%E3%83%AB%E3%81%AE%E7%B4%B0%E9%83%A8) |

- 項に let・射影・数の値・文字列の値を足した。数の値は Nat.succ を重ねた値とみなし、Nat.add などは多倍長整数で計算する。文字列の値は String.ofList の形とみなす。等しさに関数の η と構造体の η を足した
- 測りながら見つけて直したもの 3 つ: (1) 構造体の値が変数のままでも、構成子に射影を並べた形とみなして ι 簡約を進める（BitVec.decEq._proof_1 で見つけた） (2) 再帰子のフィールドの型からも optParam・autoParam の印を外す（Lean.SourceInfo.rec・Lean.ParserDescr.rec が書き出しと違った） (3) 数の値に当てた Nat.succ を数の値に計算する（isValidChar_UInt32 で 55296 < UInt32.size を確かめる計算が燃料を使い切った）
- `Init.Prelude` で通る宣言は 563 → 1,618（定理 30 → 149）。カーネルが拒んだものは 0。書き出しの再帰子とは 116 個とも同じ。残りの理由は入れ子・opaque・商型だけ
- 変異 5 つはどれもテストに捕まった。「数の値を 1 つずれてほどく」版は、`Init.Prelude` の計算が 1 時間近くたっても終わらなかったので、`Init.Prelude` では測らない
- 計画の 11.6「展開の目安（hints）」は作らなかった。速さにだけ効くもので、入れなくても全部の宣言を判定できた

## step12: Init.Prelude を通す（Finish.lean・finish.py、2026-12-09）

実行: step7 と同じ `prelude.ndjson` を置いてから、`lean Finish.lean` と `python3 finish.py`。出力は `results-finish.txt`。Lean 版と Python 版の出力は一字も違わない（diff で確かめた）。Lean 版は約 3 分半、Python 版は約 3 分かかる。別に書かれた検査器 nanoda_bin との突き合わせは `python3 nanoda_compare.py`（出力は `results-nanoda.txt`）。

| step | Lean | Python | 出力 | 解説（Cosense） |
|---|---|---|---|---|
| 12 Init.Prelude を通す | Finish.lean（1542 行） | finish.py（1924 行） | results-finish.txt・results-nanoda.txt | [mini-lean§12 Init.Prelude を通す](https://scrapbox.io/etude-verification/mini-lean%C2%A712_Init.Prelude_%E3%82%92%E9%80%9A%E3%81%99) |

- 商型（組み込みの Quot・Quot.mk・Quot.lift・Quot.ind と、Quot.lift・Quot.ind の計算）、opaque（値の型は確かめ、計算では展開しない）、相互の帰納型（型の数だけ動機を受け取る再帰子）、入れ子の帰納型（`List Rose` などを補助の型に置き換えて相互の帰納型として検査し、再帰子の型を元の形に戻す）を足した
- `Init.Prelude` で通る宣言は 1,618 → 1,840（全部）。カーネルが拒んだものは 0。書き出しの再帰子とは 128 個とも同じ。`Init.Prelude` に相互の帰納型は無く、入れ子は `Lean.Syntax` の 1 つ（`Array Syntax` の中の `List Syntax` と 2 段の入れ子で、再帰子は `Lean.Syntax.rec`・`rec_1`・`rec_2`）。これが通ったことで、依存先が落ちていた 152 個が通った
- 変異 5 つはどれもテストに捕まった。「相互で自分の型だけを再帰と見る」と「入れ子の再帰子の型を元の形に戻さない」は、`Init.Prelude` でも書き出しの再帰子と 3 個違った。「入れ子を補助の型に置き換えない」は `Lean.Syntax` を正でない位置の出現として拒んだ
- nanoda_bin（Lean 4.36.0 の toolchain に入っている、Rust で書かれた検査器）にも、テストの書き出しと `Init.Prelude` を検査させた。合格させる書き出し 6 つと `Init.Prelude` は通し、落とさせる書き出し 15 個はどれも拒んだ。ただし nanoda_bin は書き出しの全部を検査し、どれか 1 つを拒むと全体を拒むので、拒んだ宣言が連載の検査器と同じとまでは言えない。実際、step10 の `fx10-loose`・step11 の `fx11-propproj`・観察用の `fx-prop` の 3 本は、書き出しを書き換えた帰納型の行までで切って渡しても同じ所（`src/expr.rs:403`、宇宙変数の数が合わない）で拒んだので、狙った宣言より前の、書き出しの再帰子を確かめる所で止まっている。ほかの落とさせる書き出し 13 本は、狙った宣言の手前までで切って渡すと通したので、狙った宣言かその後ろで拒んでいる
- 違いが 1 つ見つかった。step7 の観察用の書き出し `fx-prop.ndjson`（Nat の型を Prop に書き換え、再帰子は書き出しのまま残したもの）を、連載の検査器は通し、nanoda_bin は拒む。Prop に置いた Nat は構成子が 2 つなので、再帰子は動機の宇宙を宇宙変数として持たない。書き出しの再帰子は宇宙変数を 1 つ持ったままなので、作り直した再帰子と食い違う。連載の検査器は再帰子を自分で作り、書き出しの再帰子とは比べて記録するだけだが、nanoda_bin は書き出しの再帰子が自分で作ったものと同じことを確かめ、宇宙変数の数（1 と 0）が合わないとして拒む
- 本物の Lean のカーネル（toolchain の `leanchecker --from-export`）にも同じ書き出しを検査させた（`python3 leanchecker_compare.py`、出力は `results-leanchecker.txt`。番号の振り直しは要らない）。合格させる書き出し 6 つと `Init.Prelude` は通し、落とさせる書き出しは 15 本のうち 14 本を、どれも狙った宣言の所で拒んだ（nanoda_bin が手前で止まった `fx10-loose`・`fx11-propproj` も `w5snd`・`MyBox.n` で拒んだ）。leanchecker は再帰子の比べを全部の宣言の後に回す（`Lean/Replay.lean` の `checkPostponedRecursors`）。`fx-prop` は宣言を全部通したあと「Invalid recursor Nat.rec」で拒んだ
- leanchecker は `fx-order`（`snd` を `snd_eq` の後ろに動かしたもの）を通した。書き出しを名前の表にまとめ、使う定数を先に検査する（`Lean/Replay.lean` の `replayConstant`）ので、書き出しの中の順を使わない。連載の検査器と nanoda_bin は書き出しの順に検査するので拒む。宣言ごとの判定の違いではなく、読む順の違い
- 速さ（2026-12-09、M1 Pro、Init.Prelude を 1 回）: 本物の Lean のカーネル（`leanchecker --from-export`）0.4〜0.5 秒、`--fresh Init.Prelude` 0.6〜0.7 秒、nanoda_bin 約 0.3 秒、連載の Python 版 約 22 秒、Lean 版 約 26 秒（#eval）。ソースの行数とあわせて連載の step12.6 に書いた

## タクティク simp（Simp.lean・simp.py、2026-12-24）

実行は `Simp.lean` の冒頭のとおり（`Surface.lean`・`Rw.lean` を先にコンパイルする）。Python 版は `python3 simp.py`。出力は `results-simp.txt` で、Lean 版と Python 版は一字も違わない（diff で確かめた）。本物の `simp` と比べた `SimpReal.lean` の出力は `results-simp-real.txt`（エラーが出る所は、出るのが確かめたいこと）。

- 正しい版は 15 本とも期待どおり。壊した 6 版は、カーネルありでは偽の主張を 1 本も通さなかった。カーネルなしでは 2 版で通った
- `rw` で、∀ の引数が左辺の `fun` の中に出る等式を使うと、項を取り違える。カーネルなしでは偽の主張が 2 本通り、カーネルが拒む。`rw` は直していない
- 途中のゴールは `python3 simp_trace.py`（出力は `results-simp-trace.txt`）。`c + (b + a) = (a + b) + c` は、`add_comm` だけを順序を見て当てると 2 歩で終わり、見ないと 2 つのゴールを往復する。`(0 + a) + (0 + b) = b + a` は、順序を見なくても 3 歩で終わる
- 本物の `simp only` が `0 + a` に `Nat.add_comm` を先に当てることは `SimpOrderReal.lean`（出力は `results-simp-order-real.txt`）。渡す順や定理の名前を変えても同じで、`0 + n = n` を仮定で渡すとそちらが先に当たる

## タクティク induction（Induction.lean・induction.py、2026-12-24）

実行は `Induction.lean` の冒頭のとおり（`Surface.lean`・`Rw.lean`・`Simp.lean` を先にコンパイルする）。Python 版は `python3 induction.py`。出力は `results-induction.txt` で、Lean 版と Python 版は一字も違わない（diff で確かめた）。step6・`rw`・`simp` のファイルは変えていない。本物の `induction` と比べた `InductionReal.lean` の出力は `results-induction-real.txt`（エラーが出る所は、出るのが確かめたいこと）。

- 再帰子の型（`recType`）に motive を入れて場合の型を取り出すので、Nat に限らず、mini-lean で宣言できる帰納型なら動く。木、枝が無限にある木、構成子が 0 個の型、Prop の帰納型で試した。型の引数と添字のある帰納型は step6 の土台に無い
- 正しい版は 20 本（通るはず 10、偽 5、失敗するはず 5）とも期待どおり。壊した 7 版のうち 4 版は、カーネルなしで偽の主張が 1 本ずつ通り、カーネルありでは 0 本
- どの版でどの偽の主張が通るかは、動かす前に書いた予想のとおりだった。偽の主張は壊し方ごとに 1 本ずつ狙って作ったので、当たりやすい。「通るはず」の側では、`noShift` は「外の変数のあるテストは落ちる」とだけ予想していて、カーネルなしで 9 本通ることは予想に書いていなかった
- 1 回目に動かしたとき、正しい版で「通るはず」が 2 本落ちた。どちらも `induction` ではなく、テストの台本と前からある部分のせい。(1) `rw [mirror_node]` は、定義を開いて合わせるので `mirror (mirror (node l v r))` の外側の `mirror` に当たり、開いた形がゴールに残って次が見つからない。字面で合わせる `simp` に替えた。(2) `apply h` は、結論の形を決める穴が → の中に出ると、番号を直さずに入れる（`instM` がずらさない）。`exact` に替えた
- (2) は step6 の前からあるバグ（`instM` がずらさないことは `Simp.lean` の 3 節のコメントにも書いてある。`apply` で害が出る例は、今回見つけた）。`results-induction-trace.txt` の 8 に小さい例がある。正しい主張が示せなくなり、カーネルなしでは偽の主張が 1 本通る。カーネルありでは拒む。直していない
- `python3 induction_fuzz.py`（約 30 秒、出力は `results-induction-fuzz.txt`）は、でたらめな文脈とゴールで `induction` を動かし、場合ごとのゴールを公理で埋めて、できた項をカーネルに検査させる。正しい版は 3,000 個とも通った。壊した 5 版（各 500 個）では、どの版にも拒まれたものがあった
- `python3 induction_norevert.py`（約 3 秒、出力は `results-induction-norevert.txt`、2026-12-25）は、戻し忘れの版（noRevert）が拒まれた 22 個の理由を分ける。22 個とも、戻し忘れた仮定が、示したいことか、`generalizing` で戻した仮定の型に出てくる。通った 478 個には、そういう問題は無い
- 途中のゴールは `python3 induction_trace.py`（出力は `results-induction-trace.txt`）

## タクティク grind の小さい版（grind_mini.py、2026-12-24）

Python だけ（Lean では書いていない）。実行は `python3 grind_mini.py`（約 3 秒、出力は `results-grind.txt`）と `python3 grind_fuzz.py`（約 30 秒、出力は `results-grind-fuzz.txt`）。step6・`rw`・`simp` のファイルは変えていない。

- 作ったのは、合同閉包、証明の取り出し、回数に上限のある E-matching。線形算術・環・場合分け・真偽の伝播・整える段は無い。ゴールの否定は書かず、両辺を黒板に書いて同じ組になるのを待つ
- 取り出した項は mini-lean の項（ライプニッツの等しさ）で、`Eq.symm`・`Eq.trans`・`congrArg`・`congrFun`・`congr`・`Eq.refl` の 6 つの補題を先に mini-lean で証明して使う
- 正しい版は、通るはず 12 本と偽 6 本が期待どおり。正しいが届かない 3 本（条件付きの等式、succ を外す、帰納法）は、本物の `grind` では 3 本とも通る（`GrindReal.lean` の 8）
- 信じる段を 3 つに分けた。黒板で同じ組なら信じる / 項を取り出せたら信じる / カーネルが検査する。壊した 9 版のうち、黒板だけだと 4 版、取り出しまでだと 2 版が偽を通し、カーネルまでだと 0 版
- 予想は壊した版を動かす前に `grind_mini.py` の `predicted` に書いて commit した（1a3c557）。「偽」の列は 9 版とも予想どおり。「通るはず」の列は 4 版で外れた（funOnly・looseDirect・rootEdge・noReroot）。looseDirect では、形が正しく当たっていても、当てた項と定理の左辺は字が違うことがある（合同で等しいだけ）のを見落としていた
- 素朴な不動点の計算と、でたらめな問題 1,500 個で突き合わせ、同じ組かどうかは全部一致した。取り出した 7,264 個の証明はカーネルが全部通した。E-matching は形 674 個で、全部の組を変数に入れてみる方法と一致した
- 本物で動かしたものは `GrindReal.lean`（出力は `results-grind-real.txt`。エラーが出る所は、出るのが確かめたいこと）。勉強会2 の証明で作られた項の大きさは、`Avl.lean`（非公開）が要るので、公開していない `GrindSize.lean` で数えた
- 後から足したもの: `GrindReal.lean` の 13。`x ^ e = 1` で止まるのは、`Nat.pow_zero` の形 `x ^ 0` が登録の前に 1 に整えられ、使えない形になるため（`EMatchTheorem.lean` の `preprocessPattern`）。同じ形の、自分で決めた関数なら通る。はじめの解説の下書きは「`x ^ 0` という項が出てこないから」と書いていて、誤りだった

## タクティク omega（omega.py・OmegaReal.lean、2026-12-24）

本物の `omega` の観察が中心で、小さい版は Python だけ。`python3 omega.py` の出力が `results-omega.txt`。`--lean` を付けると、見つけた証拠を `omega` を使わない Lean の証明（`OmegaCert.lean`）に書き出して本物の Lean に検査させ（`results-omega-cert.txt`）、`--real` を付けると本物の `omega` と答えを比べる（`results-omega-compare.txt`）。本物を動かしたのは `OmegaReal.lean`（出力は `results-omega-real.txt`。エラーが出る所は、出るのが確かめたいこと）、本物が作る項の大きさは `OmegaSize.lean`（出力は `results-omega-size.txt`）。

- 小さい版は、整数の一次の `=`・`≤`・`<`・`≥`・`>` の仮定と、`=` でない結論だけを扱う。変数を 1 つずつ消し、最大公約数で割って端数を切り捨てる。「または」、自然数の引き算、割り算は無い。等式は 2 本の不等式として扱うので、本物より弱い
- 答えは 3 通り。「証明した」には足し方の証拠、「反例あり」には変数の値が付き、どちらも探す側のコードを使わない検査器が確かめる。残りは「分からない」
- でたらめな主張 3,000 個（変数は -3〜3 に限り、総当たりで真偽が決まる）で、正しい版は間違えなかった。正しい主張 1,500 個のうち 31 個は「分からない」。正しいものと偽のものがちょうど 1,500 個ずつなのは偶然で、別の種 5 つ（1,000 個ずつ）では正しいものが 473〜500 個だった
- はじめの 1,000 個を本物と比べると、小さい版が証明した 479 個は本物も全部証明し、偽の 513 個は本物も全部失敗した。小さい版が「分からない」と答えた正しい主張 31 個は、本物が 22 個を証明し、9 個は本物も失敗した。22 個にはどれも `=` の仮定があった
- 壊した 8 版の予想は、動かす前に `results-omega-predictions.txt` に書いた。偽の主張を「証明」するかどうかは、予想のとおりだった（5 版が「証明」し、検査ありでは 0）。外れたのは 2 つ。(1) `roundUp` と `divSome` は、正しい主張に間違った反例も出す。予想には書いていなかった (2) `negMul` は、はじめに手で書いた偽の主張 9 本では 1 本も「証明」しなかった。3,000 個の方で 1,373 個出たので、`x >= 1, x >= y |- y >= 1` を足した
- 3,000 個で `swapHyp` が全部を「証明」するのは、範囲の仮定（-3 以上 3 以下）まで逆に読んで、仮定だけで矛盾するため。壊し方の強さを比べる数ではない
- 途中の間違い: 本物と比べた 1 回目は、本物が偽の主張 400 個を証明したように見えた。Lean がエラーを 100 個で打ち切り、残りが通ったように見えていた。`-DmaxErrors=1000000` を付けて直した
- 版の違い: 使う公理は、Lean 4.36.0 では `propext` と `Quot.sound`、4.37.1 で通し例を動かすと `Classical.choice` も出た。どの補題から来るかは調べていない
- 後から足したもの: `OmegaReal.lean` の 10・11 と `OmegaSize.lean` の 5。正しいのに失敗する例（8）は、x を先に消せば見つかる。`omega` は、消した後に増える条件の少ない y を選び、選び直さない。箱の例の証明には、21 個の部品でできた変数の並びが 115 回出る
