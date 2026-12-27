# ラングトンのアリがハイウェイになるかの判定は P困難（Lean 4.33.0）

English: [README.md](README.md)

> **定理**（`Check18.text_highway_hard`。旧 `highway_hard` も保持） 有限の盤が与えられたとき、アリがハイウェイになるかを判定する問題は **P困難**である。つまり、多項式時間で解けるどの問題も、対数領域で計算できる変換でこの問題に帰着する。

「曲がり方が、いつか何らかの周期でくり返すか」という問題も、同じく P困難である（`periodic_hard`）。証明では、盤の上に論理回路を描く。どんな論理回路 C と入力 x についても、次のような有限の盤が作れる。

- C の値が真なら、アリはハイウェイになる。
- C の値が偽なら、アリの曲がり方は永久に周期的にならない。

その途中で、**回路の値の問題が P完全であること**も証明した（`cvp_pcomplete`）。これはよく知られた定理（[Ladner 1975](https://doi.org/10.1145/990518.990519)）で、ここではチューリング機械の定義から始めて証明している。

アリは標準のもの（白で右、黒で左）である。Lean の標準ライブラリだけを使い、Mathlib は使わない。`sorry`、`native_decide`、追加の公理はない。使う公理は `propext`、`Classical.choice`、`Quot.sound` だけである（[records/Audit.log](records/Audit.log)）。

**第三者による定義と形式証明の確認（2026年12月27日）。** Kenichi Osaki 氏が [Issue #2](https://github.com/blueprint202609/langton-ant-19/issues/2) で照合し、32ファイルの再検査を報告し、標準ハイウェイに対する強化補題を提供した（AI支援、査読ではない）。提供された2ファイルを著者側でもLean 4.33.0とleancheckerで確認した。

**強化された主張18：** 標準ハイウェイなら成り立ち、成り立てば最終的に旋回が周期的になる性質Pは、どれも判定がP困難（`Check18.hard_between`）。[改訂した分類](../classification/REVISION.ja.md)の成否に依存しない。

## 証明していないこと

1. **ハイウェイの問題が P に入ることは示していない。** 決定できることも示していない。だから、P困難であって、P完全とは言っていない。決定不能であるとも主張していない。
2. **`LogSpace` は、チューリング機械ではなく、小さなレジスタ言語で定義している。** 両者が同じ関数を計算することは、Lean で証明していない。普通の意味の P困難性に要るのは片方だけ、「`LogSpace` の関数は、普通の対数領域の機械でも計算できる」ことである。決まった個数のレジスタを2進で覚えればよく（どれも (長さ+2)^c 以下）、型どおりの事実だが、普通の対数領域機械への最終的な翻訳はLeanにはない。[RegisterMachine.lean](RegisterMachine.lean)で逐次意味、有限制御、レジスタ上界が形式化された。
3. 帰着を2つ続けても帰着になること（`Reduces` の推移律）。盤をチューリング機械の計算の表から直接作るので、ここでは要らない。
4. Lean の `Highway` は、ある時刻から先、曲がり方が104歩ごとにくり返すことを指す。南東の出口（ハイウェイになる方）の1歩後から先の曲がり方が、何もない盤のアリの10,079歩目から先と同じであることも証明している（`se_is_blank_highway`）。旧定理の文には入っていないが、[TextHighway.lean](TextHighway.lean)の `Check18.TextHighway` は本文の標準旋回語と縦横2マス変位を両方要求し、`Check18.text_highway_hard` がその意味でのP困難性を示す。

## 読んでほしい定義

| 定義 | 内容 | ファイル |
|---|---|---|
| `State`、`step`、`run` | 盤とアリ、その規則。`true` が黒 | [base/Langton12.lean](base/Langton12.lean) |
| `Highway`、`EventuallyPeriodic` | ある時刻から先、曲がり方が104歩ごとに／何らかの正の周期でくり返す | [base/Core.lean](base/Core.lean) |
| `TM`、`TM.init` | 決定性の1本テープのチューリング機械。テープは両側に無限、状態と文字は有限個。入力は0番目のマスから右に並び、ヘッドは0番目から始まる | [Machine.lean](Machine.lean) |
| `PolyTime A` | ある機械と定数 c があって、どの語 w でも (長さ+2)^c 歩以内に止まり、受理するのは A w のとき、またそのときに限る | [Machine.lean](Machine.lean) |
| `Prog`、`Run`、`LogSpace f` | 決まった個数のレジスタを持つ1つのプログラムが f を計算し、どのレジスタも (長さ+2)^c を超えない | [Logspace.lean](Logspace.lean) |
| `Reduces A B` | `LogSpace f` で、どの語 w でも A w ⇔ B (f w) となる f がある | [Words.lean](Words.lean) |
| `PHard B`、`PComplete B` | `PolyTime` のどの A も B に帰着する／さらに `PolyTime B` | [Hard.lean](Hard.lean) |
| `CVP` | 語が表す回路の値は真か | [Reduction.lean](Reduction.lean) |
| `HighwayProblem`、`PeriodicProblem` | 語が表す盤のアリは、ハイウェイになるか／周期的になるか | [Reduction.lean](Reduction.lean) |

**レジスタ言語。** プログラムにできるのは、1を足す、1を引く、0かどうかで分かれる、くり返す、レジスタの番号の入力ビットを読む、その番号が入力の終わりより先かを調べる（`ifend`）、出力に1ビットを足す、だけである。入力は書き換えられず、出力は読めない。`ifend` は欠かせない。これがないと、語 w と、w の後ろに0を足した語を区別できず、P困難な問題が1つもなくなる（`blind_not_hard`）。

**回路。** ゲートは、読む線の番号の列である。値は、読んだ線の値の NAND とする。`[i,j]` が普通の NAND、`[i]` が NOT、`[]` が定数の偽になる。ゲート i は線 `inputs + i` に書き、前の線だけを読む。回路の値は、最後のゲートの値である。AND、OR、NOT、定数の回路（`BoolCircuit`）は、この形に直して扱う。

**語。** 数 n は、1を n 個並べて0で閉じる。足りないビットは0とみなす。だから、どんな語も回路として読め、どんな語も盤として読める。

| | 並べるもの（この順） | 読み方 |
|---|---|---|
| 回路 | 入力の本数 m、ゲート数 g から1を引いた数、入力の値 m ビット、g 行 (m+g) 列の表 | 表の q 行 i 列が1なら、ゲート q は線 i を読む。数えるのは前の線（i < m+q）だけ |
| 盤 | 半径 r、数 p と q、向き2ビット（1つ目が1なら東西、0なら南北。2つ目が1なら東または北、0なら西または南）、(2r+1)² マスの色 | マス (a, c) の色は (a+r)(2r+1)+(c+r) 番目で、1が黒。正方形の外は白。アリは (p−r, q−r) にいる |

どの回路と入力にも、このような語がある（`cvp_circuitWord`）。黒マスが有限個のどの盤にも、アリの場所と4つの向きのどれについても、語がある（`every_board`）。

## Issue #2 で追加した定義と定理

- `boardOf`（[Reduction.lean](Reduction.lean)）、`readTurn`（[base/Core.lean](base/Core.lean)）、`circuitOf`、`inputOf`、`Circuit.value` が意味を決める定義である。
- `Check18.TextHighway`、`Check18.text_highway_hard`、`Check18.hard_between`、`Check18.text_iff_value`：[TextHighway.lean](TextHighway.lean)。
- `Check18.run_iff`、`Check18.finite_control`、`Check18.logSpace_iff`：[RegisterMachine.lean](RegisterMachine.lean)。
- 両ファイルは Osaki 氏が Issue #2 に提供したコードを、出典表示を加えて収録したものである。[検査記録](records/review-20261227.log)。

## 主な定理

| 定理 | 内容 | ファイル |
|---|---|---|
| `highway_hard`、`periodic_hard` | **アリについての2つの問題は P困難** | [Hard.lean](Hard.lean) |
| `cvp_pcomplete` | 回路の値の問題は P完全 | [Member.lean](Member.lean) |
| `highway_iff_value` | 正しい NAND 回路 C と入力 x のすべてで、`Highway (compile C x)` ⇔ C の値が真。`EventuallyPeriodic` でも同じ | [Compile.lean](Compile.lean) |
| `highway_iff_bool` | AND、OR、NOT、定数の回路でも同じ | [Boolean.lean](Boolean.lean) |
| `cvp_reduces_to_highway` | 回路の値の問題は、ハイウェイの問題に帰着する | [Reduction.lean](Reduction.lean) |
| `compile_finite`、`compile_small` | 盤の黒マスは有限個。j = 5·線の数 + 9·ゲート数 + 3、T = 256j² + 4696j + 20933 とすると、T + 12 + (8j+57)² 個以下で、座標の絶対値は T + 11 以下 | [Compile.lean](Compile.lean)、[Size.lean](Size.lean) |
| `same_finite_board_two_outcomes` | 半径 r = 28 + 4m（m ≥ 0）と、正方形の中の塗り方のすべてについて、次のような有限の盤がある。アリは、南西の出口からは永久に周期的にならず、南東の出口からは1歩後からハイウェイになる | [base/Switch.lean](base/Switch.lean) |
| `every_position` | 2マスのレジスタから2つの出口への配線。場所が足り、入口座標 P+Q が奇数であるという Room の条件を満たす限り、どの大きさ、どの位置でもよい | [base/Circuit.lean](base/Circuit.lean) |
| `cut_cell` | 正方形の外の各マスの色を、歩数を数えずに書く式 | [Exterior.lean](Exterior.lean) |
| `tableau_value` | 計算の表の回路の値が真 ⇔ 機械が T 歩後に受理状態にいる | [Tableau.lean](Tableau.lean) |
| `cvp_polytime` | 1台のチューリング機械が、どの回路の値も (長さ+2)^8 歩以内に求める | [Member.lean](Member.lean) |

## しくみ

**1. 分岐。** Peiyuan Cai 氏の12マスの渦を、正方形を最後に出た直後で止める。正方形の外の黒は残し、中は自由にする。南西の角から出たアリは、渦の続きを描く。南東の角から出たアリは、きれいな帯に出て、ハイウェイで走り去る。どちらの場合も、正方形には二度と戻らない。

**2. 正方形の中の回路。** ゲート1個を、東へ歩く段と西へ歩く段の2段で計算する。

```text
入力の行   [x0][x1][x2] ...            レジスタ：線ごとに、横に並ぶ2マス
  ┌→ ───── 読みながら東へ ──────→ ┐    値を下の段へ写す。ゲートが読む線では AND を取る
  │                                │    （「ここまで全部真か」を、2本のレールのどちらを通るかで覚える）
  └← ───── 書きながら西へ ←────── ┘    値を下の段へ写す。ゲートの列にだけ NAND を書く
  （次のゲートも同じ。1ゲート＝2段）
行 0       [v0][v1][v2] ... [vN-1]     最後の列が回路の値。白＝真
  → 配線が最後のレジスタを読み、白なら南東の出口へ、黒なら南西の出口へ
```

段は、横18マス、縦17マスの箱を並べたものである。箱は4種ある。東へ歩く段には「写す」と「AND」、西へ歩く段には「写す」と「書く」を使う。Lean の核が、箱ごとに、入るレール2通りとレジスタの色2通りのすべてで、アリを歩かせて確かめる（16通り）。`sweep` が、箱を何個並べてもよいことを示す。線が N 本、ゲートが G 個なら、横 18N + 6 マス、縦 34G + 6 マスに入る。

図の `#` は黒、`.` は白、`?` は読まれないマスである。右の図の数字は部品、英字は部品をつなぐ道を表す。`rr` はレジスタである。1、2、6 はレジスタを読む分かれ道、0 は2本のレールの合流、4、5、8 は道の交差、3 と 7 は出口の合流である。

<details><summary>写す箱、東向き（<code>copyE</code>）</summary>

```text
16 ????????rr.???????   ........111.......
15 ???####?.##.??????   ...aaaa.1111......
14 ?.#.....#.#.?..???   .555aaa11111.mm...
13 ?##.#?.#...#.##.??   .5555.i11111mmmm..
12 ?.###.#?#.?.#??#.#   .5555ii.kk.mm..333
11 .###.#?#.?.#????#.   g555ii.kk.mm....33
10 ##.#.#?#..#?##??..   gbb000.kkmm.88..33
 9 ?#...#?#.....##..#   .bb000.222228888qq
 8 ?#.?.#?#...######?   .bb.00.222228888q.
 7 ??#.?.#?#..##.##??   ..bb.ff.22228888..
 6 ???#.?.####.?.##.?   ...bb.ff2222.ppoo.
 5 ..??#.?...##..#?#.   dd..bb.ffjj6666.oo
 4 ##.??#...#.####?##   ddd..b4444j6666.77
 3 ??#.??###..###.?.#   ..dd..4444e6666.77
 2 ???#.?#.#.##.#?.#.   ...dd.4444e666.777
 1 ????#..###...#.#??   ....dd4444ll66rr..
 0 ?????###..#####???   .....ddccllllrr...
```

</details>

<details><summary>AND の箱、東向き（<code>andE</code>）</summary>

```text
16 ???????.rr.???????   .......1111.......
15 ???????...#???????   .......1111.......
14 ??????#.?.#???????   ......11.11.......
13 ?????#.?.##.??????   .....a1.111j......
12 ???.#.??.#?#.?????   ...555..ii.jj.....
11 ???##.##..#?#.????   ...5555000f.22....
10 ....###.#..##.???.   ggg5555000f222...k
 9 ######.#??.#.....#   ggg555h0..e2222kkk
 8 ??#.?##??.##...##?   ..bb.hh..ee2222kk.
 7 ??#...#?.#?.##.???   ..b4444.ee.2222...
 6 ???###..#????#.???   ...4444ee....ll...
 5 ???#.#.#?????##.??   ...4444e.....33n..
 4 .??.###??????.##..   d..4444......33nnn
 3 #..##.??????.#.?##   ddddcc......333.nn
 2 ?##??#.????.#?????   .dd..cc....mm.....
 1 ??????#.??.#??????   ......cc..mm......
 0 ???????#..#???????   .......ccmm.......
```

</details>

<details><summary>書く箱、西向き（<code>writeW</code>）。左右を反転し、白黒を入れ替えて示す。この図の数字と英字は、区別のための名前</summary>

```text
16 ??????????????????   ..................
15 ??????????????????   ..................
14 ??????????????????   ..................
13 ??????????????????   ..................
12 ??????????????????   ..................
11 ..????????????????   cc................
10 ##.???????????????   ccc...............
 9 ??#.??????????????   ..cc..............
 8 ???#.?????????????   ...cc.............
 7 ????#.????????????   ....cc............
 6 ?????#.???????????   .....cc...........
 5 ??????#.????????..   ......cc........dd
 4 .??????#.??.....##   a......cc..ddddddd
 3 #.??????#..#####??   aa......000ddddd..
 2 ?#...???###???????   .aaaa...000.......
 1 ??###...#.#???????   ..aaaaaa000.......
 0 ?????###..#???????   .....aaaabb.......
```

</details>

**3. 盤を対数領域で書き出す。** 1マスの色は、入力の本数、ゲート数、入力の値、「ゲート q は線 p を読むか」から、1つの式で求まる（`cond_compile`）。アリを歩かせることも、ゲートについての再帰も要らない。このような式を並べた語は、対数領域で計算できる（`logspace_pieces`）。

**4. チューリング機械から回路へ。** T 歩の計算を表にする。行 t は t 歩後のテープで、幅は 4T+5 マスである。マスの中身は、前の行の3マスだけで決まる（`cellAt_step`）。だから、1歩につき NAND が2段あれば足りる。どのゲートがどの線を読むかも式で書けるので、3 をこの回路の盤にそのまま使える。

**5. 回路の値を求める機械。** `CVP` が P に入ることは、1台のチューリング機械で示す。語の先頭のマスに線の値を書き、残りのビットを左から1つずつ使う（[Eval.lean](Eval.lean)）。

## `highway-switch/` との関係

[highway-switch/PROOF.md](../highway-switch/PROOF.md) は、同じ主張の、前に書いた手の証明である。このフォルダは、その証明を完成させたものではなく、別の作り方による。19マスではなく12マスの渦を使い、論文の回路の配置ではなく独自の配置を使い、配線もすべての大きさについて作った。ここの証明に `highway-switch/` のファイルは要らない。

## 確かめ方

Lean 4.33.0 の `lean` と `leanchecker`、それに `make` を使う（Linux）。

```sh
LEAN_BIN=/path/to/lean-4.33.0/bin JOBS=4 ./build.sh     # 4つ並べて約2分、1つにつき2 GB
```

34モジュールをすべて `--trust=0` でコンパイルし、公理と定義を表示し（[Audit.lean](Audit.lean)）、`leanchecker` で再検査する。元の32モジュールの記録と、今回の34モジュールの[検査記録](records/review-20261227.log)は [records/](records/) にある。

次の Python のプログラムは、一部を Lean なしで確かめ直す。計算であって、証明ではない。

```sh
python3 checks/check_words.py                              # 回路の語 → 盤の語 → 盤 → アリ
LEAN_PATH=build lean --run checks/DumpBoard.lean > board.txt
python3 checks/check_board.py board.txt                    # Lean が書き出した盤でアリを動かす
python3 checks/check_machine.py records/rules.txt          # Eval.lean のチューリング機械を動かす
```

- `check_words.py`：NAND、XOR、多数決の全入力16通りと、空の語、でたらめな語12個。正方形の外は渦の盤と一致する。アリは回路の値どおりの出口から出て、その後2万歩、ハイウェイまたは渦と一致する。
- `check_board.py`：同じ16通りを、正方形の中を Lean に書き出させて試す。
- `check_machine.py`：長さ10以下のすべての語を含む3,547語。`records/rules.txt` は `LEAN_PATH=build lean checks/DumpMachine.lean` の出力である。

`checks/genblank.py` は `base/BlankHighway.lean` を書き出す。

## ファイル

`base/`（渦、分岐、配線）→ `Walk` → `Box` → `Sweep` → `Gates` → `Compile` → `Boolean` → `Size`。別に `Logspace` → `Closure` → `Words`。`Exterior`、`Compile`、`Words` → `Cells` → `Reduction` → `Tableau` → `Hard`。`Machine` はチューリング機械の定義。`Eval` → `Member` は、回路の値の問題が P に入ることの証明。`Blind` は、`ifend` が要る理由。

## AI の利用

問いを立て、方針を決めて進めたのは著者である。証明、Lean のコード、計算、文章の多くは、著者の指示のもとで AI の Claude が作った。Lean の証明は核の検査を通っているが、主張18の定義と本文の対応は Osaki 氏が Issue #2 で照合した。

## 出典と利用条件

- **12マスの渦：** [base/Langton12.lean](base/Langton12.lean) は、[Peiyuan Cai](https://github.com/Peiyuan-Cai/langton-ant-spiral-12) 氏の `lean/Counterexample.lean` を、1文字も変えずに使っている（MIT、[LICENSES/Cai-MIT.txt](LICENSES/Cai-MIT.txt)）。その土台は、offroad-ant 氏の [langton-ant-97](https://github.com/gtjmpaamgdgtpdj/langton-ant-97) である（MIT、[LICENSES/offroad-ant-MIT.txt](LICENSES/offroad-ant-MIT.txt)）。
- **アリによる計算：** アリが読むレジスタ、行き来する段でゲートを計算すること、道の合流と交差は、A. Gajardo、A. Moreira、E. Goles, [Complexity of Langton's ant](https://arxiv.org/abs/nlin/0306022) の考え方による。この論文は、アリが決まったマスを踏むかの判定が P困難であることを示した。ここの箱の図形は、論文の図を使わずに、計算機で探して作った。
- **計算の表を回路に直す方法と、回路の値の問題の P完全性：** R. E. Ladner, [The circuit value problem is log space complete for P](https://doi.org/10.1145/990518.990519), SIGACT News 7(1), 1975。
- **このリポジトリの分：** 12マス版の分岐は blueprint202609 が見つけた。`Words.lean`、`Cells.lean`、`Reduction.lean` も blueprint202609 による。回路の設計、`Eval.lean` の機械の設計と、ほかの Lean のファイルは、著者の指示のもとで Claude が作った。
