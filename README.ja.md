# ラングトンの蟻：19マスのハイウェイ予想反例

初期状態が有限個（19個）の黒マスからなるにもかかわらず、ターン列がいかなる正の周期にも最終的に収束しない具体例です。

![19マスの初期配置](initial.svg)

**19は、知られている最少の個数ではありません。** [Peiyuan Cai](https://github.com/Peiyuan-Cai/langton-ant-spiral-12) 氏が、このリポジトリの公開より前の2026年12月24日に、12マスの反例を公開しています。12月25日には、[offroad-ant](https://github.com/gtjmpaamgdgtpdj/langton-ant-97) 氏が10マスの反例を2つ公開しました。公開された反例と結果の一覧は、[Bartosz Naskręcki 氏のページ](https://nasqret.github.io/langton/)にあります。

## 内容

| 場所 | 中身 | 状態 |
|---|---|---|
| [Langton19.lean](Langton19.lean) | 下の19マスの反例 | Leanで証明 |
| [six-boards/](six-boards/) | 19マスの反例6つを、1つの定理にまとめたもの | Leanで証明 |
| [reverse-orbit/](reverse-orbit/) | そのうち2つから、蟻を逆向きに動かして得られる盤面 | Leanで証明 |
| [highway-switch/](highway-switch/) | 同じ有限の盤で、ハイウェイになる場合と永久に周期的にならない場合の両方が起こること | Leanで証明 |
| [highway-switch/PROOF.md](highway-switch/PROOF.md) | 「ハイウェイになるか」の判定が P困難であること | 手による証明。第三者の確認はなく、Leanは一部だけ |
| [classification/](classification/) | **ハイウェイ予想のうち、何が残るか。** 終わり方の分類予想と、証明できたこと、意見がほしい点（[日本語の本文](classification/CLASSIFICATION.ja.md)、[英語の要約](classification/README.md)） | 予想は未証明。証明した部分は、Leanのものと手によるものがある |

## 初期配置

アリは原点 (0,0) から北向きに開始します。黒マス座標は [cells19.txt](cells19.txt) の19組。その他は白です。白で右、黒で左へ90度回転し、色を反転して1マス前進します。

![19マス版の挙動](evolution.gif)

図とアニメーションは有限時刻の例示であり、それ自体が無限の挙動を証明するものではありません。

## Leanによる検証

[Langton19.lean](Langton19.lean) は独立したLean 4証明（1,409行）。元の証明を変更せず、Lean 4.33.0標準カーネルで確認しました。証明の初期位置 (-4,-5) と各マスを (4,5) 平行移動すると上の配置になります。

```sh
ulimit -s unlimited
lean --trust=0 -j1 -s262144 Langton19.lean
```

- Langton.never_periodic：任意の正の周期を否定。
- Langton.no_highway：104周期を否定。
- Langton.cells_count：初期黒マスが重複なしの19個であることを証明。
- 主定理は標準3公理（propext, Classical.choice, Quot.sound）のみ。sorryAx・追加公理・native_decide・Mathlibなし。
- 計測：実時間56.22秒、ピークRSS 1,742.7 MiB。

19は最少ではありません。10マスで足ります（上を参照）。

## 6つの19マスの盤面

上の盤面は、これまでに見つかっている19マスの反例6つのうちの1つです。6つは次の17マスを共有します。

```text
0 6; 1 -2; 1 1; 1 5; 1 7; 2 -5; 5 6; 5 13; 6 -2; 6 13; 7 0; 7 12; 8 0; 8 11; 9 1; 10 2; 10 3
```

残りの2マスは、(1, 2) か (−1, 2) と、(6, 10)、(4, 10)、(5, 8) のどれかです。[six-boards/Langton19All.lean](six-boards/Langton19All.lean) の `Langton.all_never_periodic` は、6つのどれについても、上と同じ座標で、ターン列が最終的に周期的にならないことを示します。19マスの反例がこの6つで全部であることは、証明していません。

## 蟻を逆向きに動かす

蟻の規則は逆にたどれるので、1つの盤面から、同じ渦に入る前の盤面が無限に得られます。黒マスをどれか1つ消すと必ず標準のハイウェイになる盤面を、**臨界**と呼びます。上の盤面を a、a の (1, 2) と (6, 10) を (−1, 2) と (4, 10) に替えた盤面を e とします。[reverse-orbit/](reverse-orbit/) では、次をLeanで証明しています。

1. a と、a より前の盤面に、黒がちょうど k 個の臨界な盤面があるのは、19 ≤ k ≤ 87 のとき、またそのときに限る。
2. すべての t ≥ 1978 で、e の t 歩目のターンは、a の t + 32 歩目のターンと一致する。e と、e より前の盤面には、19から1614までのすべての k について、黒がちょうど k 個の臨界な盤面がある。1614は計算を止めた所で、それより大きい k は未解決。

この方法は、Naskręcki 氏が[先に公開しています](https://nasqret.github.io/langton/#every)。Cai 氏の12マスから始めて、12以上のどの個数にも反例があることをLeanで証明したと報告し、[12から741までの各個数の臨界な盤面](https://nasqret.github.io/langton/sizes/)も公開しています。

## ハイウェイと渦の分岐

n ≥ 0 に対して r = 43 + 4n とし、縦横とも −r から r までの正方形を Q とします。[highway-switch/](highway-switch/) では、Q の外に有限個の黒をうまく置くと、**Q の中をどう塗っても**次が成り立つことを、Leanで証明しています。

- 蟻を (r, r+1) から北向きに始めると、ターン列ははじめから104歩の周期になり、104歩ごとに (2, 2) 進む。
- 同じ盤で、蟻を (r−2, −r−1) から南向きに始めると、ターン列は最終的に周期的になることがなく、蟻は Q の中を一度も読まない。

外側の黒は、`Langton19.lean` の渦を適当な時刻で止めたものです。もう1つの定理は仮定つきです。有限の計算が、外側を変えずに、あるビットが真なら1つ目の入口、偽なら2つ目の入口へ蟻を運ぶなら、その初期配置がハイウェイになるのは、ビットが真のとき、またそのときに限ります。このフォルダのLeanでは、「ハイウェイ」は、ターン列がいつか104歩の周期になることを指します。

[PROOF.md](highway-switch/PROOF.md) では、これを使い、Q の中に [Gajardo、Moreira、Goles](https://arxiv.org/abs/nlin/0306022) の回路を置いて、有限の配置がハイウェイになるかの判定が **P困難**であることを、手で証明しています。**全体はLeanで証明しておらず、第三者の確認もまだありません。** Leanにないのは、回路の配置の正しさ、どの大きさの回路にも使える経路、対数領域での構成です（[FORMALIZATION.md](highway-switch/FORMALIZATION.md)）。決定不能であるとは主張していません。

## 追加分の確かめ方

Lean 4.33.0 の `lean` と `leanchecker` に PATH を通して実行します（Linux、Mathlib不要）。

```sh
# 6つの盤面: 約10分、3 GB
cd six-boards
ulimit -s unlimited
lean --trust=0 -j1 -s262144 -o Langton19All.olean Langton19All.lean
LEAN_PATH=. leanchecker Langton19All
```

```sh
# 逆向き: 約75分、12.5 GB、3プロセス（Python 3.8以降）
cd reverse-orbit
python3 build.py 12.5 3
```

```sh
# 分岐: 約4分、2 GB
cd highway-switch
./build.sh
```

すべて、まっさらな写しから `--trust=0` で作り直し、`leanchecker` でも確かめました。定理が使うのは標準の公理（propext, Classical.choice, Quot.sound）だけで、sorryAx・追加公理・native_decide はありません。

## 出典

証明は、offroad-ant 氏の [Langton97.lean](https://github.com/gtjmpaamgdgtpdj/langton-ant-97/tree/f02fb32c62cf7a0e931552ffb3171c3bc4741d56)（MIT License, copyright 2026 offroad-ant）をもとにしています。元の著作権表示とMITライセンスは、ソースと [LICENSE](LICENSE) に残しています。`six-boards/` と `reverse-orbit/LangtonAnt/Marks/` も、データだけを替えて同じ証明を使い、各ファイルに表示を付けています。`classification/` の出典と利用条件は、[そのREADME](classification/README.md#credits-and-licences)にまとめました。ほかの公開済みの盤面と定理は、リンクで引用するだけにしています。
