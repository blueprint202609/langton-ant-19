# ラングトンの蟻：19マスのハイウェイ予想反例

初期状態が有限個（19個）の黒マスからなるにもかかわらず、ターン列がいかなる正の周期にも最終的に収束しない具体例です。

![19マスの初期配置](initial.svg)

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

19マスが理論上最小という主張ではありません。出典とライセンスについては [README.md](README.md) を参照。
