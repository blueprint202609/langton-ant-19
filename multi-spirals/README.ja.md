# ラングトンの蟻の多重渦

## 現在の実例と一般理論

| 等しい帯数 r | 最大座標距離の成長係数 | 証明状況 |
|---|---|---|
| 1 | 1/4 | [19マスの例](../README.ja.md)、Lean |
| 2 | 1/√32 | [1,580マス・983,040配置族](r2-1580-family/)、Lean・[独立確認](https://github.com/nasqret/langton/issues/1#issuecomment-8239112071) |
| 3 | 1/√48 | [Gundersen氏](https://github.com/404RubberDuck/langton-ant-research/tree/main/three-lap-spiral)、公開Lean・折り畳み |
| 4 | 1/8 | [Gundersen氏](https://github.com/404RubberDuck/langton-ant-research/tree/main/four-lap-spiral)、公開構成と全世代検査 |
| 5 | 1/√80 | [原構成](r5-five-laps/README.ja.md)2,826,281マス、[Uriel氏の縮小例](https://github.com/CalibratedGhosts/ant-windows/blob/97d00ac56921879d057c16c54af3e2fad5449de5/five-laps/SHORT.md)2,500,761マス。両方とも[nasqretによる独立全世代検査](https://github.com/nasqret/langton/issues/1#issuecomment-8292889440)合格。Lean未形式化 |
| 6 | 1/√96 | [6重渦](r6-six-laps/README.ja.md)1,514,468マス。計算機による全世代検査、第三者の検査はまだ。Lean未形式化 |
| 7以上 | 等帯数・矩形型なら1/(4√r)と予測 | 未解決 |

距離は時刻tまでに到達した最大座標距離。構成一般論は[位相圏](phase-category/README.ja.md)、局所条件と打開した探索は[帯の則](phase-category/LANE-LAWS.ja.md)を参照。有限カタログの排除は任意rの存在・不存在を決めない。

## 更新（2027年1月2日）：6重渦

- [6重渦](r6-six-laps/README.ja.md)：初期の黒マス 1,514,468 個から、6周を1組として永久に広がる具体例。4,700世代までは全歩の照合、以後の全世代は射線の検査で証明。Leanの証明はまだない。

## 更新（2027年1月2日）：5重渦

- [5重渦](r5-five-laps/README.ja.md)：初期の黒マス 2,826,281 個から、5周を1組として永久に広がる具体例。永久性は、黒マスの一覧だけを使う計算機検査で証明。Leanの証明はまだない。三重渦と四重渦の最初の例は [Benjamin Gundersen 氏](https://github.com/404RubberDuck/langton-ant-research)による（2026年12月31日）。

以下はそれ以前の記録。三重以上を未解決としている箇所は、3・4・5・6周についてはその後解決した。

2026年12月27日の研究成果。標準の無限正方格子、原点・北向きからの開始を基本とする。

## 更新：二重渦の新6構造・5929マス

- [二重渦の複数構造と縮小](r2-variants/README.ja.md)：旧型6229、新型6253、非恒等角6297、別の非恒等角5929マスへの削減。元の幾何を含む7型と4削減盤面をPython/C++で永久性検証。5929は元の二重渦と異なる角界面閉路を持つ。
- [三重渦への共同合成](r3-joint/README.ja.md)：群移動幅と層数の合同条件、移動幅6・三層の直線壁の有限分類、三角電荷・時系列の共同検査、4角の幾何閉包と訪問回数有界SAT。一般の三重渦は未解決。

以下は初回公開時の成果。

- [6654マスの二重渦](double-6654/README.ja.md)：Gundersen氏の8318マスから1664マス（20%）削減。610,939歩の有限証明書を折り畳み帰納法に接続し、永久性を厳密に証明。独立したPython/C++検査が一致。Leanは幾何・折り畳み・差分安全性等を検証済みだが、有限初期区間の全面的なカーネル検証は未完了。
- [多重渦の必要条件](multilayer/README.ja.md)：孤立したアフィン直線壁模型では層間距離は2以上、r層の幅は2(r−1)以上。121状態・248遷移、密集終端受理0。特定の正準恒等角カタログでは整数双対によりr≤9。Leanで関連する構造補題と有限グラフを検証。

二重渦の成長係数は1/√32。6654は最小性の主張ではない。三重・四重・[五重](r5-five-laps/README.ja.md)・[六重](r6-six-laps/README.ja.md)の例は見つかっており、七重以上の存在・不存在は未解決。直線模型やカタログの条件を外した一般化は行わない。

原型と折り畳み法は[Benjamin Gundersen氏](https://github.com/404RubberDuck/langton-ant-research/tree/619c3193a6d0965a8d3f2414e0a1348cce75ced7/two-lap-spiral)、汎用Lean補題はHenrique Balieiro氏に帰属する。詳細な出典とライセンスは各サブフォルダを参照。

[英語版](README.md)・[修正後の分類予想](../classification/REVISION.ja.md)
