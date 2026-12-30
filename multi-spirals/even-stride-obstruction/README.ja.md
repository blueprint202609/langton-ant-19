# Langton の蟻：偶数 stride の保存則

2026-12-30 JST。先行する odd-layer-obstruction の一般化。対象は水平に同じ stride だけ移動し、向きを復元する普通のターン語と、その実座標読取り列から作る周期壁のバルクである。全ての平面上の渦をこのモデルに還元したものではない。座標の物理的位相は x−y+heading ≡0 (mod 2)。行・位相は (y mod 2, (x−y) mod s)。

## 標準 Lean 4.9.0 の成果

- OddLayer.lean：既公開の stride=2 奇数壁の排除。
- CoarseStride.lean：任意の正の偶数 stride が 2 (mod 4) の場合、奇数壁の白始まり交互バルクは、細分化した位相に残留黒が最低4個必要。残留黒0の奇数壁を排除。stride=2 自体ではさらに完全排除。
- StrideFour.lean：任意の語長・壁数について、四つの mod4 保存則から二値8位相の256候補を10個（黒0が1、黒4が8、黒8が1）へ絞る。r 奇偶に無関係。必要条件であり、各プロファイルの実現性を主張しない。
- StrideFourControls.lean：離れた3本の V32 直線壁が stride=4 で合法・無残留となる明示的検査。奇数壁そのものを排除することは不可能。これは角・有限初期盤面を備える3重渦ではない。
- RowContrast.lean：任意の水平壁における行内位相差の mod4 保存則。
- PhaseLaw.lean：任意の正偶数 stride・任意の長さについて、有限状態の局所ポテンシャルを検査すれば、実際の幾何学語の和の保存則が成立する。LegalStrip は細位相の読取りを全て一度使い、白から交互であることを仮定して二値残差を導く。multiple_aggregate_charge_law は任意の stride 整数倍に対して成立する。
- EvenCertificates.lean：2,4,6,8,10,12,14,16 の有限証明書と、その任意語長・任意壁数の帰結。

Lean は --trust=0 で実行。標準3公理のみ（各ログの #print axioms を参照）。チェックされていない一時的な試作ファイルは成果として含めない。

## 整数格子計算

hnf.py, certificates.py は物理位相の有限有向グラフを構成し、根からの経路 P(v) により各辺の差 P(u)+edge−P(v) を整数列ベクトルとする。全閉路の加法的ラベルの格子はこの差で生成される（強連結グラフであるため）。HNF の逆行列から保存則の有限証明書を生成する。各証明書の健全性は Lean で確認した。一方、HNF そのものの完全性計算は Python/SymPy であり Lean では監査していない。

certificate-data.json, certificate-census.log は s<=16 の二値位相プロファイル集計。coarse_census.py は gcd(s,8) の小さい証明書に投影して s<=64 のプロファイル数を計算し s<=16 の直接 HNF と一致をチェック。候補の列挙であり、実現可能な壁の列挙ではない。

## 直線壁の有限完全探索と構成的探索

expanded24/ の new_wall_triples_physical24.cpp は stride=4 の新カタログ707語（24歩以下の語または参照 V32）を対象とし、物理位相・10個の合法残差候補と支持範囲による有限相対配置還元を使う。少なくとも一つ24歩の語を含む場合の8分割全探索：7,876,244,924 個の候補3組、768,120 個の最終行整合、5,628 個の合法、分解不能0。以前の20歩以下の探索とは別の区間。任意長の壁や角を除外するものではない。

synthesis/ の同一終点局所置換・物理位相回転・ビーム探索・4シード各100万回の突然変異探索：新しい分解不能な3本壁は確認されなかった。有限探索は非存在証明ではない。

## 外部成果との対応

Aether-254 WallMemory（V32/J0/J1）、LiftoffLumberjack Independent-Detours、VisitSchedules の成果は前段の公開成果と整合する。nasqret/langton issue #1 の20:14 JSTコメントは strip transfer 検証と Full-Diagonal の部分コンパイルであり、新しい真の r>=3 の確認ではない。

参照： https://github.com/blueprint202609/langton-ant-19/tree/main/multi-spirals/odd-layer-obstruction
https://github.com/nasqret/langton/issues/1#issuecomment-8219048194

## 普遍的な8周期性

PeriodEight.ja.md と verify_period8.py：6ターンの同一終点経路差67個で導いた厳密な整数恒等式。任意の偶数 stride に対する加法的保存則は gcd(s,8) に圧縮可能という数学的証明、候補数の閉形式と限界。非加法的障害へ進む根拠となる。

## 読取り結合グラフ

ReadCoupling.lean と CouplingCharge.lean：分解不能性と読取り結合グラフ連結性の同値、および stride=4 の単独位相・2位相の相殺制約。ReadCoupling.ja.md に任意層数の無残留ケースでの最小辺数とサイクル構造を記録。

## 未解決

非単純な複数位相・角の交換・非分解の stride=4k 壁・任意の拡張率、および有限初期盤面からの実際の r>=3 の構成または大域的不可能性。
