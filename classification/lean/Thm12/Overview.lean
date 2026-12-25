import Thm12.Example
/-!
# 証明した主張の一覧

確かめる人は、このファイルと、定義を書いた `Statement.lean`、`Basic.lean` の先頭 (`State`, `step`, `at_`, `dist`, `R`, `p`, `d`, `b`) を読めばよい。
`true` は黒と左、`false` は白と右を表す。
-/
namespace Thm12.Overview
open Thm12

/-- **定理12。** `s` はどんな初期配置でもよい (黒が無限個でもよい)。`L` は、ある歩から先の曲がり方を、周ごとに `M` 個の部分
`u_i(k) W_i^{a_i(k)}` に分ける分け方。`long i` は、種類 `i` の壁が残るかどうか。仮定1〜6は `Hyp` に書いてある。
壁が1本も残らなければハイウェイ型になり、1本でも残れば `R(t)/√t` は正の数に収束する。 -/
theorem theorem12 {s : State} (hs : Unit4 s) {M : Nat} (hM : 0 < M) (L : Laps s M) (long : Nat → Bool) (H : Hyp L long) :
    ((∀ i, i < M → long i = false) → HighwayType s) ∧ ((∃ i, i < M ∧ long i = true) → SqrtLimit s) :=
  Thm12.theorem12 hs hM L long H

/-- 付録D.1: もとの番号で同じか隣の種類なら、有界な壁を角に含めた後の番号でも、同じか隣の種類である。 -/
theorem near_absorb {M n n' : Nat} (long : Nat → Bool) (h : Laps.Near M n n') :
    Laps.Near (blk long M M) (blk long M n) (blk long M n') := Laps.near_absorb long h

/-- 軌道は有界でない (Bunimovich と Troubetzkoy)。外から借りずに証明した。 -/
theorem unbounded {s : State} (hs : Unit4 s) (B : Nat) : ∃ t, B < dist s t := Thm12.unbounded hs B

/-- 定理12の仮定は空ではない。黒が有限個で、6つの仮定をすべて満たし、4本の壁が全部残る盤面がある。 -/
theorem hyp_satisfiable : ∃ s : State, (∃ l : List (Int × Int), ∀ a c, s.black a c = true ↔ (a, c) ∈ l) ∧ Unit4 s ∧
    ∃ L : Laps s 4, Hyp L (fun _ => true) := by
  obtain ⟨s, ⟨_, l, _, _, hl⟩, h2, h3⟩ := Thm12.hyp_satisfiable
  exact ⟨toS s, ⟨l, hl⟩, h2, h3⟩

/-- 適用例: 角だけの部品4つの渦 (`LangtonAnt/Spiral/Defs.lean` の `Spiral`) では、`R(t)/√t` は正の数に収束する。 -/
theorem spiral_sqrt {s : Langton.State} {P : List Langton.Part} (hS : Langton.Spiral s P) (hl : P.length = 4)
    (hs : Unit4 (toS s)) (hk : ∃ k, Langton.HasBlack k s) : SqrtLimit (toS s) := Thm12.spiral_sqrt hS hl hs hk

end Thm12.Overview
#print axioms Thm12.Overview.theorem12
#print axioms Thm12.Overview.near_absorb
#print axioms Thm12.Overview.unbounded
#print axioms Thm12.Overview.hyp_satisfiable
#print axioms Thm12.Overview.spiral_sqrt
