import LangtonAnt.Thm2.Merge
import LangtonAnt.Marks.S28
import LangtonAnt.Design.Theorem4
import LangtonAnt.PropA.Theorem
/-!
# 主張の一覧: 9種類の部品でできた渦 (定理3、4、5)

定理1と2は `reverse-orbit/LangtonAnt/Overview.lean` にある。
名前の `propositionA` は `CLASSIFICATION.ja.md` の定理5、`propositionB` は定理4の「永久の渦なら条件2と3が成り立つ」の向きである。

このファイルには、証明した主張だけを並べる。証明はすべてほかのファイルにあり、ここではその名前を引くだけである。
確かめる人は、ここの主張と、次の定義だけを読めばよい。

* `Defs.lean`: アリの規則 `step`、黒の個数 `HasBlack`
* `Spiral/Growth.lean` の `GrowsLike`: `lim B(t)/√t = g/16` を整数だけで書いたもの
* `Spiral/Parts.lean`: 壁 `V` と9種類の部品の表
* `Spiral/Defs.lean`: 渦 `Spiral`、条件2 `Closes`、条件3 `Ordered`
* `Spiral/Walk.lean`: 向きと位置の計算 `Pt.mul`, `Pt.add`, `walk`, `disp`, `rotn`
* `Design/Ring.lean` の `place`, `outw`、`Design/Exists.lean` の `lapWord`(設計した1周目の図)
* `PropA/Theorem.lean` の `FollowsTo`, `Within`(決まった周数だけ続くこと、環の内側にあること)

`true` は黒と左、`false` は白と右を表す。
-/
set_option maxRecDepth 1000000
namespace Langton.Overview
open Langton

/-- 並べ方が違っても、同じマスの一覧は同じ盤面である。 -/
theorem startOf_perm {l l' : List (Int × Int)} (h : l.Perm l') : startOf l = startOf l' := by
  unfold startOf; congr 1; funext a c
  apply Bool.eq_iff_iff.2
  rw [List.contains_iff_mem, List.contains_iff_mem]; exact h.mem_iff

/-- 19マスの盤面 a (`Langton19.lean` の盤面) -/
def board19a : List (Int × Int) :=
  [(0, 6), (1, -2), (1, 1), (1, 2), (1, 5), (1, 7), (2, -5), (5, 6), (5, 13), (6, -2), (6, 10), (6, 13), (7, 0), (7, 12), (8, 0), (8, 11), (9, 1), (10, 2), (10, 3)]

/-- 19マスの盤面 e -/
def board19b : List (Int × Int) :=
  [(-1, 2), (0, 6), (1, -2), (1, 1), (1, 5), (1, 7), (2, -5), (4, 10), (5, 6), (5, 13), (6, -2), (6, 13), (7, 0), (7, 12), (8, 0), (8, 11), (9, 1), (10, 2), (10, 3)]

/-! ## 成長率 -/

/-- 19a, 19b, Cai の12マス, 28マスの極限は 31/2, 31/2, 27/2, 25/2(`g/16` の `g` は 248, 248, 216, 200)。 -/
theorem growth_values : GrowsLike 248 (startOf board19a) ∧ GrowsLike 248 (startOf board19b) ∧ GrowsLike 216 (startOf S12.board) ∧
    GrowsLike 200 (startOf S28.board) := by
  have e1 : startOf board19a = startOf Thm2.boardA := startOf_perm (by decide +kernel)
  have e2 : startOf board19b = startOf Thm2.boardB := startOf_perm (by decide +kernel)
  rw [e1, e2]; exact ⟨S19a.growth, S19b.growth, S12.growth, S28.growth⟩

/-- 19マスの渦と Cai の12マスの渦は、時刻をどうずらしても、同じ末尾をもたない。 -/
theorem different_tails : ¬ ∃ p p', ∀ t, turnAt (startOf board19a) (p + t) = turnAt (startOf S12.board) (p' + t) := by
  have e1 : startOf board19a = startOf Thm2.boardA := startOf_perm (by decide +kernel)
  rw [e1]; exact Thm2.no_common_tail

/-! ## 定理3 -/

/-- 角 `α` と継ぎ目 `J`, `N` だけの渦(辺 `i` に `J` が `Jᵢ` 個、`N` が `Kᵢ` 個)では、閉じる条件の2式が成り立ち、`K` は偶数で、
極限は `(15 + 3K)/2 + J`(必ず半整数)である。 -/
theorem theorem3 {s : State} (hs : Unit4 (hdg s)) {k0 : Nat} (hk : HasBlack k0 s) {l0 l1 l2 l3 : List Bool}
    (h : Spiral s (ringJN l0 l1 l2 l3)) :
    (2 * (nJ l0 + nJ l2) + (nK l0 - nK l2) + (nK l3 - nK l1)) % 4 = 2 ∧
    (2 * (nJ l1 + nJ l3) + (nK l1 - nK l3) + (nK l0 - nK l2)) % 4 = 2 ∧
    (nK l0 + nK l1 + nK l2 + nK l3) % 2 = 0 ∧
    ∃ g : Nat, (g : Int) = 120 + 24 * (nK l0 + nK l1 + nK l2 + nK l3) + 16 * (nJ l0 + nJ l1 + nJ l2 + nJ l3) ∧
      GrowsLike g s ∧ ∃ n : Nat, g = 16 * n + 8 := Langton.theorem3 hs hk h

/-- 9種類の部品のどの環でも、2周の増分は部品ごとの増分の和 `ringGain P` で、極限はその 1/16 である。 -/
theorem growth_formula {s : State} (hs : Unit4 (hdg s)) {P : List Part} (h : Spiral s P) {k0 : Nat} (hk : HasBlack k0 s) :
    GrowsLike (ringGain P).toNat s := growth_of_spiral hs h hk

/-! ## 定理4 -/

/-- (設計則) 部品 `P`、1周目に使う語 `f`、1周目の壁の長さ `b` で設計した環が、順序の条件を満たし、1周でちょうど閉じ
(次の周の始点が外へ2、壁に沿って `sh`)、壁がどこも9ブロック以上で、向かい合う辺が24マスより離れていれば、設計どおりに
歩き始めて永久に回り続ける有限個の黒の盤面がある。
**注意**: 向かい合う辺が離れているという条件がないと、辺どうしが交わる設計が残る。 -/
theorem theorem4_design {P : List Part} {f : Nat → Bool} {b : Nat → Int} (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hO : Ordered P)
    (hb : ∀ i, i < P.length → 9 ≤ b i) (hcl : (Design.place P f b P.length).1 = ⟨2, (nth P 0).sh (f 0)⟩)
    (hap : ∀ i j, i < P.length → j < P.length → (Design.place P f b j).2 = (Design.place P f b i).2.mul ⟨-1, 0⟩ →
      24 < Design.outw P f b i + Design.outw P f b j) :
    ∃ s, Unit4 (hdg s) ∧ (∃ k, HasBlack k s) ∧ Spiral s P ∧
      Design.vs 3 ++ turns s 0 (Design.lapWord P f b (P.length - 1)).length = Design.lapWord P f b (P.length - 1) ++ Design.vs 3 :=
  Design.design_spiral hP h4 hO hb hcl hap

/-- (存在) 角が4つの部品の環 `P` について、`P` の渦に入る有限個の黒の盤面があることと、`P` が条件2・3を満たすことは同値である。 -/
theorem theorem4_rings {P : List Part} (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) :
    (∃ s, Unit4 (hdg s) ∧ (∃ k, HasBlack k s) ∧ Spiral s P) ↔ Closes P ∧ Ordered P := ring_iff hP h4

/-- (値の全体) 角 `α` と継ぎ目 `J`, `N` の渦の極限 `g/16` として現れるのは、19/2, 21/2, 23/2, … のすべて、かつそれだけである。 -/
theorem theorem4_values (g : Nat) :
    (∃ s, Unit4 (hdg s) ∧ (∃ k, HasBlack k s) ∧ (∃ l0 l1 l2 l3, Spiral s (ringJN l0 l1 l2 l3)) ∧ GrowsLike g s) ↔
      ∃ m : Nat, g = 8 * (19 + 2 * m) := limit_values g

/-! ## 部品と環 -/

/-- (部品は無限に長い壁のあいだで繰り返せる) 9種類のどの部品 `d` のどちらの語 `f` でも、壁4ブロック手前に立つアリのまわりが
`d.pre f`(部品の跡と、無限に長い壁の跡)なら、アリは「壁4つ、部品の語、壁3つ」を歩き、そのあとの盤面は、もう一方の語のための跡 `d.A (!f)` を
外へ2、壁に沿って `sh f` ずらしたものになる。`f` と `!f` の両方について成り立つので、何周でも繰り返せる。 -/
theorem parts_repeat {d : Design.PD} (hd : d ∈ Design.pds) (f : Bool) {t : State} (hp : Design.At t 0 (-16) 1 0)
    (hU : ∀ a c, d.Loc f a c → t.black a c = d.pre f a c) :
    turns t 0 (d.pass f).length = d.pass f ∧
    (∀ a c, d.Loc f a c → d.along f a c ≤ 10 → d.Reg (!f) (a - 2) (c - d.p.sh f) →
        (run (d.pass f).length t).black a c = d.A (!f) (a - 2) (c - d.p.sh f)) :=
  ⟨(Design.partL hd f hp hU).1, fun a c h => ((Design.partL hd f hp hU).2.2.2 a c h).1⟩

/-- `pds` は、表の9つの部品に変位と盤面のデータを付けたものである。 -/
theorem parts_all : Design.pds.map (·.p) = table := rfl

/-- **命題A**(周の数を `L ≥ 24` として一般化した形): 表の部品だけの環 `P`(角が4つ、条件3を満たす)が、時刻 `t 0` から `L` 周、
表のとおりに続き、向かい合う辺がはじめに交わっておらず、時刻 `t 0` に黒いマスがどれも `L - 10` 周目の環の内側にあれば、渦は永久に続く。
周は1から数える。`k` 周目は、時刻 `t ((k-1) * P.length)` から `t (k * P.length)` までである。 -/
theorem propositionA {s : State} (hs : Unit4 (hdg s)) {P : List Part} (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hO : Ordered P)
    {t len : Nat → Nat} {f : Nat → Bool} {L : Nat} (hL : 24 ≤ L) (h : FollowsTo (L * P.length) s P t len f)
    (hap : ∀ i j, i < P.length → j < P.length → dir s P t f j = (dir s P t f i).mul ⟨-1, 0⟩ →
      0 ≤ ((dir s P t f i).conj.mul ((org s P t f i).sub (org s P t f j))).x)
    (hin : ∀ z, Design.bl (run (t 0) s) z = true → Within s (t ((L - 11) * P.length)) (t ((L - 10) * P.length)) z) : Spiral s P :=
  Langton.propositionA hs hP h4 hO hL h hap hin

/-- `L = 27` の場合。黒いマスの条件は「17周目の環の内側」である。 -/
theorem propositionA_lap17 {s : State} (hs : Unit4 (hdg s)) {P : List Part} (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hO : Ordered P)
    {t len : Nat → Nat} {f : Nat → Bool} (h : FollowsTo (27 * P.length) s P t len f)
    (hap : ∀ i j, i < P.length → j < P.length → dir s P t f j = (dir s P t f i).mul ⟨-1, 0⟩ →
      0 ≤ ((dir s P t f i).conj.mul ((org s P t f i).sub (org s P t f j))).x)
    (hin : ∀ z, Design.bl (run (t 0) s) z = true → Within s (t (16 * P.length)) (t (17 * P.length)) z) : Spiral s P :=
  propositionA hs hP h4 hO (L := 27) (by decide) h hap hin

/-- `L = 24` の場合。続く周の数を24に減らすと、黒いマスの条件は「14周目の環の内側」になる。 -/
theorem propositionA_lap14 {s : State} (hs : Unit4 (hdg s)) {P : List Part} (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hO : Ordered P)
    {t len : Nat → Nat} {f : Nat → Bool} (h : FollowsTo (24 * P.length) s P t len f)
    (hap : ∀ i j, i < P.length → j < P.length → dir s P t f j = (dir s P t f i).mul ⟨-1, 0⟩ →
      0 ≤ ((dir s P t f i).conj.mul ((org s P t f i).sub (org s P t f j))).x)
    (hin : ∀ z, Design.bl (run (t 0) s) z = true → Within s (t (13 * P.length)) (t (14 * P.length)) z) : Spiral s P :=
  propositionA hs hP h4 hO (L := 24) (by decide) h hap hin

/-- **命題B**: 表の部品だけの渦が永久に続くなら、条件2(余り)と条件3(順序)が成り立つ。 -/
theorem propositionB {s : State} (hs : Unit4 (hdg s)) {P : List Part} (h : Spiral s P) : Closes P ∧ Ordered P :=
  Langton.propositionB hs h

/-- **対称な渦はない**: 向かい合う辺の部品が同じ渦はない。 -/
theorem no_symmetric_spiral {s : State} (hs : Unit4 (hdg s)) {A : List Part} (h : Spiral s (A ++ A)) : False :=
  Langton.no_symmetric_spiral hs h

/-- 2周あたりの黒の増加と速さは、表のとおりである。 -/
theorem table_values : table.map Part.gain = [30, 46, 46, 46, 16, 16, 24, 32, 24] ∧ table.map Part.speed = [1, 1, 1, 1, -1, 0, 1, 1, 1] :=
  ⟨gains, speeds⟩

end Langton.Overview

#print axioms Langton.Overview.growth_values
#print axioms Langton.Overview.different_tails
#print axioms Langton.Overview.theorem3
#print axioms Langton.Overview.growth_formula
#print axioms Langton.Overview.theorem4_design
#print axioms Langton.Overview.theorem4_rings
#print axioms Langton.Overview.theorem4_values
#print axioms Langton.Overview.parts_repeat
#print axioms Langton.Overview.propositionA
#print axioms Langton.Overview.propositionA_lap17
#print axioms Langton.Overview.propositionA_lap14
#print axioms Langton.Overview.propositionB
#print axioms Langton.Overview.no_symmetric_spiral
#print axioms Langton.Overview.table_values
