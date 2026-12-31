import Lean
import FamilyCount
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def choiceGroups : List (List Pt) := [[(-23,47),(-23,45)],[(-45,31),(-45,29)],[(-54,5),(-52,5)],[(-51,-9),(-51,-8),(-50,-7),(-49,-9),(-49,-8)],[(-54,-19),(-52,-19)],[(-46,-45),(-44,-45)],[(-3,-57),(-3,-55)],[(1,-57),(1,-55)],[(29,-14),(27,-14)],[(-35,-54),(-33,-54)],[(-18,-55),(-18,-54),(-17,-54)],[(-49,-32),(-51,-29),(-49,-34),(-49,-31)],[(16,-48),(17,-49),(17,-47),(18,-47),(19,-47),(19,-46),(19,-44),(20,-46)],[(-48,56),(-46,55)],[(42,-60),(43,-58)]]

theorem pairwise_concat_cut {A B : List Pt} {k:Int}
  (ha : A.Pairwise (fun a b=>key a<key b))
  (hb : B.Pairwise (fun a b=>key a<key b))
  (hA : ∀ a∈A,key a<k) (hB : ∀ b∈B,k≤key b) :
  (A++B).Pairwise (fun a b=>key a<key b) :=
  List.pairwise_append.mpr ⟨ha,hb,fun a h b i=>Int.lt_of_lt_of_le (hA a h) (hB b i)⟩
theorem all_lower (A:List Pt) (k:Int) (h:A.all (fun a=>decide (k≤key a))=true) :
  ∀ a∈A,k≤key a := fun a ha=>of_decide_eq_true (List.all_eq_true.mp h a ha)
theorem all_upper (A:List Pt) (k:Int) (h:A.all (fun a=>decide (key a<k))=true) :
  ∀ a∈A,key a<k := fun a ha=>of_decide_eq_true (List.all_eq_true.mp h a ha)
theorem lower_append {A B:List Pt} {k:Int} (ha:∀ a∈A,k≤key a) (hb:∀ a∈B,k≤key a) :
  ∀ a∈A++B,k≤key a := by
  intro a h
  rcases List.mem_append.mp h with h|h
  · exact ha a h
  · exact hb a h
theorem lower_weaken {A:List Pt} {k l:Int} (h : k≤l) (ha:∀ a∈A,l≤key a) :
  ∀ a∈A,k≤key a := fun a x=>Int.le_trans h (ha a x)
theorem pairwise_key_nodup (A:List Pt) (h:A.Pairwise (fun a b=>key a<key b)) : A.Nodup := by
  exact h.imp (fun hlt e=>by subst_vars;omega)
def fixedPart0 : List Pt := [(-68,-55),(-68,-54),(-68,-51),(-68,-50),(-67,-60),(-67,-59),(-67,-56),(-67,-53),(-67,-52),(-67,-51),(-67,-50),(-67,-49),(-66,-65),(-66,-64),(-66,-61),(-66,-58),(-66,-55),(-66,-51),(-66,-50),(-66,-48),(-65,-66),(-65,-63),(-65,-60),(-65,-56),(-65,-52),(-65,-50),(-65,-48),(-65,-47),(-64,-67),(-64,-66),(-64,-65),(-64,-61),(-64,-57),(-64,-56),(-64,-53),(-64,-52),(-64,-50),(-64,-48),(-64,-46),(-64,65),(-64,66),(-63,-67),(-63,-65),(-63,-64),(-63,-63),(-63,-62),(-63,-61),(-63,-58)]
theorem fixedPart0_len : fixedPart0.length = 48 := by decide +kernel
theorem fixedPart0_pairwise : fixedPart0.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart0_lo : ∀ a∈fixedPart0,(-34871:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart0_hi : ∀ a∈fixedPart0,key a<(-32310:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart0_disjoint : disjoint (choiceGroups.flatMap id) fixedPart0 := disjointB_ok (by decide +kernel)
def fixedPart1 : List Pt := [(-63,-54),(-63,-50),(-63,-46),(-63,-45),(-63,66),(-63,67),(-62,-55),(-62,-54),(-62,-51),(-62,-50),(-62,-49),(-62,-46),(-62,-44),(-62,63),(-62,65),(-62,66),(-62,68),(-61,-65),(-61,-64),(-61,-63),(-61,-62),(-61,-61),(-61,-60),(-61,-56),(-61,-52),(-61,-49),(-61,-44),(-61,-43),(-61,42),(-61,62),(-61,63),(-61,65),(-61,68),(-60,-64),(-60,-61),(-60,-60),(-60,-58),(-60,-53),(-60,-52),(-60,-49),(-60,-48),(-60,-46),(-60,-44),(-60,-42),(-60,-39),(-60,-38),(-60,-35),(-60,-34)]
theorem fixedPart1_len : fixedPart1.length = 48 := by decide +kernel
theorem fixedPart1_pairwise : fixedPart1.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart1_lo : ∀ a∈fixedPart1,(-32310:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart1_hi : ∀ a∈fixedPart1,key a<(-30751:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart1_disjoint : disjoint (choiceGroups.flatMap id) fixedPart1 := disjointB_ok (by decide +kernel)
def fixedPart2 : List Pt := [(-60,-31),(-60,-30),(-60,-27),(-60,-26),(-60,-23),(-60,-22),(-60,-19),(-60,-18),(-60,-15),(-60,-14),(-60,-11),(-60,-10),(-60,-7),(-60,-6),(-60,-3),(-60,-2),(-60,1),(-60,2),(-60,5),(-60,6),(-60,9),(-60,10),(-60,13),(-60,14),(-60,17),(-60,18),(-60,21),(-60,22),(-60,25),(-60,26),(-60,29),(-60,30),(-60,33),(-60,34),(-60,37),(-60,38),(-60,41),(-60,42),(-60,45),(-60,46),(-60,49),(-60,50),(-60,53),(-60,54),(-60,57),(-60,58),(-60,63),(-60,65)]
theorem fixedPart2_len : fixedPart2.length = 48 := by decide +kernel
theorem fixedPart2_pairwise : fixedPart2.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart2_lo : ∀ a∈fixedPart2,(-30751:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart2_hi : ∀ a∈fixedPart2,key a<(-30653:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart2_disjoint : disjoint (choiceGroups.flatMap id) fixedPart2 := disjointB_ok (by decide +kernel)
def fixedPart3 : List Pt := [(-60,67),(-59,-57),(-59,-54),(-59,-50),(-59,-48),(-59,-47),(-59,-42),(-59,-41),(-59,-40),(-59,-38),(-59,-37),(-59,-36),(-59,-35),(-59,-34),(-59,-33),(-59,-32),(-59,-31),(-59,-30),(-59,-29),(-59,-28),(-59,-27),(-59,-26),(-59,-25),(-59,-24),(-59,-23),(-59,-22),(-59,-21),(-59,-20),(-59,-19),(-59,-18),(-59,-17),(-59,-16),(-59,-15),(-59,-14),(-59,-13),(-59,-12),(-59,-11),(-59,-10),(-59,-9),(-59,-8),(-59,-7),(-59,-6),(-59,-5),(-59,-4),(-59,-3),(-59,-2),(-59,-1),(-59,0)]
theorem fixedPart3_len : fixedPart3.length = 48 := by decide +kernel
theorem fixedPart3_pairwise : fixedPart3.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart3_lo : ∀ a∈fixedPart3,(-30653:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart3_hi : ∀ a∈fixedPart3,key a<(-30207:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart3_disjoint : disjoint (choiceGroups.flatMap id) fixedPart3 := disjointB_ok (by decide +kernel)
def fixedPart4 : List Pt := [(-59,1),(-59,2),(-59,3),(-59,4),(-59,5),(-59,6),(-59,7),(-59,8),(-59,9),(-59,10),(-59,11),(-59,12),(-59,13),(-59,14),(-59,15),(-59,16),(-59,17),(-59,18),(-59,19),(-59,20),(-59,21),(-59,22),(-59,23),(-59,24),(-59,25),(-59,26),(-59,27),(-59,28),(-59,29),(-59,30),(-59,31),(-59,32),(-59,33),(-59,34),(-59,35),(-59,36),(-59,37),(-59,38),(-59,39),(-59,40),(-59,44),(-59,46),(-59,47),(-59,48),(-59,49),(-59,50),(-59,51),(-59,52)]
theorem fixedPart4_len : fixedPart4.length = 48 := by decide +kernel
theorem fixedPart4_pairwise : fixedPart4.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart4_lo : ∀ a∈fixedPart4,(-30207:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart4_hi : ∀ a∈fixedPart4,key a<(-30155:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart4_disjoint : disjoint (choiceGroups.flatMap id) fixedPart4 := disjointB_ok (by decide +kernel)
def fixedPart5 : List Pt := [(-59,53),(-59,54),(-59,55),(-59,56),(-59,57),(-59,58),(-59,59),(-59,60),(-59,63),(-59,65),(-58,-62),(-58,-51),(-58,-50),(-58,-48),(-58,-46),(-58,-42),(-58,-41),(-58,-40),(-58,-39),(-58,-38),(-58,-35),(-58,-34),(-58,-31),(-58,-30),(-58,-27),(-58,-26),(-58,-23),(-58,-22),(-58,-19),(-58,-18),(-58,-15),(-58,-14),(-58,-11),(-58,-10),(-58,-7),(-58,-6),(-58,-3),(-58,-2),(-58,1),(-58,2),(-58,5),(-58,6),(-58,9),(-58,10),(-58,13),(-58,14),(-58,17),(-58,18)]
theorem fixedPart5_len : fixedPart5.length = 48 := by decide +kernel
theorem fixedPart5_pairwise : fixedPart5.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart5_lo : ∀ a∈fixedPart5,(-30155:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart5_hi : ∀ a∈fixedPart5,key a<(-29675:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart5_disjoint : disjoint (choiceGroups.flatMap id) fixedPart5 := disjointB_ok (by decide +kernel)
def fixedPart6 : List Pt := [(-58,21),(-58,22),(-58,25),(-58,26),(-58,29),(-58,30),(-58,33),(-58,34),(-58,37),(-58,41),(-58,49),(-58,50),(-58,53),(-58,54),(-58,57),(-58,58),(-58,62),(-58,63),(-58,65),(-58,66),(-58,68),(-57,-62),(-57,-52),(-57,-45),(-57,-41),(-57,27),(-57,62),(-57,63),(-57,67),(-57,69),(-56,-63),(-56,-62),(-56,-61),(-56,-49),(-56,-48),(-56,-47),(-56,-42),(-56,-19),(-56,-15),(-56,5),(-56,17),(-56,21),(-56,27),(-56,28),(-56,69),(-55,-63),(-55,-62),(-55,-61)]
theorem fixedPart6_len : fixedPart6.length = 48 := by decide +kernel
theorem fixedPart6_pairwise : fixedPart6.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart6_lo : ∀ a∈fixedPart6,(-29675:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart6_hi : ∀ a∈fixedPart6,key a<(-28214:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart6_disjoint : disjoint (choiceGroups.flatMap id) fixedPart6 := disjointB_ok (by decide +kernel)
def fixedPart7 : List Pt := [(-55,-54),(-55,-50),(-55,-47),(-55,-45),(-55,-42),(-55,27),(-55,62),(-55,65),(-55,68),(-54,-62),(-54,-47),(-54,-46),(-54,-36),(-54,0),(-54,13),(-54,23),(-54,24),(-54,61),(-54,66),(-53,-62),(-53,-48),(-53,-42),(-53,-40),(-53,-30),(-53,-26),(-53,-25),(-53,-22),(-53,-18),(-53,-10),(-53,-6),(-53,-5),(-53,-1),(-53,2),(-53,6),(-53,11),(-53,14),(-53,24),(-53,26),(-53,28),(-53,63),(-53,66),(-53,67),(-53,69),(-52,-63),(-52,-62),(-52,-61),(-52,-43),(-52,-37)]
theorem fixedPart7_len : fixedPart7.length = 48 := by decide +kernel
theorem fixedPart7_pairwise : fixedPart7.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart7_lo : ∀ a∈fixedPart7,(-28214:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart7_hi : ∀ a∈fixedPart7,key a<(-26658:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart7_disjoint : disjoint (choiceGroups.flatMap id) fixedPart7 := disjointB_ok (by decide +kernel)
def fixedPart8 : List Pt := [(-52,-34),(-52,-31),(-52,-27),(-52,-24),(-52,-23),(-52,-13),(-52,-12),(-52,-7),(-52,-2),(-52,1),(-52,20),(-52,23),(-52,29),(-52,64),(-52,68),(-52,70),(-51,-63),(-51,-62),(-51,-61),(-51,-47),(-51,-42),(-51,-36),(-51,-35),(-51,10),(-51,57),(-51,61),(-51,64),(-51,65),(-51,70),(-50,-66),(-50,-62),(-50,-40),(-50,12),(-50,29),(-50,30),(-50,62),(-50,66),(-50,69),(-49,-46),(-49,-39),(-49,30),(-49,53),(-49,55),(-49,59),(-49,62),(-49,63),(-49,66),(-49,67)]
theorem fixedPart8_len : fixedPart8.length = 48 := by decide +kernel
theorem fixedPart8_pairwise : fixedPart8.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart8_lo : ∀ a∈fixedPart8,(-26658:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart8_hi : ∀ a∈fixedPart8,key a<(-25019:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart8_disjoint : disjoint (choiceGroups.flatMap id) fixedPart8 := disjointB_ok (by decide +kernel)
def fixedPart9 : List Pt := [(-49,69),(-48,-47),(-48,-39),(-48,51),(-48,60),(-48,64),(-48,68),(-48,69),(-48,70),(-47,-63),(-47,-48),(-47,-39),(-47,41),(-47,51),(-47,57),(-47,60),(-47,61),(-47,64),(-47,65),(-47,66),(-47,67),(-47,68),(-47,69),(-47,70),(-46,-62),(-46,32),(-46,41),(-46,42),(-46,58),(-46,62),(-46,63),(-46,64),(-46,69),(-45,-62),(-45,-52),(-45,-49),(-45,-44),(-45,41),(-45,49),(-45,55),(-45,58),(-45,60),(-45,61),(-45,62),(-45,66),(-45,67),(-45,68),(-44,-63)]
theorem fixedPart9_len : fixedPart9.length = 48 := by decide +kernel
theorem fixedPart9_pairwise : fixedPart9.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart9_lo : ∀ a∈fixedPart9,(-25019:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart9_hi : ∀ a∈fixedPart9,key a<(-22590:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart9_disjoint : disjoint (choiceGroups.flatMap id) fixedPart9 := disjointB_ok (by decide +kernel)
def fixedPart10 : List Pt := [(-44,-62),(-44,-53),(-44,-47),(-44,37),(-44,38),(-44,47),(-44,56),(-44,57),(-44,58),(-44,61),(-44,67),(-43,-63),(-43,-62),(-43,-61),(-43,-54),(-43,-52),(-43,32),(-43,40),(-43,41),(-43,42),(-43,44),(-43,47),(-43,56),(-43,60),(-43,62),(-43,64),(-43,65),(-43,66),(-42,-62),(-42,-52),(-42,35),(-42,43),(-42,48),(-42,57),(-42,59),(-42,65),(-41,-62),(-41,45),(-41,53),(-41,62),(-41,63),(-41,64),(-40,-63),(-40,-62),(-40,-61),(-40,42),(-40,46),(-40,63)]
theorem fixedPart10_len : fixedPart10.length = 48 := by decide +kernel
theorem fixedPart10_pairwise : fixedPart10.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart10_lo : ∀ a∈fixedPart10,(-22590:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart10_hi : ∀ a∈fixedPart10,key a<(-20031:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart10_disjoint : disjoint (choiceGroups.flatMap id) fixedPart10 := disjointB_ok (by decide +kernel)
def fixedPart11 : List Pt := [(-39,-63),(-39,-62),(-39,-61),(-39,-51),(-39,58),(-39,60),(-39,61),(-39,62),(-38,-62),(-38,52),(-38,59),(-38,60),(-38,61),(-37,-62),(-37,-54),(-37,-53),(-37,51),(-37,55),(-37,58),(-37,60),(-37,61),(-36,-63),(-36,-62),(-36,-61),(-36,43),(-36,50),(-36,51),(-36,60),(-36,62),(-35,-63),(-35,-62),(-35,-61),(-35,-58),(-35,-57),(-35,42),(-35,47),(-35,49),(-35,60),(-35,61),(-35,62),(-34,-62),(-34,-59),(-34,48),(-34,61),(-33,-62),(-33,-60),(-33,-59),(-33,-58)]
theorem fixedPart11_len : fixedPart11.length = 48 := by decide +kernel
theorem fixedPart11_pairwise : fixedPart11.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart11_lo : ∀ a∈fixedPart11,(-20031:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart11_hi : ∀ a∈fixedPart11,key a<(-16851:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart11_disjoint : disjoint (choiceGroups.flatMap id) fixedPart11 := disjointB_ok (by decide +kernel)
def fixedPart12 : List Pt := [(-33,45),(-33,47),(-33,48),(-33,49),(-33,51),(-33,61),(-32,-63),(-32,-62),(-32,-61),(-32,-58),(-32,-56),(-32,-55),(-32,46),(-32,60),(-32,61),(-32,62),(-31,-63),(-31,-62),(-31,-61),(-31,47),(-31,60),(-31,61),(-31,62),(-30,-62),(-30,-57),(-30,45),(-30,48),(-30,50),(-30,61),(-29,-62),(-29,-55),(-29,50),(-29,51),(-29,52),(-29,61),(-28,-63),(-28,-62),(-28,-61),(-28,-56),(-28,49),(-28,60),(-28,61),(-28,62),(-27,-63),(-27,-62),(-27,-61),(-27,-59),(-27,-55)]
theorem fixedPart12_len : fixedPart12.length = 48 := by decide +kernel
theorem fixedPart12_pairwise : fixedPart12.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart12_lo : ∀ a∈fixedPart12,(-16851:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart12_hi : ∀ a∈fixedPart12,key a<(-13771:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart12_disjoint : disjoint (choiceGroups.flatMap id) fixedPart12 := disjointB_ok (by decide +kernel)
def fixedPart13 : List Pt := [(-27,53),(-27,55),(-27,60),(-27,61),(-27,62),(-26,-62),(-26,53),(-26,54),(-26,55),(-26,61),(-25,-62),(-25,51),(-25,54),(-25,61),(-24,-63),(-24,-62),(-24,-61),(-24,-56),(-24,33),(-24,43),(-24,49),(-24,52),(-24,53),(-24,60),(-24,61),(-24,62),(-23,-63),(-23,-62),(-23,-61),(-23,-59),(-23,-57),(-23,29),(-23,48),(-23,60),(-23,61),(-23,62),(-22,-62),(-22,30),(-22,39),(-22,43),(-22,61),(-21,-62),(-21,37),(-21,38),(-21,61),(-20,-63),(-20,-62),(-20,-61)]
theorem fixedPart13_len : fixedPart13.length = 48 := by decide +kernel
theorem fixedPart13_pairwise : fixedPart13.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart13_lo : ∀ a∈fixedPart13,(-13771:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart13_hi : ∀ a∈fixedPart13,key a<(-10296:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart13_disjoint : disjoint (choiceGroups.flatMap id) fixedPart13 := disjointB_ok (by decide +kernel)
def fixedPart14 : List Pt := [(-20,-56),(-20,34),(-20,60),(-20,61),(-20,62),(-19,-63),(-19,-62),(-19,-61),(-19,-55),(-19,27),(-19,60),(-19,61),(-19,62),(-18,-62),(-18,27),(-18,61),(-17,-62),(-17,-56),(-17,36),(-17,61),(-16,-63),(-16,-62),(-16,-61),(-16,-56),(-16,22),(-16,24),(-16,25),(-16,60),(-16,61),(-16,62),(-15,-63),(-15,-62),(-15,-61),(-15,-55),(-15,60),(-15,61),(-15,62),(-14,-62),(-14,41),(-14,61),(-13,-62),(-13,21),(-13,40),(-13,43),(-13,61),(-12,-63),(-12,-62),(-12,-61)]
theorem fixedPart14_len : fixedPart14.length = 48 := by decide +kernel
theorem fixedPart14_pairwise : fixedPart14.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart14_lo : ∀ a∈fixedPart14,(-10296:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart14_hi : ∀ a∈fixedPart14,key a<(-6200:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart14_disjoint : disjoint (choiceGroups.flatMap id) fixedPart14 := disjointB_ok (by decide +kernel)
def fixedPart15 : List Pt := [(-12,-56),(-12,15),(-12,35),(-12,43),(-12,60),(-12,61),(-12,62),(-11,-63),(-11,-62),(-11,-61),(-11,-55),(-11,17),(-11,20),(-11,23),(-11,32),(-11,34),(-11,61),(-11,62),(-10,-62),(-10,19),(-10,33),(-10,35),(-10,36),(-10,61),(-9,-62),(-9,11),(-9,16),(-9,24),(-9,27),(-9,36),(-9,44),(-9,61),(-8,-63),(-8,-62),(-8,-61),(-8,-56),(-8,12),(-8,17),(-8,22),(-8,23),(-8,33),(-8,62),(-7,-63),(-7,-62),(-7,-61),(-7,-57),(-7,14),(-7,21)]
theorem fixedPart15_len : fixedPart15.length = 48 := by decide +kernel
theorem fixedPart15_pairwise : fixedPart15.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart15_lo : ∀ a∈fixedPart15,(-6200:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart15_hi : ∀ a∈fixedPart15,key a<(-3561:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart15_disjoint : disjoint (choiceGroups.flatMap id) fixedPart15 := disjointB_ok (by decide +kernel)
def fixedPart16 : List Pt := [(-7,23),(-7,26),(-7,29),(-7,39),(-7,62),(-7,63),(-6,-62),(-6,-57),(-6,18),(-6,23),(-6,24),(-6,25),(-6,35),(-6,39),(-6,49),(-6,60),(-5,-62),(-5,2),(-5,9),(-5,10),(-5,14),(-5,17),(-5,21),(-5,28),(-5,40),(-5,48),(-5,61),(-4,-63),(-4,-62),(-4,-61),(-4,-56),(-4,0),(-4,1),(-4,5),(-4,13),(-4,14),(-4,15),(-4,16),(-4,17),(-4,18),(-4,22),(-4,24),(-4,26),(-4,27),(-4,37),(-4,43),(-4,51),(-4,60)]
theorem fixedPart16_len : fixedPart16.length = 48 := by decide +kernel
theorem fixedPart16_pairwise : fixedPart16.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart16_lo : ∀ a∈fixedPart16,(-3561:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart16_hi : ∀ a∈fixedPart16,key a<(-1986:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart16_disjoint : disjoint (choiceGroups.flatMap id) fixedPart16 := disjointB_ok (by decide +kernel)
def fixedPart17 : List Pt := [(-4,62),(-3,-63),(-3,-62),(-3,-61),(-3,-59),(-3,-1),(-3,5),(-3,6),(-3,8),(-3,9),(-3,10),(-3,12),(-3,16),(-3,17),(-3,18),(-3,23),(-3,24),(-3,26),(-3,30),(-3,38),(-3,50),(-3,53),(-3,60),(-3,61),(-3,62),(-2,-62),(-2,-1),(-2,0),(-2,3),(-2,6),(-2,7),(-2,10),(-2,11),(-2,14),(-2,15),(-2,18),(-2,20),(-2,22),(-2,24),(-2,25),(-2,28),(-2,29),(-2,36),(-2,39),(-2,43),(-2,47),(-2,61),(-1,-62)]
theorem fixedPart17_len : fixedPart17.length = 48 := by decide +kernel
theorem fixedPart17_pairwise : fixedPart17.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart17_lo : ∀ a∈fixedPart17,(-1986:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart17_hi : ∀ a∈fixedPart17,key a<(-515:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart17_disjoint : disjoint (choiceGroups.flatMap id) fixedPart17 := disjointB_ok (by decide +kernel)
def fixedPart18 : List Pt := [(-1,-3),(-1,-1),(-1,1),(-1,2),(-1,14),(-1,19),(-1,20),(-1,25),(-1,28),(-1,32),(-1,35),(-1,43),(-1,45),(-1,46),(-1,52),(-1,61),(0,-63),(0,-62),(0,-61),(0,-56),(0,-4),(0,-2),(0,20),(0,22),(0,25),(0,26),(0,27),(0,30),(0,31),(0,42),(0,44),(0,46),(0,49),(0,55),(0,57),(0,60),(0,61),(0,62),(1,-63),(1,-62),(1,-61),(1,-59),(1,-2),(1,21),(1,22),(1,26),(1,30),(1,34)]
theorem fixedPart18_len : fixedPart18.length = 48 := by decide +kernel
theorem fixedPart18_pairwise : fixedPart18.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart18_lo : ∀ a∈fixedPart18,(-515:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart18_hi : ∀ a∈fixedPart18,key a<(547:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart18_disjoint : disjoint (choiceGroups.flatMap id) fixedPart18 := disjointB_ok (by decide +kernel)
def fixedPart19 : List Pt := [(1,35),(1,43),(1,46),(1,47),(1,48),(1,61),(1,62),(2,-62),(2,-6),(2,-5),(2,-3),(2,22),(2,24),(2,26),(2,28),(2,29),(2,32),(2,33),(2,39),(2,42),(2,44),(2,51),(2,61),(3,-62),(3,-3),(3,23),(3,24),(3,26),(3,28),(3,32),(3,36),(3,37),(3,39),(3,43),(3,45),(3,47),(3,49),(3,50),(3,61),(4,-63),(4,-62),(4,-61),(4,-56),(4,-15),(4,-12),(4,-4),(4,-2),(4,24)]
theorem fixedPart19_len : fixedPart19.length = 48 := by decide +kernel
theorem fixedPart19_pairwise : fixedPart19.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart19_lo : ∀ a∈fixedPart19,(547:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart19_hi : ∀ a∈fixedPart19,key a<(2074:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart19_disjoint : disjoint (choiceGroups.flatMap id) fixedPart19 := disjointB_ok (by decide +kernel)
def fixedPart20 : List Pt := [(4,26),(4,27),(4,31),(4,34),(4,37),(4,40),(4,44),(4,45),(4,46),(4,47),(4,49),(4,53),(4,62),(5,-63),(5,-62),(5,-61),(5,-55),(5,-4),(5,-3),(5,-2),(5,25),(5,26),(5,27),(5,28),(5,29),(5,32),(5,35),(5,36),(5,41),(5,43),(5,44),(5,45),(5,47),(5,48),(5,51),(5,52),(5,57),(5,58),(5,59),(5,60),(5,61),(5,63),(6,-62),(6,-55),(6,-3),(6,26),(6,27),(6,30)]
theorem fixedPart20_len : fixedPart20.length = 48 := by decide +kernel
theorem fixedPart20_pairwise : fixedPart20.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart20_lo : ∀ a∈fixedPart20,(2074:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart20_hi : ∀ a∈fixedPart20,key a<(3103:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart20_disjoint : disjoint (choiceGroups.flatMap id) fixedPart20 := disjointB_ok (by decide +kernel)
def fixedPart21 : List Pt := [(6,31),(6,42),(6,43),(6,46),(6,48),(6,51),(6,55),(6,59),(6,60),(6,61),(6,62),(6,63),(6,64),(7,-62),(7,-56),(7,-11),(7,-3),(7,43),(7,45),(7,46),(7,48),(7,49),(7,50),(7,53),(7,54),(8,-63),(8,-62),(8,-61),(8,-56),(8,-7),(8,-2),(8,44),(8,45),(8,48),(8,49),(8,53),(8,57),(8,60),(8,61),(8,62),(8,63),(8,64),(8,66),(9,-63),(9,-62),(9,-61),(9,-55),(9,-3)]
theorem fixedPart21_len : fixedPart21.length = 48 := by decide +kernel
theorem fixedPart21_pairwise : fixedPart21.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart21_lo : ∀ a∈fixedPart21,(3103:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart21_hi : ∀ a∈fixedPart21,key a<(4606:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart21_disjoint : disjoint (choiceGroups.flatMap id) fixedPart21 := disjointB_ok (by decide +kernel)
def fixedPart22 : List Pt := [(9,-2),(9,45),(9,47),(9,48),(9,49),(9,51),(9,52),(9,55),(9,56),(9,60),(9,64),(9,65),(9,66),(10,-62),(10,-10),(10,-3),(10,46),(10,47),(10,49),(10,51),(10,55),(10,59),(10,62),(10,65),(11,-62),(11,-3),(11,47),(11,49),(11,50),(11,54),(11,57),(11,60),(11,63),(11,64),(12,-63),(12,-62),(12,-61),(12,-56),(12,-10),(12,-2),(12,48),(12,49),(12,50),(12,51),(12,52),(12,55),(12,58),(12,59)]
theorem fixedPart22_len : fixedPart22.length = 48 := by decide +kernel
theorem fixedPart22_pairwise : fixedPart22.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart22_lo : ∀ a∈fixedPart22,(4606:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart22_hi : ∀ a∈fixedPart22,key a<(6593:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart22_disjoint : disjoint (choiceGroups.flatMap id) fixedPart22 := disjointB_ok (by decide +kernel)
def fixedPart23 : List Pt := [(13,-63),(13,-62),(13,-61),(13,-55),(13,-10),(13,-8),(13,-3),(13,-2),(13,49),(13,50),(13,53),(13,54),(14,-62),(14,-53),(14,-51),(14,-3),(15,-62),(15,-52),(15,-3),(16,-63),(16,-62),(16,-61),(16,-57),(16,-54),(16,-12),(16,-5),(16,-4),(16,-3),(16,-2),(17,-63),(17,-62),(17,-61),(17,-14),(17,-4),(17,-3),(17,-2),(18,-62),(18,-51),(18,-3),(19,-62),(19,-60),(19,-59),(19,-9),(19,-3),(20,-63),(20,-62),(20,-61),(20,-59)]
theorem fixedPart23_len : fixedPart23.length = 48 := by decide +kernel
theorem fixedPart23_pairwise : fixedPart23.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart23_lo : ∀ a∈fixedPart23,(6593:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart23_hi : ∀ a∈fixedPart23,key a<(10231:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart23_disjoint : disjoint (choiceGroups.flatMap id) fixedPart23 := disjointB_ok (by decide +kernel)
def fixedPart24 : List Pt := [(20,-9),(20,-4),(20,-3),(20,-2),(21,-63),(21,-62),(21,-61),(21,-12),(21,-2),(21,-1),(22,-62),(22,-52),(22,-50),(22,-13),(22,-3),(23,-60),(23,-4),(23,-3),(24,-64),(24,-63),(24,-61),(24,-58),(24,-52),(24,-47),(24,-10),(24,-2),(25,-64),(25,-58),(25,-48),(25,-10),(25,-9),(25,-8),(25,-2),(25,-1),(26,-65),(26,-64),(26,-63),(26,-61),(26,-59),(26,-57),(26,-56),(26,-54),(26,-19),(26,-12),(26,-9),(27,-66),(27,-60),(27,-58)]
theorem fixedPart24_len : fixedPart24.length = 48 := by decide +kernel
theorem fixedPart24_pairwise : fixedPart24.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart24_lo : ∀ a∈fixedPart24,(10231:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart24_hi : ∀ a∈fixedPart24,key a<(13799:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart24_disjoint : disjoint (choiceGroups.flatMap id) fixedPart24 := disjointB_ok (by decide +kernel)
def fixedPart25 : List Pt := [(27,-25),(27,-13),(27,-10),(27,-3),(28,-67),(28,-66),(28,-65),(28,-61),(28,-57),(28,-24),(28,-4),(28,-3),(28,-2),(29,-68),(29,-62),(29,-59),(29,-58),(29,-57),(29,-51),(29,-18),(29,-16),(29,-4),(29,-3),(29,-2),(30,-69),(30,-68),(30,-67),(30,-63),(30,-62),(30,-61),(30,-59),(30,-56),(30,-47),(30,-27),(30,-3),(31,-70),(31,-65),(31,-64),(31,-63),(31,-59),(31,-55),(31,-46),(31,-28),(31,-21),(31,-15),(31,-3),(32,-71),(32,-70)]
theorem fixedPart25_len : fixedPart25.length = 48 := by decide +kernel
theorem fixedPart25_pairwise : fixedPart25.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart25_lo : ∀ a∈fixedPart25,(13799:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart25_hi : ∀ a∈fixedPart25,key a<(16315:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart25_disjoint : disjoint (choiceGroups.flatMap id) fixedPart25 := disjointB_ok (by decide +kernel)
def fixedPart26 : List Pt := [(32,-69),(32,-68),(32,-67),(32,-66),(32,-65),(32,-62),(32,-61),(32,-58),(32,-54),(32,-49),(32,-45),(32,-34),(32,-33),(32,-29),(32,-27),(32,-25),(32,-4),(32,-3),(32,-2),(33,-71),(33,-70),(33,-69),(33,-65),(33,-61),(33,-45),(33,-35),(33,-29),(33,-26),(33,-18),(33,-4),(33,-3),(33,-2),(34,-70),(34,-68),(34,-67),(34,-64),(34,-63),(34,-60),(34,-52),(34,-50),(34,-37),(34,-25),(34,-23),(34,-15),(34,-3),(35,-70),(35,-67),(35,-63)]
theorem fixedPart26_len : fixedPart26.length = 48 := by decide +kernel
theorem fixedPart26_pairwise : fixedPart26.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart26_lo : ∀ a∈fixedPart26,(16315:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart26_hi : ∀ a∈fixedPart26,key a<(17875:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart26_disjoint : disjoint (choiceGroups.flatMap id) fixedPart26 := disjointB_ok (by decide +kernel)
def fixedPart27 : List Pt := [(35,-45),(35,-36),(35,-30),(35,-24),(35,-19),(35,-3),(36,-71),(36,-66),(36,-65),(36,-62),(36,-43),(36,-38),(36,-27),(36,-23),(36,-21),(36,-16),(36,-2),(37,-71),(37,-69),(37,-65),(37,-39),(37,-32),(37,-28),(37,-22),(37,-14),(37,-11),(37,-2),(37,-1),(38,-70),(38,-68),(38,-67),(38,-64),(38,-44),(38,-42),(38,-41),(38,-25),(38,-21),(38,-17),(39,-67),(39,-43),(39,-42),(39,-30),(39,-29),(39,-26),(39,-21),(39,-19),(39,-18),(39,-12)]
theorem fixedPart27_len : fixedPart27.length = 48 := by decide +kernel
theorem fixedPart27_pairwise : fixedPart27.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart27_lo : ∀ a∈fixedPart27,(17875:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart27_hi : ∀ a∈fixedPart27,key a<(19963:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart27_disjoint : disjoint (choiceGroups.flatMap id) fixedPart27 := disjointB_ok (by decide +kernel)
def fixedPart28 : List Pt := [(39,-5),(39,-3),(40,-69),(40,-66),(40,-63),(40,-59),(40,-57),(40,-42),(40,-41),(40,-30),(40,-23),(40,-22),(40,-20),(40,-18),(40,-15),(40,-2),(41,-70),(41,-28),(41,-27),(41,-21),(41,-18),(41,-17),(41,-16),(41,-4),(41,-3),(41,-2),(42,-70),(42,-68),(42,-64),(42,-63),(42,-28),(42,-22),(42,-20),(42,-13),(42,-9),(42,-3),(43,-69),(43,-67),(43,-66),(43,-64),(43,-63),(43,-59),(43,-54),(43,-51),(43,-50),(43,-47),(43,-46),(43,-43)]
theorem fixedPart28_len : fixedPart28.length = 48 := by decide +kernel
theorem fixedPart28_pairwise : fixedPart28.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart28_lo : ∀ a∈fixedPart28,(19963:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart28_hi : ∀ a∈fixedPart28,key a<(21974:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart28_disjoint : disjoint (choiceGroups.flatMap id) fixedPart28 := disjointB_ok (by decide +kernel)
def fixedPart29 : List Pt := [(43,-42),(43,-39),(43,-38),(43,-35),(43,-34),(43,-31),(43,-30),(43,-27),(43,-26),(43,-25),(43,-24),(43,-23),(43,-21),(43,-17),(43,-15),(43,-14),(43,-3),(44,-66),(44,-64),(44,-61),(44,-60),(44,-59),(44,-57),(44,-56),(44,-55),(44,-54),(44,-53),(44,-52),(44,-51),(44,-50),(44,-49),(44,-48),(44,-47),(44,-46),(44,-45),(44,-44),(44,-43),(44,-42),(44,-41),(44,-40),(44,-39),(44,-38),(44,-37),(44,-36),(44,-35),(44,-34),(44,-33),(44,-32)]
theorem fixedPart29_len : fixedPart29.length = 48 := by decide +kernel
theorem fixedPart29_pairwise : fixedPart29.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart29_lo : ∀ a∈fixedPart29,(21974:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart29_hi : ∀ a∈fixedPart29,key a<(22497:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart29_disjoint : disjoint (choiceGroups.flatMap id) fixedPart29 := disjointB_ok (by decide +kernel)
def fixedPart30 : List Pt := [(44,-31),(44,-30),(44,-29),(44,-28),(44,-27),(44,-26),(44,-25),(44,-24),(44,-23),(44,-18),(44,-17),(44,-15),(44,-11),(45,-68),(45,-66),(45,-64),(45,-59),(45,-58),(45,-55),(45,-54),(45,-51),(45,-50),(45,-47),(45,-46),(45,-43),(45,-42),(45,-39),(45,-38),(45,-35),(45,-34),(45,-31),(45,-30),(45,-27),(45,-26),(45,-23),(45,-21),(45,-19),(45,-17),(45,-16),(45,-13),(45,-12),(45,-7),(45,-5),(45,-4),(45,-1),(46,-69),(46,-66),(46,-64)]
theorem fixedPart30_len : fixedPart30.length = 48 := by decide +kernel
theorem fixedPart30_pairwise : fixedPart30.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart30_lo : ∀ a∈fixedPart30,(22497:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart30_hi : ∀ a∈fixedPart30,key a<(23489:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart30_disjoint : disjoint (choiceGroups.flatMap id) fixedPart30 := disjointB_ok (by decide +kernel)
def fixedPart31 : List Pt := [(46,-63),(46,-22),(46,-21),(46,-16),(46,-13),(46,-9),(46,-5),(46,-4),(46,-3),(46,-2),(46,-1),(46,0),(47,-69),(47,-67),(47,-66),(47,-64),(47,-21),(47,-19),(47,-16),(47,-15),(47,-14),(47,-11),(47,-10),(48,-68),(48,-67),(48,-20),(48,-19),(48,-15),(48,-11),(48,-7),(48,-4),(48,-3),(48,-2),(48,-1),(48,0),(48,2),(49,-67),(49,-66),(49,-19),(49,-17),(49,-15),(49,-13),(49,-12),(49,-9),(49,-8),(49,-4),(49,0),(49,1)]
theorem fixedPart31_len : fixedPart31.length = 48 := by decide +kernel
theorem fixedPart31_pairwise : fixedPart31.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart31_lo : ∀ a∈fixedPart31,(23489:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart31_hi : ∀ a∈fixedPart31,key a<(25090:Int) := all_upper _ _ (by decide +kernel)
theorem fixedPart31_disjoint : disjoint (choiceGroups.flatMap id) fixedPart31 := disjointB_ok (by decide +kernel)
def fixedPart32 : List Pt := [(49,2),(50,-18),(50,-17),(50,-15),(50,-13),(50,-9),(50,-5),(50,-2),(50,1),(51,-17),(51,-15),(51,-14),(51,-10),(51,-7),(51,-4),(51,-1),(51,0),(52,-16),(52,-15),(52,-14),(52,-13),(52,-12),(52,-9),(52,-6),(52,-5),(53,-15),(53,-14),(53,-11),(53,-10)]
theorem fixedPart32_len : fixedPart32.length = 29 := by decide +kernel
theorem fixedPart32_pairwise : fixedPart32.Pairwise (fun a b=>key a<key b) := increasing_pairwise _ (by decide +kernel)
theorem fixedPart32_lo : ∀ a∈fixedPart32,(25090:Int)≤key a := all_lower _ _ (by decide +kernel)
theorem fixedPart32_disjoint : disjoint (choiceGroups.flatMap id) fixedPart32 := disjointB_ok (by decide +kernel)
def fixedTail32 : List Pt := fixedPart32
theorem fixedTail32_lo : ∀ a∈fixedTail32,(25090:Int)≤key a := fixedPart32_lo
theorem fixedTail32_pairwise : fixedTail32.Pairwise (fun a b=>key a<key b) := fixedPart32_pairwise
theorem fixedTail32_len : fixedTail32.length = 29 := fixedPart32_len
theorem fixedTail32_disjoint : disjoint (choiceGroups.flatMap id) fixedTail32 := fixedPart32_disjoint
def fixedTail31 : List Pt := fixedPart31++fixedTail32
theorem fixedTail31_lo : ∀ a∈fixedTail31,(23489:Int)≤key a := lower_append fixedPart31_lo (lower_weaken (by decide) fixedTail32_lo)
theorem fixedTail31_pairwise : fixedTail31.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart31_pairwise fixedTail32_pairwise fixedPart31_hi fixedTail32_lo
theorem fixedTail31_len : fixedTail31.length = 77 := by rw [fixedTail31,List.length_append,fixedPart31_len,fixedTail32_len]
theorem fixedTail31_disjoint : disjoint (choiceGroups.flatMap id) fixedTail31 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart31_disjoint p h h1; exact fixedTail32_disjoint p h h2
def fixedTail30 : List Pt := fixedPart30++fixedTail31
theorem fixedTail30_lo : ∀ a∈fixedTail30,(22497:Int)≤key a := lower_append fixedPart30_lo (lower_weaken (by decide) fixedTail31_lo)
theorem fixedTail30_pairwise : fixedTail30.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart30_pairwise fixedTail31_pairwise fixedPart30_hi fixedTail31_lo
theorem fixedTail30_len : fixedTail30.length = 125 := by rw [fixedTail30,List.length_append,fixedPart30_len,fixedTail31_len]
theorem fixedTail30_disjoint : disjoint (choiceGroups.flatMap id) fixedTail30 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart30_disjoint p h h1; exact fixedTail31_disjoint p h h2
def fixedTail29 : List Pt := fixedPart29++fixedTail30
theorem fixedTail29_lo : ∀ a∈fixedTail29,(21974:Int)≤key a := lower_append fixedPart29_lo (lower_weaken (by decide) fixedTail30_lo)
theorem fixedTail29_pairwise : fixedTail29.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart29_pairwise fixedTail30_pairwise fixedPart29_hi fixedTail30_lo
theorem fixedTail29_len : fixedTail29.length = 173 := by rw [fixedTail29,List.length_append,fixedPart29_len,fixedTail30_len]
theorem fixedTail29_disjoint : disjoint (choiceGroups.flatMap id) fixedTail29 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart29_disjoint p h h1; exact fixedTail30_disjoint p h h2
def fixedTail28 : List Pt := fixedPart28++fixedTail29
theorem fixedTail28_lo : ∀ a∈fixedTail28,(19963:Int)≤key a := lower_append fixedPart28_lo (lower_weaken (by decide) fixedTail29_lo)
theorem fixedTail28_pairwise : fixedTail28.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart28_pairwise fixedTail29_pairwise fixedPart28_hi fixedTail29_lo
theorem fixedTail28_len : fixedTail28.length = 221 := by rw [fixedTail28,List.length_append,fixedPart28_len,fixedTail29_len]
theorem fixedTail28_disjoint : disjoint (choiceGroups.flatMap id) fixedTail28 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart28_disjoint p h h1; exact fixedTail29_disjoint p h h2
def fixedTail27 : List Pt := fixedPart27++fixedTail28
theorem fixedTail27_lo : ∀ a∈fixedTail27,(17875:Int)≤key a := lower_append fixedPart27_lo (lower_weaken (by decide) fixedTail28_lo)
theorem fixedTail27_pairwise : fixedTail27.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart27_pairwise fixedTail28_pairwise fixedPart27_hi fixedTail28_lo
theorem fixedTail27_len : fixedTail27.length = 269 := by rw [fixedTail27,List.length_append,fixedPart27_len,fixedTail28_len]
theorem fixedTail27_disjoint : disjoint (choiceGroups.flatMap id) fixedTail27 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart27_disjoint p h h1; exact fixedTail28_disjoint p h h2
def fixedTail26 : List Pt := fixedPart26++fixedTail27
theorem fixedTail26_lo : ∀ a∈fixedTail26,(16315:Int)≤key a := lower_append fixedPart26_lo (lower_weaken (by decide) fixedTail27_lo)
theorem fixedTail26_pairwise : fixedTail26.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart26_pairwise fixedTail27_pairwise fixedPart26_hi fixedTail27_lo
theorem fixedTail26_len : fixedTail26.length = 317 := by rw [fixedTail26,List.length_append,fixedPart26_len,fixedTail27_len]
theorem fixedTail26_disjoint : disjoint (choiceGroups.flatMap id) fixedTail26 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart26_disjoint p h h1; exact fixedTail27_disjoint p h h2
def fixedTail25 : List Pt := fixedPart25++fixedTail26
theorem fixedTail25_lo : ∀ a∈fixedTail25,(13799:Int)≤key a := lower_append fixedPart25_lo (lower_weaken (by decide) fixedTail26_lo)
theorem fixedTail25_pairwise : fixedTail25.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart25_pairwise fixedTail26_pairwise fixedPart25_hi fixedTail26_lo
theorem fixedTail25_len : fixedTail25.length = 365 := by rw [fixedTail25,List.length_append,fixedPart25_len,fixedTail26_len]
theorem fixedTail25_disjoint : disjoint (choiceGroups.flatMap id) fixedTail25 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart25_disjoint p h h1; exact fixedTail26_disjoint p h h2
def fixedTail24 : List Pt := fixedPart24++fixedTail25
theorem fixedTail24_lo : ∀ a∈fixedTail24,(10231:Int)≤key a := lower_append fixedPart24_lo (lower_weaken (by decide) fixedTail25_lo)
theorem fixedTail24_pairwise : fixedTail24.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart24_pairwise fixedTail25_pairwise fixedPart24_hi fixedTail25_lo
theorem fixedTail24_len : fixedTail24.length = 413 := by rw [fixedTail24,List.length_append,fixedPart24_len,fixedTail25_len]
theorem fixedTail24_disjoint : disjoint (choiceGroups.flatMap id) fixedTail24 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart24_disjoint p h h1; exact fixedTail25_disjoint p h h2
def fixedTail23 : List Pt := fixedPart23++fixedTail24
theorem fixedTail23_lo : ∀ a∈fixedTail23,(6593:Int)≤key a := lower_append fixedPart23_lo (lower_weaken (by decide) fixedTail24_lo)
theorem fixedTail23_pairwise : fixedTail23.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart23_pairwise fixedTail24_pairwise fixedPart23_hi fixedTail24_lo
theorem fixedTail23_len : fixedTail23.length = 461 := by rw [fixedTail23,List.length_append,fixedPart23_len,fixedTail24_len]
theorem fixedTail23_disjoint : disjoint (choiceGroups.flatMap id) fixedTail23 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart23_disjoint p h h1; exact fixedTail24_disjoint p h h2
def fixedTail22 : List Pt := fixedPart22++fixedTail23
theorem fixedTail22_lo : ∀ a∈fixedTail22,(4606:Int)≤key a := lower_append fixedPart22_lo (lower_weaken (by decide) fixedTail23_lo)
theorem fixedTail22_pairwise : fixedTail22.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart22_pairwise fixedTail23_pairwise fixedPart22_hi fixedTail23_lo
theorem fixedTail22_len : fixedTail22.length = 509 := by rw [fixedTail22,List.length_append,fixedPart22_len,fixedTail23_len]
theorem fixedTail22_disjoint : disjoint (choiceGroups.flatMap id) fixedTail22 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart22_disjoint p h h1; exact fixedTail23_disjoint p h h2
def fixedTail21 : List Pt := fixedPart21++fixedTail22
theorem fixedTail21_lo : ∀ a∈fixedTail21,(3103:Int)≤key a := lower_append fixedPart21_lo (lower_weaken (by decide) fixedTail22_lo)
theorem fixedTail21_pairwise : fixedTail21.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart21_pairwise fixedTail22_pairwise fixedPart21_hi fixedTail22_lo
theorem fixedTail21_len : fixedTail21.length = 557 := by rw [fixedTail21,List.length_append,fixedPart21_len,fixedTail22_len]
theorem fixedTail21_disjoint : disjoint (choiceGroups.flatMap id) fixedTail21 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart21_disjoint p h h1; exact fixedTail22_disjoint p h h2
def fixedTail20 : List Pt := fixedPart20++fixedTail21
theorem fixedTail20_lo : ∀ a∈fixedTail20,(2074:Int)≤key a := lower_append fixedPart20_lo (lower_weaken (by decide) fixedTail21_lo)
theorem fixedTail20_pairwise : fixedTail20.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart20_pairwise fixedTail21_pairwise fixedPart20_hi fixedTail21_lo
theorem fixedTail20_len : fixedTail20.length = 605 := by rw [fixedTail20,List.length_append,fixedPart20_len,fixedTail21_len]
theorem fixedTail20_disjoint : disjoint (choiceGroups.flatMap id) fixedTail20 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart20_disjoint p h h1; exact fixedTail21_disjoint p h h2
def fixedTail19 : List Pt := fixedPart19++fixedTail20
theorem fixedTail19_lo : ∀ a∈fixedTail19,(547:Int)≤key a := lower_append fixedPart19_lo (lower_weaken (by decide) fixedTail20_lo)
theorem fixedTail19_pairwise : fixedTail19.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart19_pairwise fixedTail20_pairwise fixedPart19_hi fixedTail20_lo
theorem fixedTail19_len : fixedTail19.length = 653 := by rw [fixedTail19,List.length_append,fixedPart19_len,fixedTail20_len]
theorem fixedTail19_disjoint : disjoint (choiceGroups.flatMap id) fixedTail19 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart19_disjoint p h h1; exact fixedTail20_disjoint p h h2
def fixedTail18 : List Pt := fixedPart18++fixedTail19
theorem fixedTail18_lo : ∀ a∈fixedTail18,(-515:Int)≤key a := lower_append fixedPart18_lo (lower_weaken (by decide) fixedTail19_lo)
theorem fixedTail18_pairwise : fixedTail18.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart18_pairwise fixedTail19_pairwise fixedPart18_hi fixedTail19_lo
theorem fixedTail18_len : fixedTail18.length = 701 := by rw [fixedTail18,List.length_append,fixedPart18_len,fixedTail19_len]
theorem fixedTail18_disjoint : disjoint (choiceGroups.flatMap id) fixedTail18 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart18_disjoint p h h1; exact fixedTail19_disjoint p h h2
def fixedTail17 : List Pt := fixedPart17++fixedTail18
theorem fixedTail17_lo : ∀ a∈fixedTail17,(-1986:Int)≤key a := lower_append fixedPart17_lo (lower_weaken (by decide) fixedTail18_lo)
theorem fixedTail17_pairwise : fixedTail17.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart17_pairwise fixedTail18_pairwise fixedPart17_hi fixedTail18_lo
theorem fixedTail17_len : fixedTail17.length = 749 := by rw [fixedTail17,List.length_append,fixedPart17_len,fixedTail18_len]
theorem fixedTail17_disjoint : disjoint (choiceGroups.flatMap id) fixedTail17 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart17_disjoint p h h1; exact fixedTail18_disjoint p h h2
def fixedTail16 : List Pt := fixedPart16++fixedTail17
theorem fixedTail16_lo : ∀ a∈fixedTail16,(-3561:Int)≤key a := lower_append fixedPart16_lo (lower_weaken (by decide) fixedTail17_lo)
theorem fixedTail16_pairwise : fixedTail16.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart16_pairwise fixedTail17_pairwise fixedPart16_hi fixedTail17_lo
theorem fixedTail16_len : fixedTail16.length = 797 := by rw [fixedTail16,List.length_append,fixedPart16_len,fixedTail17_len]
theorem fixedTail16_disjoint : disjoint (choiceGroups.flatMap id) fixedTail16 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart16_disjoint p h h1; exact fixedTail17_disjoint p h h2
def fixedTail15 : List Pt := fixedPart15++fixedTail16
theorem fixedTail15_lo : ∀ a∈fixedTail15,(-6200:Int)≤key a := lower_append fixedPart15_lo (lower_weaken (by decide) fixedTail16_lo)
theorem fixedTail15_pairwise : fixedTail15.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart15_pairwise fixedTail16_pairwise fixedPart15_hi fixedTail16_lo
theorem fixedTail15_len : fixedTail15.length = 845 := by rw [fixedTail15,List.length_append,fixedPart15_len,fixedTail16_len]
theorem fixedTail15_disjoint : disjoint (choiceGroups.flatMap id) fixedTail15 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart15_disjoint p h h1; exact fixedTail16_disjoint p h h2
def fixedTail14 : List Pt := fixedPart14++fixedTail15
theorem fixedTail14_lo : ∀ a∈fixedTail14,(-10296:Int)≤key a := lower_append fixedPart14_lo (lower_weaken (by decide) fixedTail15_lo)
theorem fixedTail14_pairwise : fixedTail14.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart14_pairwise fixedTail15_pairwise fixedPart14_hi fixedTail15_lo
theorem fixedTail14_len : fixedTail14.length = 893 := by rw [fixedTail14,List.length_append,fixedPart14_len,fixedTail15_len]
theorem fixedTail14_disjoint : disjoint (choiceGroups.flatMap id) fixedTail14 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart14_disjoint p h h1; exact fixedTail15_disjoint p h h2
def fixedTail13 : List Pt := fixedPart13++fixedTail14
theorem fixedTail13_lo : ∀ a∈fixedTail13,(-13771:Int)≤key a := lower_append fixedPart13_lo (lower_weaken (by decide) fixedTail14_lo)
theorem fixedTail13_pairwise : fixedTail13.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart13_pairwise fixedTail14_pairwise fixedPart13_hi fixedTail14_lo
theorem fixedTail13_len : fixedTail13.length = 941 := by rw [fixedTail13,List.length_append,fixedPart13_len,fixedTail14_len]
theorem fixedTail13_disjoint : disjoint (choiceGroups.flatMap id) fixedTail13 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart13_disjoint p h h1; exact fixedTail14_disjoint p h h2
def fixedTail12 : List Pt := fixedPart12++fixedTail13
theorem fixedTail12_lo : ∀ a∈fixedTail12,(-16851:Int)≤key a := lower_append fixedPart12_lo (lower_weaken (by decide) fixedTail13_lo)
theorem fixedTail12_pairwise : fixedTail12.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart12_pairwise fixedTail13_pairwise fixedPart12_hi fixedTail13_lo
theorem fixedTail12_len : fixedTail12.length = 989 := by rw [fixedTail12,List.length_append,fixedPart12_len,fixedTail13_len]
theorem fixedTail12_disjoint : disjoint (choiceGroups.flatMap id) fixedTail12 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart12_disjoint p h h1; exact fixedTail13_disjoint p h h2
def fixedTail11 : List Pt := fixedPart11++fixedTail12
theorem fixedTail11_lo : ∀ a∈fixedTail11,(-20031:Int)≤key a := lower_append fixedPart11_lo (lower_weaken (by decide) fixedTail12_lo)
theorem fixedTail11_pairwise : fixedTail11.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart11_pairwise fixedTail12_pairwise fixedPart11_hi fixedTail12_lo
theorem fixedTail11_len : fixedTail11.length = 1037 := by rw [fixedTail11,List.length_append,fixedPart11_len,fixedTail12_len]
theorem fixedTail11_disjoint : disjoint (choiceGroups.flatMap id) fixedTail11 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart11_disjoint p h h1; exact fixedTail12_disjoint p h h2
def fixedTail10 : List Pt := fixedPart10++fixedTail11
theorem fixedTail10_lo : ∀ a∈fixedTail10,(-22590:Int)≤key a := lower_append fixedPart10_lo (lower_weaken (by decide) fixedTail11_lo)
theorem fixedTail10_pairwise : fixedTail10.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart10_pairwise fixedTail11_pairwise fixedPart10_hi fixedTail11_lo
theorem fixedTail10_len : fixedTail10.length = 1085 := by rw [fixedTail10,List.length_append,fixedPart10_len,fixedTail11_len]
theorem fixedTail10_disjoint : disjoint (choiceGroups.flatMap id) fixedTail10 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart10_disjoint p h h1; exact fixedTail11_disjoint p h h2
def fixedTail9 : List Pt := fixedPart9++fixedTail10
theorem fixedTail9_lo : ∀ a∈fixedTail9,(-25019:Int)≤key a := lower_append fixedPart9_lo (lower_weaken (by decide) fixedTail10_lo)
theorem fixedTail9_pairwise : fixedTail9.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart9_pairwise fixedTail10_pairwise fixedPart9_hi fixedTail10_lo
theorem fixedTail9_len : fixedTail9.length = 1133 := by rw [fixedTail9,List.length_append,fixedPart9_len,fixedTail10_len]
theorem fixedTail9_disjoint : disjoint (choiceGroups.flatMap id) fixedTail9 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart9_disjoint p h h1; exact fixedTail10_disjoint p h h2
def fixedTail8 : List Pt := fixedPart8++fixedTail9
theorem fixedTail8_lo : ∀ a∈fixedTail8,(-26658:Int)≤key a := lower_append fixedPart8_lo (lower_weaken (by decide) fixedTail9_lo)
theorem fixedTail8_pairwise : fixedTail8.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart8_pairwise fixedTail9_pairwise fixedPart8_hi fixedTail9_lo
theorem fixedTail8_len : fixedTail8.length = 1181 := by rw [fixedTail8,List.length_append,fixedPart8_len,fixedTail9_len]
theorem fixedTail8_disjoint : disjoint (choiceGroups.flatMap id) fixedTail8 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart8_disjoint p h h1; exact fixedTail9_disjoint p h h2
def fixedTail7 : List Pt := fixedPart7++fixedTail8
theorem fixedTail7_lo : ∀ a∈fixedTail7,(-28214:Int)≤key a := lower_append fixedPart7_lo (lower_weaken (by decide) fixedTail8_lo)
theorem fixedTail7_pairwise : fixedTail7.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart7_pairwise fixedTail8_pairwise fixedPart7_hi fixedTail8_lo
theorem fixedTail7_len : fixedTail7.length = 1229 := by rw [fixedTail7,List.length_append,fixedPart7_len,fixedTail8_len]
theorem fixedTail7_disjoint : disjoint (choiceGroups.flatMap id) fixedTail7 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart7_disjoint p h h1; exact fixedTail8_disjoint p h h2
def fixedTail6 : List Pt := fixedPart6++fixedTail7
theorem fixedTail6_lo : ∀ a∈fixedTail6,(-29675:Int)≤key a := lower_append fixedPart6_lo (lower_weaken (by decide) fixedTail7_lo)
theorem fixedTail6_pairwise : fixedTail6.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart6_pairwise fixedTail7_pairwise fixedPart6_hi fixedTail7_lo
theorem fixedTail6_len : fixedTail6.length = 1277 := by rw [fixedTail6,List.length_append,fixedPart6_len,fixedTail7_len]
theorem fixedTail6_disjoint : disjoint (choiceGroups.flatMap id) fixedTail6 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart6_disjoint p h h1; exact fixedTail7_disjoint p h h2
def fixedTail5 : List Pt := fixedPart5++fixedTail6
theorem fixedTail5_lo : ∀ a∈fixedTail5,(-30155:Int)≤key a := lower_append fixedPart5_lo (lower_weaken (by decide) fixedTail6_lo)
theorem fixedTail5_pairwise : fixedTail5.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart5_pairwise fixedTail6_pairwise fixedPart5_hi fixedTail6_lo
theorem fixedTail5_len : fixedTail5.length = 1325 := by rw [fixedTail5,List.length_append,fixedPart5_len,fixedTail6_len]
theorem fixedTail5_disjoint : disjoint (choiceGroups.flatMap id) fixedTail5 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart5_disjoint p h h1; exact fixedTail6_disjoint p h h2
def fixedTail4 : List Pt := fixedPart4++fixedTail5
theorem fixedTail4_lo : ∀ a∈fixedTail4,(-30207:Int)≤key a := lower_append fixedPart4_lo (lower_weaken (by decide) fixedTail5_lo)
theorem fixedTail4_pairwise : fixedTail4.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart4_pairwise fixedTail5_pairwise fixedPart4_hi fixedTail5_lo
theorem fixedTail4_len : fixedTail4.length = 1373 := by rw [fixedTail4,List.length_append,fixedPart4_len,fixedTail5_len]
theorem fixedTail4_disjoint : disjoint (choiceGroups.flatMap id) fixedTail4 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart4_disjoint p h h1; exact fixedTail5_disjoint p h h2
def fixedTail3 : List Pt := fixedPart3++fixedTail4
theorem fixedTail3_lo : ∀ a∈fixedTail3,(-30653:Int)≤key a := lower_append fixedPart3_lo (lower_weaken (by decide) fixedTail4_lo)
theorem fixedTail3_pairwise : fixedTail3.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart3_pairwise fixedTail4_pairwise fixedPart3_hi fixedTail4_lo
theorem fixedTail3_len : fixedTail3.length = 1421 := by rw [fixedTail3,List.length_append,fixedPart3_len,fixedTail4_len]
theorem fixedTail3_disjoint : disjoint (choiceGroups.flatMap id) fixedTail3 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart3_disjoint p h h1; exact fixedTail4_disjoint p h h2
def fixedTail2 : List Pt := fixedPart2++fixedTail3
theorem fixedTail2_lo : ∀ a∈fixedTail2,(-30751:Int)≤key a := lower_append fixedPart2_lo (lower_weaken (by decide) fixedTail3_lo)
theorem fixedTail2_pairwise : fixedTail2.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart2_pairwise fixedTail3_pairwise fixedPart2_hi fixedTail3_lo
theorem fixedTail2_len : fixedTail2.length = 1469 := by rw [fixedTail2,List.length_append,fixedPart2_len,fixedTail3_len]
theorem fixedTail2_disjoint : disjoint (choiceGroups.flatMap id) fixedTail2 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart2_disjoint p h h1; exact fixedTail3_disjoint p h h2
def fixedTail1 : List Pt := fixedPart1++fixedTail2
theorem fixedTail1_lo : ∀ a∈fixedTail1,(-32310:Int)≤key a := lower_append fixedPart1_lo (lower_weaken (by decide) fixedTail2_lo)
theorem fixedTail1_pairwise : fixedTail1.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart1_pairwise fixedTail2_pairwise fixedPart1_hi fixedTail2_lo
theorem fixedTail1_len : fixedTail1.length = 1517 := by rw [fixedTail1,List.length_append,fixedPart1_len,fixedTail2_len]
theorem fixedTail1_disjoint : disjoint (choiceGroups.flatMap id) fixedTail1 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart1_disjoint p h h1; exact fixedTail2_disjoint p h h2
def fixedTail0 : List Pt := fixedPart0++fixedTail1
theorem fixedTail0_lo : ∀ a∈fixedTail0,(-34871:Int)≤key a := lower_append fixedPart0_lo (lower_weaken (by decide) fixedTail1_lo)
theorem fixedTail0_pairwise : fixedTail0.Pairwise (fun a b=>key a<key b) := pairwise_concat_cut fixedPart0_pairwise fixedTail1_pairwise fixedPart0_hi fixedTail1_lo
theorem fixedTail0_len : fixedTail0.length = 1565 := by rw [fixedTail0,List.length_append,fixedPart0_len,fixedTail1_len]
theorem fixedTail0_disjoint : disjoint (choiceGroups.flatMap id) fixedTail0 := by intro p h hp; rcases List.mem_append.mp hp with h1|h2; exact fixedPart0_disjoint p h h1; exact fixedTail1_disjoint p h h2
def fixedSeed : List Pt := fixedTail0
theorem fixed_length : fixedSeed.length=1565 := fixedTail0_len
theorem fixed_nodup : fixedSeed.Nodup := pairwise_key_nodup _ fixedTail0_pairwise
theorem fixed_disjoint : ∀ g∈choiceGroups, disjoint g fixedSeed := by
  intro g hg p hp
  exact fixedTail0_disjoint p (List.mem_flatMap.mpr ⟨g,hg,hp⟩)
theorem groups_separated : separated choiceGroups := by apply separatedB_ok; decide
theorem family_count : (chooseAll choiceGroups).length = 983040 := by rw [chooseAll_length]; decide
theorem family_cardinality (s : List Pt) (hs:Selects choiceGroups s) : (fixedSeed++s).Nodup ∧ (fixedSeed++s).length=1580 := by
  obtain ⟨h,n⟩:=board_nodup_length fixedSeed choiceGroups s fixed_nodup hs groups_separated fixed_disjoint
  refine ⟨h,?_⟩;rw [n,fixed_length];decide
theorem family_distinct (s t : List Pt) (hs:Selects choiceGroups s) (ht:Selects choiceGroups t) (h:∀ a:Pt,a∈fixedSeed++s ↔ a∈fixedSeed++t) : s=t :=
  board_unique fixedSeed hs ht groups_separated fixed_disjoint h
#print axioms family_count
#print axioms family_cardinality
#print axioms family_distinct
end LangtonAnt
