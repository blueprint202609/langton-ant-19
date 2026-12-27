import FoldCore
import Words
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def compactBand : Band := ⟨-5,-1,-200,-196⟩
theorem compact_band : BandOK compactBand := by change (-5 : Int)+4 ≤ -1 ∧ (-200 : Int)+4 ≤ -196; decide
def p0 : Pose := ⟨-154,-195,-1,0⟩
def block0 : Block := ⟨wV,26,2,0,-4⟩
def p1 : Pose := ⟨-154,-299,-1,0⟩
def block1 : Block := ⟨c1,1,0,0,0⟩
def p2 : Pose := ⟨-8,-348,0,-1⟩
def block2 : Block := ⟨wV,42,2,4,0⟩
def p3 : Pose := ⟨160,-348,0,-1⟩
def block3 : Block := ⟨c1,1,0,0,0⟩
def p4 : Pose := ⟨209,-202,1,0⟩
def block4 : Block := ⟨wV,49,2,0,4⟩
def p5 : Pose := ⟨209,-6,1,0⟩
def block5 : Block := ⟨c1,1,0,0,0⟩
def p6 : Pose := ⟨63,43,0,1⟩
def block6 : Block := ⟨wV,26,2,-4,0⟩
def p7 : Pose := ⟨-41,43,0,1⟩
def block7 : Block := ⟨c4,1,0,0,0⟩
def p8 : Pose := ⟨-163,-78,-1,0⟩
def block8 : Block := ⟨wV,58,2,0,-4⟩
def p9 : Pose := ⟨-163,-310,-1,0⟩
def block9 : Block := ⟨wO,1,0,0,0⟩
def p10 : Pose := ⟨-165,-357,0,-1⟩
def block10 : Block := ⟨wV,84,2,4,0⟩
def p11 : Pose := ⟨171,-357,0,-1⟩
def block11 : Block := ⟨wO,1,0,0,0⟩
def p12 : Pose := ⟨218,-359,1,0⟩
def block12 : Block := ⟨wV,91,2,0,4⟩
def p13 : Pose := ⟨218,5,1,0⟩
def block13 : Block := ⟨wO,1,0,0,0⟩
def p14 : Pose := ⟨220,52,0,1⟩
def block14 : Block := ⟨wV,68,2,-4,0⟩
def p15 : Pose := ⟨-52,52,0,1⟩
def block15 : Block := ⟨c0,1,0,0,0⟩
def p16 : Pose := ⟨-156,-193,-1,0⟩
def block16 : Block := ⟨wV,27,2,0,-4⟩
def p17 : Pose := ⟨-156,-301,-1,0⟩
def block17 : Block := ⟨c1,1,0,0,0⟩
def p18 : Pose := ⟨-10,-350,0,-1⟩
def block18 : Block := ⟨wV,43,2,4,0⟩
def p19 : Pose := ⟨162,-350,0,-1⟩
def block19 : Block := ⟨c1,1,0,0,0⟩
def p20 : Pose := ⟨211,-204,1,0⟩
def block20 : Block := ⟨wV,50,2,0,4⟩
def p21 : Pose := ⟨211,-4,1,0⟩
def block21 : Block := ⟨c1,1,0,0,0⟩
def p22 : Pose := ⟨65,45,0,1⟩
def block22 : Block := ⟨wV,27,2,-4,0⟩
def p23 : Pose := ⟨-43,45,0,1⟩
def block23 : Block := ⟨c4,1,0,0,0⟩
def p24 : Pose := ⟨-165,-76,-1,0⟩
def block24 : Block := ⟨wV,59,2,0,-4⟩
def p25 : Pose := ⟨-165,-312,-1,0⟩
def block25 : Block := ⟨wO,1,0,0,0⟩
def p26 : Pose := ⟨-167,-359,0,-1⟩
def block26 : Block := ⟨wV,85,2,4,0⟩
def p27 : Pose := ⟨173,-359,0,-1⟩
def block27 : Block := ⟨wO,1,0,0,0⟩
def p28 : Pose := ⟨220,-361,1,0⟩
def block28 : Block := ⟨wV,92,2,0,4⟩
def p29 : Pose := ⟨220,7,1,0⟩
def block29 : Block := ⟨wO,1,0,0,0⟩
def p30 : Pose := ⟨222,54,0,1⟩
def block30 : Block := ⟨wV,69,2,-4,0⟩
def p31 : Pose := ⟨-54,54,0,1⟩
def block31 : Block := ⟨c0,1,0,0,0⟩
def p32 : Pose := ⟨-158,-191,-1,0⟩
theorem single0 : goodB compactBand [block0] p0 (-4) (4) = true := by decide
theorem end0 : endPose (rep (block0.n 0) block0.w) p0 = p1 := by decide
theorem single1 : goodB compactBand [block1] p1 (-4) (-4) = true := by decide
theorem end1 : endPose (rep (block1.n 0) block1.w) p1 = p2 := by decide
theorem single2 : goodB compactBand [block2] p2 (-4) (-4) = true := by decide
theorem end2 : endPose (rep (block2.n 0) block2.w) p2 = p3 := by decide
theorem single3 : goodB compactBand [block3] p3 (4) (-4) = true := by decide
theorem end3 : endPose (rep (block3.n 0) block3.w) p3 = p4 := by decide
theorem single4 : goodB compactBand [block4] p4 (4) (-4) = true := by decide
theorem end4 : endPose (rep (block4.n 0) block4.w) p4 = p5 := by decide
theorem single5 : goodB compactBand [block5] p5 (4) (4) = true := by decide
theorem end5 : endPose (rep (block5.n 0) block5.w) p5 = p6 := by decide
theorem single6 : goodB compactBand [block6] p6 (4) (4) = true := by decide
theorem end6 : endPose (rep (block6.n 0) block6.w) p6 = p7 := by decide
theorem single7 : goodB compactBand [block7] p7 (-4) (4) = true := by decide
theorem end7 : endPose (rep (block7.n 0) block7.w) p7 = p8 := by decide
theorem single8 : goodB compactBand [block8] p8 (-4) (4) = true := by decide
theorem end8 : endPose (rep (block8.n 0) block8.w) p8 = p9 := by decide
theorem single9 : goodB compactBand [block9] p9 (-4) (-4) = true := by decide
theorem end9 : endPose (rep (block9.n 0) block9.w) p9 = p10 := by decide
theorem single10 : goodB compactBand [block10] p10 (-4) (-4) = true := by decide
theorem end10 : endPose (rep (block10.n 0) block10.w) p10 = p11 := by decide
theorem single11 : goodB compactBand [block11] p11 (4) (-4) = true := by decide
theorem end11 : endPose (rep (block11.n 0) block11.w) p11 = p12 := by decide
theorem single12 : goodB compactBand [block12] p12 (4) (-4) = true := by decide
theorem end12 : endPose (rep (block12.n 0) block12.w) p12 = p13 := by decide
theorem single13 : goodB compactBand [block13] p13 (4) (4) = true := by decide
theorem end13 : endPose (rep (block13.n 0) block13.w) p13 = p14 := by decide
theorem single14 : goodB compactBand [block14] p14 (4) (4) = true := by decide
theorem end14 : endPose (rep (block14.n 0) block14.w) p14 = p15 := by decide
theorem single15 : goodB compactBand [block15] p15 (-4) (4) = true := by decide
theorem end15 : endPose (rep (block15.n 0) block15.w) p15 = p16 := by decide
theorem single16 : goodB compactBand [block16] p16 (-4) (4) = true := by decide
theorem end16 : endPose (rep (block16.n 0) block16.w) p16 = p17 := by decide
theorem single17 : goodB compactBand [block17] p17 (-4) (-4) = true := by decide
theorem end17 : endPose (rep (block17.n 0) block17.w) p17 = p18 := by decide
theorem single18 : goodB compactBand [block18] p18 (-4) (-4) = true := by decide
theorem end18 : endPose (rep (block18.n 0) block18.w) p18 = p19 := by decide
theorem single19 : goodB compactBand [block19] p19 (4) (-4) = true := by decide
theorem end19 : endPose (rep (block19.n 0) block19.w) p19 = p20 := by decide
theorem single20 : goodB compactBand [block20] p20 (4) (-4) = true := by decide
theorem end20 : endPose (rep (block20.n 0) block20.w) p20 = p21 := by decide
theorem single21 : goodB compactBand [block21] p21 (4) (4) = true := by decide
theorem end21 : endPose (rep (block21.n 0) block21.w) p21 = p22 := by decide
theorem single22 : goodB compactBand [block22] p22 (4) (4) = true := by decide
theorem end22 : endPose (rep (block22.n 0) block22.w) p22 = p23 := by decide
theorem single23 : goodB compactBand [block23] p23 (-4) (4) = true := by decide
theorem end23 : endPose (rep (block23.n 0) block23.w) p23 = p24 := by decide
theorem single24 : goodB compactBand [block24] p24 (-4) (4) = true := by decide
theorem end24 : endPose (rep (block24.n 0) block24.w) p24 = p25 := by decide
theorem single25 : goodB compactBand [block25] p25 (-4) (-4) = true := by decide
theorem end25 : endPose (rep (block25.n 0) block25.w) p25 = p26 := by decide
theorem single26 : goodB compactBand [block26] p26 (-4) (-4) = true := by decide
theorem end26 : endPose (rep (block26.n 0) block26.w) p26 = p27 := by decide
theorem single27 : goodB compactBand [block27] p27 (4) (-4) = true := by decide
theorem end27 : endPose (rep (block27.n 0) block27.w) p27 = p28 := by decide
theorem single28 : goodB compactBand [block28] p28 (4) (-4) = true := by decide
theorem end28 : endPose (rep (block28.n 0) block28.w) p28 = p29 := by decide
theorem single29 : goodB compactBand [block29] p29 (4) (4) = true := by decide
theorem end29 : endPose (rep (block29.n 0) block29.w) p29 = p30 := by decide
theorem single30 : goodB compactBand [block30] p30 (4) (4) = true := by decide
theorem end30 : endPose (rep (block30.n 0) block30.w) p30 = p31 := by decide
theorem single31 : goodB compactBand [block31] p31 (-4) (4) = true := by decide
theorem end31 : endPose (rep (block31.n 0) block31.w) p31 = p32 := by decide
def compactBlocks : List Block := [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31]
theorem suffix32 : Good compactBand [] p32 (-4) (4) := by trivial
theorem suffix31 : Good compactBand [block31] p31 (-4) (4) := by
  have h := goodB_ok compactBand [block31] p31 (-4) (4) single31
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  try rw [end31]
  trivial
theorem suffix30 : Good compactBand [block30, block31] p30 (4) (4) := by
  have h := goodB_ok compactBand [block30] p30 (4) (4) single30
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end30]
  exact suffix31
theorem suffix29 : Good compactBand [block29, block30, block31] p29 (4) (4) := by
  have h := goodB_ok compactBand [block29] p29 (4) (4) single29
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end29]
  exact suffix30
theorem suffix28 : Good compactBand [block28, block29, block30, block31] p28 (4) (-4) := by
  have h := goodB_ok compactBand [block28] p28 (4) (-4) single28
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end28]
  exact suffix29
theorem suffix27 : Good compactBand [block27, block28, block29, block30, block31] p27 (4) (-4) := by
  have h := goodB_ok compactBand [block27] p27 (4) (-4) single27
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end27]
  exact suffix28
theorem suffix26 : Good compactBand [block26, block27, block28, block29, block30, block31] p26 (-4) (-4) := by
  have h := goodB_ok compactBand [block26] p26 (-4) (-4) single26
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end26]
  exact suffix27
theorem suffix25 : Good compactBand [block25, block26, block27, block28, block29, block30, block31] p25 (-4) (-4) := by
  have h := goodB_ok compactBand [block25] p25 (-4) (-4) single25
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end25]
  exact suffix26
theorem suffix24 : Good compactBand [block24, block25, block26, block27, block28, block29, block30, block31] p24 (-4) (4) := by
  have h := goodB_ok compactBand [block24] p24 (-4) (4) single24
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end24]
  exact suffix25
theorem suffix23 : Good compactBand [block23, block24, block25, block26, block27, block28, block29, block30, block31] p23 (-4) (4) := by
  have h := goodB_ok compactBand [block23] p23 (-4) (4) single23
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end23]
  exact suffix24
theorem suffix22 : Good compactBand [block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p22 (4) (4) := by
  have h := goodB_ok compactBand [block22] p22 (4) (4) single22
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end22]
  exact suffix23
theorem suffix21 : Good compactBand [block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p21 (4) (4) := by
  have h := goodB_ok compactBand [block21] p21 (4) (4) single21
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end21]
  exact suffix22
theorem suffix20 : Good compactBand [block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p20 (4) (-4) := by
  have h := goodB_ok compactBand [block20] p20 (4) (-4) single20
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end20]
  exact suffix21
theorem suffix19 : Good compactBand [block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p19 (4) (-4) := by
  have h := goodB_ok compactBand [block19] p19 (4) (-4) single19
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end19]
  exact suffix20
theorem suffix18 : Good compactBand [block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p18 (-4) (-4) := by
  have h := goodB_ok compactBand [block18] p18 (-4) (-4) single18
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end18]
  exact suffix19
theorem suffix17 : Good compactBand [block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p17 (-4) (-4) := by
  have h := goodB_ok compactBand [block17] p17 (-4) (-4) single17
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end17]
  exact suffix18
theorem suffix16 : Good compactBand [block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p16 (-4) (4) := by
  have h := goodB_ok compactBand [block16] p16 (-4) (4) single16
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end16]
  exact suffix17
theorem suffix15 : Good compactBand [block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p15 (-4) (4) := by
  have h := goodB_ok compactBand [block15] p15 (-4) (4) single15
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end15]
  exact suffix16
theorem suffix14 : Good compactBand [block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p14 (4) (4) := by
  have h := goodB_ok compactBand [block14] p14 (4) (4) single14
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end14]
  exact suffix15
theorem suffix13 : Good compactBand [block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p13 (4) (4) := by
  have h := goodB_ok compactBand [block13] p13 (4) (4) single13
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end13]
  exact suffix14
theorem suffix12 : Good compactBand [block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p12 (4) (-4) := by
  have h := goodB_ok compactBand [block12] p12 (4) (-4) single12
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end12]
  exact suffix13
theorem suffix11 : Good compactBand [block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p11 (4) (-4) := by
  have h := goodB_ok compactBand [block11] p11 (4) (-4) single11
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end11]
  exact suffix12
theorem suffix10 : Good compactBand [block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p10 (-4) (-4) := by
  have h := goodB_ok compactBand [block10] p10 (-4) (-4) single10
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end10]
  exact suffix11
theorem suffix9 : Good compactBand [block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p9 (-4) (-4) := by
  have h := goodB_ok compactBand [block9] p9 (-4) (-4) single9
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end9]
  exact suffix10
theorem suffix8 : Good compactBand [block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p8 (-4) (4) := by
  have h := goodB_ok compactBand [block8] p8 (-4) (4) single8
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end8]
  exact suffix9
theorem suffix7 : Good compactBand [block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p7 (-4) (4) := by
  have h := goodB_ok compactBand [block7] p7 (-4) (4) single7
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end7]
  exact suffix8
theorem suffix6 : Good compactBand [block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p6 (4) (4) := by
  have h := goodB_ok compactBand [block6] p6 (4) (4) single6
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end6]
  exact suffix7
theorem suffix5 : Good compactBand [block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p5 (4) (4) := by
  have h := goodB_ok compactBand [block5] p5 (4) (4) single5
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end5]
  exact suffix6
theorem suffix4 : Good compactBand [block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p4 (4) (-4) := by
  have h := goodB_ok compactBand [block4] p4 (4) (-4) single4
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end4]
  exact suffix5
theorem suffix3 : Good compactBand [block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p3 (4) (-4) := by
  have h := goodB_ok compactBand [block3] p3 (4) (-4) single3
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end3]
  exact suffix4
theorem suffix2 : Good compactBand [block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p2 (-4) (-4) := by
  have h := goodB_ok compactBand [block2] p2 (-4) (-4) single2
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end2]
  exact suffix3
theorem suffix1 : Good compactBand [block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p1 (-4) (-4) := by
  have h := goodB_ok compactBand [block1] p1 (-4) (-4) single1
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end1]
  exact suffix2
theorem suffix0 : Good compactBand [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31] p0 (-4) (4) := by
  have h := goodB_ok compactBand [block0] p0 (-4) (4) single0
  simp only [Good] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [end0]
  exact suffix1
def compactPose := p0
theorem compact_geometry : Good compactBand compactBlocks compactPose (-4) 4 := suffix0
theorem compact_drift : drift compactBlocks (-4) 4 = (-4,4) := by decide
theorem compact_closes : endPose (word compactBlocks 0) compactPose = compactPose.shift (-4) 4 := by
  simp only [compactBlocks, compactPose, word, endPose_append, end0, end1, end2, end3, end4, end5, end6, end7, end8, end9, end10, end11, end12, end13, end14, end15, end16, end17, end18, end19, end20, end21, end22, end23, end24, end25, end26, end27, end28, end29, end30, end31, endPose]
  decide
theorem compact_breaks : Breaks compactBlocks := by apply breaksB_ok; decide
#print axioms compact_geometry
#print axioms compact_closes
#print axioms compact_breaks
end LangtonAnt
