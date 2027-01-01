import Lean
namespace R5InverseSpacing
-- Adjacent gap changes for the fixed right component and its exact
-- reflected inverse, after arbitrary legal diagonal translations.
theorem displacement_total (d1 d2 d3 d4 d5 : Int)
    (h12 : d2-d1 ≤ -489) (h45 : d5-d4 ≥ 489) :
    d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs ≥ 978 := by omega
theorem some_large_displacement (d1 d2 : Int)
    (h : d2-d1 ≤ -489) : d1.natAbs ≥ 245 ∨ d2.natAbs ≥ 245 := by omega
theorem relaxed_sharp :
    let d1 : Int := 257
    let d2 : Int := -232
    let d3 : Int := 0
    let d4 : Int := -232
    let d5 : Int := 257
    d2-d1 ≤ -489 ∧ d3-d2 ≥ 232 ∧ d4-d3 ≤ -232 ∧ d5-d4 ≥ 489 ∧
    d1.natAbs+d2.natAbs+d3.natAbs+d4.natAbs+d5.natAbs = 978 := by decide
#print axioms displacement_total
#print axioms some_large_displacement
#print axioms relaxed_sharp
end R5InverseSpacing
