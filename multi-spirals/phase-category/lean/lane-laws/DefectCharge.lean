import GuardedColumn
namespace DefectCharge
open GuardedColumn

def nNonzero : List Int → Nat
  | [] => 0
  | x :: xs => (if x == 0 then 0 else 1) + nNonzero xs

theorem sumBound (xs : List Int)
    (h : ∀ x ∈ xs, -1 ≤ x ∧ x ≤ 1) :
    -(nNonzero xs : Int) ≤ iSum xs ∧ iSum xs ≤ (nNonzero xs : Int) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, -1 ≤ y ∧ y ≤ 1 := by
      intro y hy
      exact h y (by simp [hy])
    have z := ih ht
    by_cases he : x = 0
    · simp [nNonzero, iSum, he]
      exact z
    · simp [nNonzero, iSum, he, Int.ofNat_add]
      omega

theorem minimum_two_defects (xs : List Int)
    (h : ∀ x ∈ xs, -1 ≤ x ∧ x ≤ 1)
    (charge : iSum xs % 4 = 2) :
    2 ≤ nNonzero xs := by
  have z := sumBound xs h
  omega

#print axioms sumBound
#print axioms minimum_two_defects
end DefectCharge
