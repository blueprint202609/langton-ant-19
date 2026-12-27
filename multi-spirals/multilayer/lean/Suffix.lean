import Std
namespace CyclicAnt

/-- An unknown event at lift z occurs earlier than a fixed event at g
    exactly when it belongs to the indicated suffix of odd footprints. -/
theorem threshold (z g : Int) (earlier : Bool) :
    (-z < g ∨ (-z = g ∧ earlier = true)) ↔
      -g + (if earlier then 0 else 1) ≤ z := by
  cases earlier <;> simp <;> omega

/-- Adjacent suffix values recover the odd footprint of a cell. -/
theorem terminal_shift (background s0 s1 other : Bool) :
    ((background ^^ other ^^ s1) ^^ (s0 ^^ s1)) =
      (background ^^ other ^^ s0) := by
  cases background <;> cases s0 <;> cases s1 <;> cases other <;> decide

/-- Adding two adjacent opposite lift bits changes exactly one strict suffix. -/
theorem dipole (t k : Nat) :
    ((decide (t ≤ k) : Bool) ^^ decide (t ≤ k+1)) = decide (t = k+1) := by
  by_cases a : t ≤ k
  · have b : t ≤ k+1 := by omega
    have c : t ≠ k+1 := by omega
    simp [a,b,c]
  · by_cases b : t ≤ k+1
    · have c : t=k+1 := by omega
      simp [a,b,c]
    · have c : t≠k+1 := by omega
      simp [a,b,c]

/-- In an alternating horizontal/vertical walk, the parity of the
    number of visits to class k in the fixed four-class cycle. -/
def cycleParity (L k : Nat) : Bool :=
  decide ((L/4 + if k < L%4 then 1 else 0)%2 = 1)

/-- Three independent linear relations between the four parity classes,
    independent of the number of complete 4-step cycles. -/
theorem cycle_relative_parity (L k : Nat) :
    cycleParity L k ^^ cycleParity L 0 =
    ((decide (k < L%4) : Bool) ^^ decide (0 < L%4)) := by
  unfold cycleParity
  by_cases h : k<L%4 <;> by_cases g : 0<L%4 <;>
    by_cases p : L/4%2=1 <;> simp [h,g,p] <;> omega

#print axioms threshold
#print axioms terminal_shift
#print axioms dipole
#print axioms cycle_relative_parity
end CyclicAnt
