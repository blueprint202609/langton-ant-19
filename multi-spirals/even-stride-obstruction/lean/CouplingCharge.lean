import StrideFour
namespace CouplingCharge
open StrideFour

def zero1 (i : Nat) (b : Bool) : Prop :=
  (coeff 0 i * OddLayer.sign b)%4=0 ∧
  (coeff 1 i * OddLayer.sign b)%4=0 ∧
  (coeff 2 i * OddLayer.sign b)%4=0 ∧
  (coeff 3 i * OddLayer.sign b)%4=0

def zero2 (i j : Nat) (a b : Bool) : Prop :=
  (coeff 0 i * OddLayer.sign a + coeff 0 j * OddLayer.sign b)%4=0 ∧
  (coeff 1 i * OddLayer.sign a + coeff 1 j * OddLayer.sign b)%4=0 ∧
  (coeff 2 i * OddLayer.sign a + coeff 2 j * OddLayer.sign b)%4=0 ∧
  (coeff 3 i * OddLayer.sign a + coeff 3 j * OddLayer.sign b)%4=0

theorem no_single (i : Nat) (hi : i<8) (b : Bool) : ¬ zero1 i b := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> unfold zero1 <;> decide

theorem pair_cancel (i j : Nat) (hi : i<8) (hj : j<8) (a b : Bool) :
    zero2 i j a b → i=j ∧ a≠b := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  have k : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases a <;> cases b <;> unfold zero2 <;> decide

#print axioms no_single
#print axioms pair_cancel
end CouplingCharge
