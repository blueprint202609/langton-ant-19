import Lean
namespace R5PhaseChargeQuotient
-- Eliminate the diagonal-shift direction H = <(1,1,-1,-1)>.
def Q (a b c d : Int) : Int × Int × Int :=
  ((b-a)%4,(c+a)%4,(d+a)%4)
theorem diagonal_shift_kernel (a b c d k : Int) :
    Q (a+k) (b+k) (c-k) (d-k) = Q a b c d := by
  simp only [Q]
  congr 2 <;> omega
theorem zero_iff_diagonal (a b c d : Int) :
    Q a b c d = (0,0,0) ↔
      b%4=a%4 ∧ c%4=(-a)%4 ∧ d%4=(-a)%4 := by
  simp only [Q, Prod.mk.injEq]
  omega
-- a is difference of high angular phase counts, b difference of odd
-- normal-coordinate counts, for any number of same-heading bands.
def northDiff (a b : Int) : Int × Int × Int :=
  ((2*a-b)%4,(-b)%4,(2*a-2*b)%4)
def eastDiff (a b : Int) : Int × Int × Int :=
  ((2*a+b)%4,(2*a)%4,(-b)%4)
theorem north_neutral_iff (a b : Int) :
    northDiff a b = (0,0,0) ↔ a%2=0 ∧ b%4=0 := by
  simp only [northDiff,Prod.mk.injEq]
  omega
theorem east_neutral_iff (a b : Int) :
    eastDiff a b = (0,0,0) ↔ a%2=0 ∧ b%4=0 := by
  simp only [eastDiff,Prod.mk.injEq]
  omega
theorem nonzero_output_four (n : Nat) (hm : n % 4 = 0) (hn : n ≠ 0) : n ≥ 4 := by omega
-- Check all representative phase values against the linear formula.
def phaseN (a b : Int) : Int × Int × Int :=
  ((2+2*a-b)%4,(3-b)%4,(3+2*a-2*b)%4)
def phaseE (a b : Int) : Int × Int × Int :=
  ((1+2*a+b)%4,(1+2*a)%4,(3-b)%4)
theorem phaseN_table :
    [phaseN 0 0,phaseN 0 1,phaseN 1 0,phaseN 1 1] =
    [(2,3,3),(1,2,1),(0,3,1),(3,2,3)] := by decide
theorem phaseE_table :
    [phaseE 0 0,phaseE 0 1,phaseE 1 0,phaseE 1 1] =
    [(1,1,3),(2,1,2),(3,3,3),(0,3,2)] := by decide
#print axioms diagonal_shift_kernel
#print axioms zero_iff_diagonal
#print axioms north_neutral_iff
#print axioms east_neutral_iff
#print axioms nonzero_output_four
#print axioms phaseN_table
#print axioms phaseE_table
end R5PhaseChargeQuotient
