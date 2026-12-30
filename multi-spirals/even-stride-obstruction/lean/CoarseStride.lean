import OddLayer
namespace OddLayer.CoarseStride

/-- Number of signed reads in all four coarse parity classes.
When read histories are legal after a refinement of these classes, this is
the number of black quotient cells left behind. -/
def residueMass (ls : List Layer) : Int :=
  totalCharge ls false false + totalCharge ls false true +
  totalCharge ls true false + totalCharge ls true true

def NonnegativeCoarse (ls : List Layer) : Prop :=
  ∀ a h : Bool, 0 ≤ totalCharge ls a h

/-- For an odd number of class-2 displacement words, either row contrast
has residue 2 mod 4. Nonnegative coarse masses therefore require at least
two units for each diagonal parity, irrespective of the finer lattice index. -/
theorem odd_classTwo_pair_mass (ls : List Layer) (h : Bool)
    (hs : ∀ l ∈ ls, RestoringEven l) (hn : NonnegativeCoarse ls)
    (ho : classTwoCount ls % 2 = 1) :
    2 ≤ totalCharge ls false h + totalCharge ls true h := by
  have hm := total_general_mod ls h hs
  have hc := total_class_mod ls hs
  have h0 := hn false h
  have h1 := hn true h
  omega

theorem odd_classTwo_at_least_four (ls : List Layer)
    (hs : ∀ l ∈ ls, RestoringEven l) (hn : NonnegativeCoarse ls)
    (ho : classTwoCount ls % 2 = 1) :
    4 ≤ residueMass ls := by
  have h0 := odd_classTwo_pair_mass ls false hs hn ho
  have h1 := odd_classTwo_pair_mass ls true hs hn ho
  unfold residueMass
  omega

def ClassTwoWall (l : Layer) : Prop :=
  RestoringEven l ∧ displacementClass l % 4 = 2

theorem all_classTwo_count (ls : List Layer) (hs : ∀ l ∈ ls, ClassTwoWall l) :
    classTwoCount ls = ls.length := by
  induction ls with
  | nil => rfl
  | cons l t ih =>
    have hl := (hs l (by simp)).2
    have ht := ih (fun x hx => hs x (by simp [hx]))
    simp [classTwoCount,hl,ht]
    omega

/-- Applies in particular to every stride s = 4k+2 with transverse period
an even number and complete initially-white bulk histories refining the
four parity classes. A clean odd-layer bulk is impossible. -/
theorem odd_stride_classTwo_at_least_four (ls : List Layer)
    (hs : ∀ l ∈ ls, ClassTwoWall l) (hn : NonnegativeCoarse ls)
    (ho : ls.length % 2 = 1) :
    4 ≤ residueMass ls := by
  apply odd_classTwo_at_least_four ls (fun l hl => (hs l hl).1) hn
  rw [all_classTwo_count ls hs]
  exact ho

/-- No extra assumptions about the fine ray chronology are hidden here:
a clean bulk has zero coarse charge in every class. -/
theorem no_clean_odd_classTwo (ls : List Layer)
    (hs : ∀ l ∈ ls, ClassTwoWall l)
    (hz : ∀ a h, totalCharge ls a h = 0) (ho : ls.length % 2 = 1) : False := by
  have hm := odd_stride_classTwo_at_least_four ls hs
    (fun a h => by rw [hz]; omega) ho
  unfold residueMass at hm
  rw [hz,hz,hz,hz] at hm
  omega


/-! A finer lattice may have more than four residue cells. They are sorted
into the four coarse parity classes and have final colour white or black. -/
structure FineCell where
  row : Bool
  phase : Bool
  black : Bool
  deriving Repr

def blackValue (b : Bool) : Int := if b then 1 else 0

def fineCharge : List FineCell → Bool → Bool → Int
  | [],_,_ => 0
  | c::t,a,h => (if c.row=a ∧ c.phase=h then blackValue c.black else 0) +
      fineCharge t a h

def blackCount : List FineCell→Int
  | [] => 0
  | c::t => blackValue c.black + blackCount t

theorem fine_nonneg (cs : List FineCell) (a h : Bool) : 0 ≤ fineCharge cs a h := by
  induction cs with
  | nil => simp [fineCharge]
  | cons c t ih =>
    rcases c with ⟨r,p,b⟩
    cases r <;> cases p <;> cases b <;> cases a <;> cases h <;>
      simp [fineCharge,blackValue] at * <;> omega

theorem fine_partition (cs : List FineCell) :
    fineCharge cs false false + fineCharge cs false true +
    fineCharge cs true false + fineCharge cs true true = blackCount cs := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    rcases c with ⟨r,p,b⟩
    cases r <;> cases p <;> cases b <;> simp [fineCharge,blackCount,blackValue] at * <;> omega

def RefinedBulk (ls : List Layer) (cs : List FineCell) : Prop :=
  ∀ a h, totalCharge ls a h = fineCharge cs a h

/-- If the full bulk has arbitrary many fine residue cells, each initially
white and described by its final colour, matching their signed counts to
the coarse history suffices: every odd class-two strip leaves ≥4 black
residue cells. There is no assumed upper bound on the fine lattice index. -/
theorem odd_refined_bulk_at_least_four (ls : List Layer) (cs : List FineCell)
    (hs : ∀ l ∈ ls, ClassTwoWall l) (hf : RefinedBulk ls cs)
    (ho : ls.length % 2 = 1) : 4 ≤ blackCount cs := by
  have hn : NonnegativeCoarse ls := by
    intro a h
    rw [hf]
    exact fine_nonneg cs a h
  have hm := odd_stride_classTwo_at_least_four ls hs hn ho
  unfold residueMass at hm
  rw [hf,hf,hf,hf,fine_partition] at hm
  exact hm

#print axioms odd_stride_classTwo_at_least_four
#print axioms no_clean_odd_classTwo
#print axioms odd_refined_bulk_at_least_four

end OddLayer.CoarseStride
