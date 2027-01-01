import GuardedColumn
import CyclicRun
import ColumnCertificate
namespace FrozenGap
open GuardedColumn

structure TaggedRead where
  left : Bool
  frozen : Bool
  deriving DecidableEq, Repr

def colors : List TaggedRead → List Bool
  | [] => []
  | r :: w => r.left :: colors w

def oldColors : List TaggedRead → List Bool
  | [] => []
  | r :: w => if r.frozen then r.left :: oldColors w else oldColors w

def newColors : List TaggedRead → List Bool
  | [] => []
  | r :: w => if r.frozen then newColors w else r.left :: newColors w

theorem signed_split (w : List TaggedRead) :
    signed (colors w) = signed (oldColors w) + signed (newColors w) := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    unfold colors oldColors newColors
    cases h : r.frozen <;> simp [h, signed, ih] <;> omega

-- Inhomogeneous version: the exact signed defect of the frozen
-- subsequence is transferred to the inserted readings.
theorem inserted_defect (s t : Bool) (w : List TaggedRead)
    (full : colorWord s (colors w) t) :
    signed (newColors w) = colorInt t - colorInt s - signed (oldColors w) := by
  have a := gap_charge s t (colors w) full
  have b := signed_split w
  omega

def gapDefect (prev next : Bool) : Int :=
  colorInt next - colorInt (!prev)

theorem gapDefect_bound (p q : Bool) :
    -1 ≤ gapDefect p q ∧ gapDefect p q ≤ 1 := by
  cases p <;> cases q <;> decide

theorem gapDefect_zero_iff (p q : Bool) :
    gapDefect p q = 0 ↔ p ≠ q := by
  cases p <;> cases q <;> decide

-- Full and frozen consecutive subsequences have the same boundary
-- colors, so inserted visits have net signed charge zero.
theorem inserted_zero (s t : Bool) (w : List TaggedRead)
    (full : colorWord s (colors w) t)
    (old : colorWord s (oldColors w) t) :
    signed (newColors w) = 0 := by
  have a := gap_charge s t (colors w) full
  have b := gap_charge s t (oldColors w) old
  have c := signed_split w
  omega

theorem iSum_append (xs ys : List Int) :
    iSum (xs ++ ys) = iSum xs + iSum ys := by
  induction xs with
  | nil => simp [iSum]
  | cons x xs ih => simp [iSum, ih]; omega

theorem weighted_signed (w : List Bool) (a : Int) :
    iSum (w.map (fun x => a * sign x)) = a * signed w := by
  induction w with
  | nil => simp [iSum, signed]
  | cons x xs ih =>
    simp [iSum, signed, ih, Int.mul_add]

structure Block where
  startColor : Bool
  endColor : Bool
  weight : Int
  reads : List TaggedRead
  deriving Repr

def Block.legal (b : Block) : Prop :=
  colorWord b.startColor (colors b.reads) b.endColor ∧
  colorWord b.startColor (oldColors b.reads) b.endColor

def Block.contributions (b : Block) : List Int :=
  (newColors b.reads).map (fun x => b.weight * sign x)

theorem block_zero (b : Block) (hb : b.legal) :
    iSum b.contributions = 0 := by
  obtain ⟨h1,h2⟩ := hb
  simp only [Block.contributions, weighted_signed, inserted_zero _ _ _ h1 h2, Int.mul_zero]

def flatten {α : Type} : List (List α) → List α
  | [] => []
  | xs :: xss => xs ++ flatten xss

theorem blocks_zero (bs : List Block) (h : ∀ b ∈ bs, b.legal) :
    iSum (flatten (bs.map Block.contributions)) = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht : ∀ x ∈ bs, x.legal := by
      intro x hx
      exact h x (by simp [hx])
    simp [flatten, iSum_append, block_zero b hb, ih ht]

inductive Rearrange : List Int → List Int → Prop
  | nil : Rearrange [] []
  | cons (x : Int) {xs ys : List Int} : Rearrange xs ys → Rearrange (x :: xs) (x :: ys)
  | swap (x y : Int) (xs : List Int) : Rearrange (x :: y :: xs) (y :: x :: xs)
  | trans {xs ys zs : List Int} : Rearrange xs ys → Rearrange ys zs → Rearrange xs zs

theorem iSum_perm (xs ys : List Int) (h : Rearrange xs ys) :
    iSum xs = iSum ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [iSum, ih]
  | swap x y xs => simp [iSum]; omega
  | trans h1 h2 h3 h4 => exact h3.trans h4

theorem iSum_flatten (xs : List (List Int)) :
    iSum (flatten xs) = iSum (xs.map iSum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flatten, iSum_append, ih, iSum]

-- Exact change of grouping: rays versus (lane, column) pairs. If each
-- column group is a transverse crossing charge then the number of
-- column groups in the frozen strip is even. Perm explicitly records
-- that every reading is included exactly once.
theorem even_crossing_strip
    (bs : List Block) (cols : List (List Int))
    (h : ∀ b ∈ bs, b.legal)
    (sameReads : Rearrange (flatten (bs.map Block.contributions)) (flatten cols))
    (hcross : ∀ c ∈ cols, iSum c % 4 = 2) :
    cols.length % 2 = 0 := by
  have a := blocks_zero bs h
  have b := iSum_perm _ _ sameReads
  have c := iSum_flatten cols
  have z : iSum (cols.map iSum) = 0 := by omega
  have hp : ∀ x ∈ cols.map iSum, x % 4 = 2 := by
    intro x hx
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
    subst x
    exact hcross y hy
  have r := CyclicRun.even_charge_list (cols.map iSum) hp z
  simpa using r

-- The exact standard V word has three entire transverse columns of
-- frozen readings. The footprint is invariant under translation and
-- four-step angular repetition.
def fullColumn (u : Int) : Bool :=
  (List.range 4).all (fun k =>
    (ColumnCertificate.traceV 0 1 3 0 0 ColumnCertificate.V).any
      (fun r => r.u == u && r.k == k))

theorem V_full_columns : ([-3,-2,-1] : List Int).all fullColumn = true := by decide

#print axioms inserted_defect
#print axioms gapDefect_bound
#print axioms gapDefect_zero_iff
#print axioms inserted_zero
#print axioms even_crossing_strip
#print axioms V_full_columns

end FrozenGap
