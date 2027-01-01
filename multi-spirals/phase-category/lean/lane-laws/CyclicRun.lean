import GuardedColumn
namespace CyclicRun
open GuardedColumn

def before (ls : List Nat) (j : Nat) : List Nat :=
  ls.filter (fun l => l < j)

def after (ls : List Nat) (j : Nat) : List Nat :=
  ls.filter (fun l => j < l)

def between (ls : List Nat) (j j' : Nat) : List Nat :=
  ls.filter (fun l => j < l && l < j')

def stripCount (ls : List Nat) (low high s : Nat) : Nat :=
  (s-1)*ls.length + (before ls low).length + (after ls high).length

theorem partition (ls : List Nat) (j : Nat) (h : ∀ x ∈ ls, x ≠ j) :
    (before ls j).length + (after ls j).length = ls.length := by
  induction ls with
  | nil => simp [before, after, between]
  | cons a ls ih =>
    have hn : a ≠ j := h a (by simp)
    have ht : ∀ x ∈ ls, x ≠ j := by
      intro x hx
      exact h x (by simp [hx])
    have z := ih ht
    by_cases h₁ : a < j
    · have h₂ : ¬ j < a := by omega
      simp [before, after, h₁, h₂] at z ⊢
      omega
    · have h₂ : j < a := by omega
      simp [before, after, h₁, h₂] at z ⊢
      omega

theorem between_partition (ls : List Nat) (j j' : Nat) (hj : j < j')
    (h : ∀ x ∈ ls, x ≠ j) :
    (before ls j').length = (before ls j).length + (between ls j j').length := by
  induction ls with
  | nil => simp [before, after, between]
  | cons a ls ih =>
    have hn : a ≠ j := h a (by simp)
    have ht : ∀ x ∈ ls, x ≠ j := by
      intro x hx
      exact h x (by simp [hx])
    have z := ih ht
    by_cases h₁ : a < j
    · have h₂ : ¬ j < a := by omega
      have h₃ : a < j' := by omega
      simp [before, between, h₁, h₂, h₃] at z ⊢
      omega
    · have h₂ : j < a := by omega
      by_cases h₃ : a < j'
      · simp [before, between, h₁, h₂, h₃] at z ⊢
        omega
      · simp [before, between, h₁, h₂, h₃] at z ⊢
        omega

theorem even_charge_list (xs : List Int)
    (h : ∀ x ∈ xs, x % 4 = 2) (zero : iSum xs = 0) :
    xs.length % 2 = 0 := by
  by_cases hn : xs.length % 2 = 0
  · exact hn
  · have odd : xs.length % 2 = 1 := by omega
    exact False.elim (odd_component_obstruction xs h odd zero)

theorem unit_strip_count (ls : List Nat) (j : Nat) (h : ∀ x ∈ ls, x ≠ j) :
    stripCount ls j j 1 = ls.length := by
  simpa [stripCount] using partition ls j h

-- Two full witness columns at separation two on the same frozen lane.
-- The strip contains exactly one column occurrence per moving lane.
theorem total_even (ls : List Nat) (j : Nat) (h : ∀ x ∈ ls, x ≠ j)
    (charges : List Int) (lengthEq : charges.length = stripCount ls j j 1)
    (cross : ∀ x ∈ charges, x % 4 = 2) (zero : iSum charges = 0) :
    ls.length % 2 = 0 := by
  have z := even_charge_list charges cross zero
  rwa [lengthEq, unit_strip_count ls j h] at z

-- For arbitrary two same-parity witness columns separated by 2*s > 0,
-- the interior contributes (s-1)*m, and the two end slices contribute
-- the lanes before the lower-ranked frozen read and after the higher.
theorem strip_parity (ls : List Nat) (lo hi s : Nat)
    (hhi : ∀ x ∈ ls, x ≠ hi) (hm : ls.length % 2 = 0)
    (hs : s > 0) :
    stripCount ls lo hi s % 2 =
      ((before ls lo).length + (before ls hi).length) % 2 := by
  have hpart := partition ls hi hhi
  have hev : ((s-1)*ls.length) % 2 = 0 := by
    rw [Nat.mul_mod, hm]
    simp
  unfold stripCount
  omega

theorem between_even (ls : List Nat) (j j' : Nat) (hj : j < j')
    (h : ∀ x ∈ ls, x ≠ j)
    (hpar : ((before ls j).length + (before ls j').length) % 2 = 0) :
    (between ls j j').length % 2 = 0 := by
  have z := between_partition ls j j' hj h
  omega

-- Either relative spatial order of the two frozen lanes is allowed.
theorem separated_strip_run_even (ls : List Nat) (j j' s : Nat) (hj : j < j')
    (h : ∀ x ∈ ls, x ≠ j) (h' : ∀ x ∈ ls, x ≠ j')
    (hm : ls.length % 2 = 0) (hs : s > 0)
    (charges : List Int)
    (lengthEq : charges.length = stripCount ls j j' s ∨
                charges.length = stripCount ls j' j s)
    (cross : ∀ x ∈ charges, x % 4 = 2) (zero : iSum charges = 0) :
    (between ls j j').length % 2 = 0 := by
  have z := even_charge_list charges cross zero
  apply between_even ls j j' hj h
  rcases lengthEq with he | he
  · rw [he, strip_parity ls j j' s h' hm hs] at z
    exact z
  · rw [he, strip_parity ls j' j s h hm hs] at z
    simpa [Nat.add_comm] using z

theorem same_column_run_even (ls : List Nat) (j j' : Nat)
    (charges : List Int) (lengthEq : charges.length = (between ls j j').length)
    (cross : ∀ x ∈ charges, x % 4 = 2) (zero : iSum charges = 0) :
    (between ls j j').length % 2 = 0 := by
  have z := even_charge_list charges cross zero
  simpa [lengthEq] using z

#print axioms total_even
#print axioms separated_strip_run_even
#print axioms same_column_run_even

end CyclicRun
