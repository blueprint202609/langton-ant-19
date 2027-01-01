import FrozenGap
namespace CyclicStripTheorem
open GuardedColumn CyclicRun FrozenGap

abbrev LaneColumn := Nat × Int

def inner (ls : List Nat) (u : Int) : Nat → List LaneColumn
  | 0 => []
  | n+1 => ls.map (fun l => (l,u)) ++ inner ls (u+2) n

theorem innerLength (ls : List Nat) (u : Int) (n : Nat) :
    (inner ls u n).length = n*ls.length := by
  induction n generalizing u with
  | zero => simp [inner]
  | succ n ih =>
    simp [inner, ih, Nat.succ_mul, Nat.add_comm]

-- Exact list of all moving (lane,column) pairs between two frozen
-- read keys of the same column parity, separated by 2*s.
def stripNodes (ls : List Nat) (jlo jhi : Nat) (u : Int) (s : Nat) :
    List LaneColumn :=
  inner ls (u+2) (s-1) ++
  (before ls jlo).map (fun l => (l,u)) ++
  (after ls jhi).map (fun l => (l,u+2*(s : Int)))

theorem stripNodesLength (ls : List Nat) (jlo jhi : Nat) (u : Int) (s : Nat) :
    (stripNodes ls jlo jhi u s).length = stripCount ls jlo jhi s := by
  simp [stripNodes, stripCount, innerLength, Nat.add_assoc]

structure Strip where
  blocks : List Block
  columns : List (List Int)
  deriving Repr

def Strip.valid (s : Strip) : Prop :=
  (∀ b ∈ s.blocks, b.legal) ∧
  Rearrange (flatten (s.blocks.map Block.contributions)) (flatten s.columns) ∧
  (∀ c ∈ s.columns, iSum c % 4 = 2)

theorem stripEven (s : Strip) (h : s.valid) : s.columns.length % 2 = 0 := by
  obtain ⟨a,b,c⟩ := h
  exact even_crossing_strip s.blocks s.columns a b c

-- One frozen lane has both witness columns separated by two; its strip
-- contains one column occurrence per transverse moving lane.
theorem totalTransverseEven (ls : List Nat) (j : Nat) (u : Int)
    (h : ∀ x ∈ ls, x ≠ j) (s : Strip) (valid : s.valid)
    (cover : s.columns.length = (stripNodes ls j j u 1).length) :
    ls.length % 2 = 0 := by
  have z := stripEven s valid
  rwa [cover, stripNodesLength, unit_strip_count ls j h] at z

-- Two frozen lanes, arbitrary spatial ordering of their witness columns.
-- No path length or path width bound appears in valid.
theorem innerRunEven (ls : List Nat) (j j' : Nat) (u : Int) (dist : Nat)
    (hj : j < j') (h : ∀ x ∈ ls, x ≠ j) (h' : ∀ x ∈ ls, x ≠ j')
    (totalEven : ls.length % 2 = 0) (positive : dist > 0)
    (s : Strip) (valid : s.valid)
    (cover : s.columns.length = (stripNodes ls j j' u dist).length ∨
             s.columns.length = (stripNodes ls j' j u dist).length) :
    (between ls j j').length % 2 = 0 := by
  have z := stripEven s valid
  apply between_even ls j j' hj h
  rcases cover with he | he
  · rw [he, stripNodesLength, strip_parity ls j j' dist h' totalEven positive] at z
    exact z
  · rw [he, stripNodesLength, strip_parity ls j' j dist h totalEven positive] at z
    simpa [Nat.add_comm] using z

theorem sameColumnEven (ls : List Nat) (j j' : Nat)
    (s : Strip) (valid : s.valid)
    (cover : s.columns.length = (between ls j j').length) :
    (between ls j j').length % 2 = 0 := by
  have z := stripEven s valid
  rwa [cover] at z

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem evenSum (xs : List Nat) (h : ∀ x ∈ xs, x % 2 = 0) :
    sumNat xs % 2 = 0 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, x % 2 = 0 := by
      intro x hx
      exact h x (by simp [hx])
    have z := ih ht
    simp only [sumNat]
    omega

theorem outerCyclicRunEven (innerRuns : List Nat) (outerRun : Nat)
    (h : ∀ x ∈ innerRuns, x % 2 = 0)
    (totalEven : (sumNat innerRuns + outerRun) % 2 = 0) :
    outerRun % 2 = 0 := by
  have z := evenSum innerRuns h
  omega

#print axioms stripNodesLength
#print axioms totalTransverseEven
#print axioms innerRunEven
#print axioms sameColumnEven
#print axioms outerCyclicRunEven

end CyclicStripTheorem
