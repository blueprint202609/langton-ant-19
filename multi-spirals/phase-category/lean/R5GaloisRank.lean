import Lean
namespace R5GaloisRank
abbrev Rank := Fin 5
abbrev Perm := Rank → Rank
def unit : Perm := fun i => i
def oldRight : Perm := fun i =>
  if i.val == 1 then 2 else if i.val == 2 then 1 else
  if i.val == 3 then 4 else if i.val == 4 then 3 else 0
def newRight : Perm := fun i =>
  if i.val == 0 then 1 else if i.val == 1 then 0 else
  if i.val == 2 then 3 else if i.val == 3 then 2 else 4
def comp (a b : Perm) : Perm := fun i => b (a i)
def wordPerm : List Bool → Perm
  | [] => unit
  | b::bs => comp (if b then oldRight else unit) (wordPerm bs)
theorem old_fixed : oldRight 0 = 0 := by decide
theorem word_fixed (w : List Bool) : wordPerm w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [wordPerm,comp,unit,oldRight,ih]
def iterate (p : Perm) : Nat → Rank → Rank
  | 0, i => i
  | n+1,i => p (iterate p n i)
theorem fixed_iterate (p : Perm) (h : p 0 = 0) (n : Nat) :
    iterate p n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate,ih,h]
theorem old_catalog_not_transitive (w : List Bool) :
    ¬ ∃ n : Nat, iterate (wordPerm w) n 0 = 1 := by
  intro h
  rcases h with ⟨n,hn⟩
  rw [fixed_iterate _ (word_fixed w)] at hn
  contradiction
theorem new_cycle :
  (List.range 5).map (fun n => (iterate (comp oldRight newRight) n 0).val) =
    [0,1,3,4,2] := by decide
theorem new_cycle_closes : iterate (comp oldRight newRight) 5 0 = 0 := by decide
-- Strip orientation phase. Translating all ports preserves relative u mod 4
-- and changes only a common phase. Compare sorted rank, not arbitrary labels.
abbrev Ph := Nat × Nat
def translate (d r : Nat) (p : Ph) : Ph :=
  ((p.1+d)%4, (p.2+r)%2)
def mismatches (a b : List Ph) : Nat :=
  ((a.zip b).filter (fun q => q.1 != q.2)).length
def shifts : List (Nat × Nat) := [(0,0),(0,1),(2,0),(2,1)]
def costs (a b : List Ph) : List Nat :=
  shifts.map (fun q => mismatches (a.map (translate q.1 q.2)) b)
def lOut0 : List Ph := [(0,0),(0,1),(0,0),(2,0),(0,0)]
def lOut1 : List Ph := [(2,1),(0,1),(0,0),(2,0),(0,0)]
def rIn : List Ph := [(0,0),(2,0),(2,0),(0,1),(0,0)]
def rOut : List Ph := [(3,0),(3,1),(1,1),(1,1),(3,1)]
def lIn0 : List Ph := [(1,1),(3,1),(1,0),(3,0),(1,1)]
def lIn1 : List Ph := [(3,0),(3,1),(1,0),(3,0),(1,1)]
theorem left_right_phase_cost : (costs lOut0 rIn).all (· ≥ 2) &&
    (costs lOut1 rIn).all (· ≥ 2) = true := by decide
theorem right_left_phase_cost : (costs rOut lIn0).all (· ≥ 3) &&
    (costs rOut lIn1).all (· ≥ 3) = true := by decide
#print axioms word_fixed
#print axioms old_catalog_not_transitive
#print axioms new_cycle
#print axioms new_cycle_closes
#print axioms left_right_phase_cost
#print axioms right_left_phase_cost
end R5GaloisRank
