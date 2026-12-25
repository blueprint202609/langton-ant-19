import LangtonAnt.Thm1.Main
import LangtonAnt.Thm2.Main
/-!
# The statements

Only the statements are collected here; the proofs are in the other files.
To know what is claimed, read this file and `Defs.lean`, which defines the rule of the ant (`step`), one step
backwards (`back`, `rev`), the standard highway (`Highway`), deletion-critical boards (`Critical`) and the number of
black squares (`HasBlack`).  `true` means black and left, `false` means white and right.
-/
set_option maxRecDepth 1000000
namespace Langton.Overview
open Langton

/-- The order in which the squares are listed does not matter. -/
theorem startOf_perm {l l' : List (Int × Int)} (h : l.Perm l') : startOf l = startOf l' := by
  unfold startOf; congr 1; funext a c
  apply Bool.eq_iff_iff.2
  rw [List.contains_iff_mem, List.contains_iff_mem]; exact h.mem_iff

/-- board a: the published 19-cell board (`cells19.txt`) -/
def board19a : List (Int × Int) :=
  [(0, 6), (1, -2), (1, 1), (1, 2), (1, 5), (1, 7), (2, -5), (5, 6), (5, 13), (6, -2),
   (6, 10), (6, 13), (7, 0), (7, 12), (8, 0), (8, 11), (9, 1), (10, 2), (10, 3)]

/-- the board with `(1, 2)`, `(6, 10)` replaced by `(-1, 2)`, `(4, 10)` (board e in `six-boards/`) -/
def board19e : List (Int × Int) :=
  [(-1, 2), (0, 6), (1, -2), (1, 1), (1, 5), (1, 7), (2, -5), (4, 10), (5, 6), (5, 13),
   (6, -2), (6, 13), (7, 0), (7, 12), (8, 0), (8, 11), (9, 1), (10, 2), (10, 3)]

/-- **Theorem 1.**  The reverse orbit of board a contains a deletion-critical board with exactly `k` black squares
if and only if `19 ≤ k ≤ 87`. -/
theorem theorem1 (k : Nat) :
    (∃ n, HasBlack k (rev n (startOf board19a)) ∧ Critical (rev n (startOf board19a))) ↔ 19 ≤ k ∧ k ≤ 87 := by
  have e : startOf board19a = Thm1.s0 := startOf_perm (by decide +kernel)
  rw [e]; exact Thm1.critical_sizes k

/-- **Theorem 2 (1).**  From time 1978 on, the turns from board e are for ever those from board a, 32 steps later. -/
theorem theorem2_1 (t : Nat) (h : 1978 ≤ t) : turnAt (startOf board19e) t = turnAt (startOf board19a) (t + 32) := by
  have e1 : startOf board19a = startOf Thm2.boardA := startOf_perm (by decide +kernel)
  have e2 : startOf board19e = startOf Thm2.boardB := startOf_perm (by decide +kernel)
  rw [e1, e2]; exact Thm2.same_spiral t h

/-- **Theorem 2 (2).**  For every `k` from 19 to 1614 the reverse orbit of board e contains a deletion-critical board
with exactly `k` black squares.  (The computation stops at 1614; nothing is claimed beyond it.) -/
theorem theorem2_2 (k : Nat) (hk : 19 ≤ k ∧ k ≤ 1614) :
    ∃ n, HasBlack k (rev n (startOf board19e)) ∧ Critical (rev n (startOf board19e)) := by
  have e : startOf board19e = Thm2.s0 := startOf_perm (by decide +kernel)
  rw [e]; exact Thm2.critical_sizes k hk

end Langton.Overview

#print axioms Langton.Overview.theorem1
#print axioms Langton.Overview.theorem2_1
#print axioms Langton.Overview.theorem2_2
