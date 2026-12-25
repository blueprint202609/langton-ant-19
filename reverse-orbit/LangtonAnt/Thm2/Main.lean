import LangtonAnt.Thm2.All
import LangtonAnt.Thm2.Scan
import LangtonAnt.Thm2.Merge
/-!
# Theorem 2 (2)

The reverse orbit of the second 19-cell board contains, for every `k` from 19 to 1614, a deletion-critical board with
exactly `k` black squares.
-/
set_option maxRecDepth 1000000
namespace Langton.Thm2

/-- the board of the theorem is the one that enters the same spiral as the published board (`same_spiral`) -/
theorem cellsB_eq : cellsB = boardB := by decide +kernel

theorem labs_bits : ((List.range last).all fun l =>
    !(Nat.beq (Nat.land 1 (Nat.shiftRight G (l + 1))) 1) || Nat.beq (Nat.land 1 (Nat.shiftRight (bitsOf labs) (l + 1))) 1) = true := by
  decide +kernel

theorem marks {l : Nat} (hl : l < last) (hG : G.testBit (l + 1) = true) :
    Highway (erase (rev (l + 1) s0) (rev (l + 1) s0).x (rev (l + 1) s0).y) := by
  have h1 := List.all_eq_true.1 labs_bits l (List.mem_range.2 hl)
  rw [land_one, land_one, hG] at h1
  have hm : l + 1 ∈ labs := by
    apply mem_of_bitsOf
    cases hb : (bitsOf labs).testBit (l + 1)
    · rw [hb] at h1; cases h1
    · rfl
  refine all_good ?_ _ hm
  have h2 := ((rel0.safe (by decide +kernel)).mono (m' := 0 + 1) (by omega)).flip
  exact (show Walk0.n0 = N0 from rfl) ▸ h2

theorem picks : ((List.range 1596).all fun i =>
    (fun n => Nat.beq (Nat.land 1 (Nat.shiftRight nb n)) 1 && (Nat.ble n last && Nat.beq (Nat.mod (Nat.shiftRight sz (Nat.mul 11 n)) 2048) (i + 19)))
      (Nat.mod (Nat.shiftRight pk (Nat.mul 14 i)) 16384)) = true := by decide +kernel

/-- **Theorem 2 (2).**  For every `k` from 19 to 1614 some board of the reverse orbit has exactly `k` black squares,
and erasing any single one of them leads to the standard highway. -/
theorem critical_sizes (k : Nat) (hk : 19 ≤ k ∧ k ≤ 1614) : ∃ n, HasBlack k (rev n s0) ∧ Critical (rev n s0) := by
  have h1 := List.all_eq_true.1 picks (k - 19) (List.mem_range.2 (by omega))
  generalize Nat.mod (Nat.shiftRight pk (Nat.mul 14 (k - 19))) 16384 = n at h1
  simp only [Bool.and_eq_true] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  have h2 := Nat.le_of_ble_eq_true h2
  obtain ⟨lab, h4, h5⟩ := labs_at h2
  simp only [f, h1, cond_true, Bool.and_eq_true] at h5
  obtain ⟨h5, h6⟩ := h5
  have h5 := Nat.eq_of_beq_eq_true h5
  have h6 := Nat.eq_of_beq_eq_true h6
  have h3 := Nat.eq_of_beq_eq_true h3
  refine ⟨n, ?_, critical_of_lab h4 (good_of_countP h5) (fun u v h => seeds h) (fun l hl hG => marks (by omega) hG)⟩
  obtain ⟨l, g1, g2, g3⟩ := h4.hasBlack
  rw [show k = lab.length by omega]
  exact ⟨l, g1, g2, fun a c => by rw [rev_black]; exact g3 a c⟩

end Langton.Thm2

#print axioms Langton.Thm2.critical_sizes
#print axioms Langton.Thm2.same_spiral
