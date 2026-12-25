import LangtonAnt.Design.Exists
import LangtonAnt.Spiral.Laps
/-!
# Theorem 4: which rings of parts are spirals, and the values of the limit
-/
set_option maxRecDepth 100000
namespace Langton
open Design

/-- **Which rings of parts belong to a spiral.**  For a list `P` of parts of the table with four corners there is a finite
board whose ant ends up in a spiral with the parts `P` if and only if `P` satisfies the conditions 2 and 3. -/
theorem ring_iff {P : List Part} (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) :
    (∃ s, Unit4 (hdg s) ∧ (∃ k, HasBlack k s) ∧ Spiral s P) ↔ Closes P ∧ Ordered P := by
  constructor
  · rintro ⟨s, h1, _, h3⟩; exact propositionB h1 h3
  · rintro ⟨h1, h2⟩; exact spiral_exists hP h4 h1 h2

/-- joints `J` in front of a ring that begins with parts in the right order -/
theorem ordered_J (x : Nat) (Q : List Part) (h0 : 0 < Q.length)
    (h1 : ∀ j, j < Q.length → (Q.getD j alpha).corner = false → j + 1 < Q.length ∧ (Q.getD j alpha).speed ≤ (Q.getD (j + 1) alpha).speed)
    (h2 : ∀ j, j < Q.length → 0 ≤ (Q.getD j alpha).speed) : Ordered (List.replicate x J ++ Q) := by
  have hJ : J.speed = 0 := by decide +kernel
  have hlen : (List.replicate x J ++ Q).length = x + Q.length := by simp
  have hl : ∀ n, n % (x + Q.length) < x → nth (List.replicate x J ++ Q) n = J := by
    intro n hn
    unfold nth
    rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hn), List.getElem?_replicate, if_pos hn]; rfl
  have hr : ∀ n, x ≤ n % (x + Q.length) → nth (List.replicate x J ++ Q) n = Q.getD (n % (x + Q.length) - x) alpha := by
    intro n hn
    unfold nth
    rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using hn), List.length_replicate, List.getD_eq_getElem?_getD]
  have hs : ∀ n, 0 ≤ (nth (List.replicate x J ++ Q) n).speed := by
    intro n
    have hn := Nat.mod_lt n (show 0 < x + Q.length by omega)
    by_cases h : n % (x + Q.length) < x
    · rw [hl n h, hJ]; decide
    · rw [hr n (by omega)]; exact h2 _ (by omega)
  intro i hi
  have hn := Nat.mod_lt i (show 0 < x + Q.length by omega)
  by_cases h : i % (x + Q.length) < x
  · rw [hl i h, hJ]; exact hs _
  · rw [hr i (by omega)] at hi ⊢
    obtain ⟨a1, a2⟩ := h1 _ (by omega) hi
    have e : (i + 1) % (x + Q.length) = i % (x + Q.length) + 1 := by
      rw [Nat.add_mod]
      by_cases h3 : x + Q.length = 1
      · omega
      · rw [Nat.mod_eq_of_lt (show 1 < x + Q.length by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hr (i + 1) (by omega), e, show i % (x + Q.length) + 1 - x = i % (x + Q.length) - x + 1 by omega]
    exact a2

/-- `J` joints: `J₀ = 2m + 1`, `J₁ = 1`, no `N` -/
theorem fam1 (m : Nat) : Closes (ringJN (List.replicate (2 * m + 1) false) [false] [] []) ∧ Ordered (ringJN (List.replicate (2 * m + 1) false) [false] [] []) := by
  constructor
  · rw [closes_iff]; simp [nJ, nK, List.count_replicate]; omega
  · have e : ringJN (List.replicate (2 * m + 1) false) [false] [] [] = List.replicate (2 * m + 1) J ++ [alpha, J, alpha, alpha, alpha] := by
      simp [ringJN, sideJN]
    rw [e]; exact ordered_J _ _ (by decide) (by decide +kernel) (by decide +kernel)

/-- `J₀ = 2m`, `K₀ = 2` -/
theorem fam2 (m : Nat) : Closes (ringJN (List.replicate (2 * m) false ++ [true, true]) [] [] []) ∧ Ordered (ringJN (List.replicate (2 * m) false ++ [true, true]) [] [] []) := by
  constructor
  · rw [closes_iff]; simp [nJ, nK, List.count_replicate]; omega
  · have e : ringJN (List.replicate (2 * m) false ++ [true, true]) [] [] [] = List.replicate (2 * m) J ++ [N, N, alpha, alpha, alpha, alpha] := by
      simp [ringJN, sideJN]
    rw [e]; exact ordered_J _ _ (by decide) (by decide +kernel) (by decide +kernel)

/-- **The values of the limit.**  `lim B(t)/√t = g/16` occurs for a finite board whose ant ends up in a spiral with corners `α` and
joints `J`, `N` if and only if `g/16` is one of `19/2, 21/2, 23/2, …`. -/
theorem limit_values (g : Nat) :
    (∃ s, Unit4 (hdg s) ∧ (∃ k, HasBlack k s) ∧ (∃ l0 l1 l2 l3, Spiral s (ringJN l0 l1 l2 l3)) ∧ GrowsLike g s) ↔ ∃ m : Nat, g = 8 * (19 + 2 * m) := by
  constructor
  · rintro ⟨s, h1, ⟨k, h2⟩, ⟨l0, l1, l2, l3, h3⟩, h4⟩
    obtain ⟨a1, a2, a3, g', a4, a5, _⟩ := theorem3 h1 h2 h3
    obtain rfl : g = g' := h4.unique_tail a5 h2 h2 (p := 0) (p' := 0) fun _ => rfl
    have p0 : ∀ l : List Bool, 0 ≤ nK l ∧ 0 ≤ nJ l := fun l => ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
    have q0 := p0 l0; have q1 := p0 l1; have q2 := p0 l2; have q3 := p0 l3
    exact ⟨(g - 152) / 16, by omega⟩
  · rintro ⟨m, rfl⟩
    have key : ∀ l0 l1 l2 l3, Closes (ringJN l0 l1 l2 l3) ∧ Ordered (ringJN l0 l1 l2 l3) →
        (120 + 24 * (nK l0 + nK l1 + nK l2 + nK l3) + 16 * (nJ l0 + nJ l1 + nJ l2 + nJ l3) = ((8 * (19 + 2 * m) : Nat) : Int)) →
        ∃ s, Unit4 (hdg s) ∧ (∃ k, HasBlack k s) ∧ (∃ l0 l1 l2 l3, Spiral s (ringJN l0 l1 l2 l3)) ∧ GrowsLike (8 * (19 + 2 * m)) s := by
      intro l0 l1 l2 l3 h hg
      obtain ⟨s, h1, ⟨k, h2⟩, h3⟩ := (ring_iff (table_ring l0 l1 l2 l3) (corners_ring l0 l1 l2 l3)).2 h
      obtain ⟨_, _, _, g', a4, a5, _⟩ := theorem3 h1 h2 h3
      rw [hg] at a4
      rw [Int.ofNat.inj a4] at a5
      exact ⟨s, h1, ⟨k, h2⟩, ⟨l0, l1, l2, l3, h3⟩, a5⟩
    by_cases hm : m % 2 = 0
    · refine key _ _ _ _ (fam1 (m / 2)) ?_
      simp [nJ, nK, List.count_replicate]; omega
    · refine key _ _ _ _ (fam2 (m / 2)) ?_
      simp [nJ, nK, List.count_replicate]; omega

end Langton

#print axioms Langton.Design.design_spiral
#print axioms Langton.ring_iff
#print axioms Langton.limit_values
