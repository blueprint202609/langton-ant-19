import LangtonAnt.Spiral.Laws
/-!
# Theorem 3 and proposition B

The rings here have four sides; on side `i` there are `Jᵢ` joints `J` and `Kᵢ` sideways joints `N`
(`k`), then the corner `α` (`s`).
-/
set_option maxRecDepth 100000
namespace Langton

/-- one side: a joint `N` for every `true`, a joint `J` for every `false`, then the corner -/
def sideJN (l : List Bool) : List Part := (l.map fun b => if b then N else J) ++ [alpha]

def ringJN (l0 l1 l2 l3 : List Bool) : List Part := sideJN l0 ++ sideJN l1 ++ sideJN l2 ++ sideJN l3

/-- number of joints `J`, number of sideways joints `N` -/
abbrev nJ (l : List Bool) : Int := l.count false
abbrev nK (l : List Bool) : Int := l.count true

theorem dJ : disp (J.w false) = ⟨0, 6⟩ ∧ rotn (J.w false) = ⟨1, 0⟩ := by decide +kernel
theorem dN : disp (N.w false) = ⟨-1, 9⟩ ∧ rotn (N.w false) = ⟨1, 0⟩ := by decide +kernel
theorem dA : disp (alpha.w false) = ⟨-8, 5⟩ ∧ rotn (alpha.w false) = ⟨0, 1⟩ := by decide +kernel

theorem n_cons (b : Bool) (l : List Bool) : nJ (b :: l) = nJ l + (if b then 0 else 1) ∧ nK (b :: l) = nK l + (if b then 1 else 0) := by
  cases b <;> simp [nJ, nK]

theorem charge_side (l : List Bool) (h : Pt) : charge (sideJN l) h
    = h.mul ⟨-nK l - 8, 6 * nJ l + 9 * nK l + 5⟩ ∧ rotP h (sideJN l) = h.mul ⟨0, 1⟩ := by
  induction l with
  | nil =>
    have e : sideJN [] = [alpha] := rfl
    rw [e]
    simp only [charge, rotP, List.foldl, dA, add_zero']
    exact ⟨rfl, trivial⟩
  | cons b l ih =>
    rw [(n_cons b l).1, (n_cons b l).2]
    generalize nJ l = a at *
    generalize nK l = c at *
    cases b
    · have e : sideJN (false :: l) = J :: sideJN l := rfl
      rw [e, charge, show rotP h (J :: sideJN l) = rotP (h.mul (rotn (J.w false))) (sideJN l) from rfl, dJ.1, dJ.2, mul_one', ih.1, ih.2]
      refine ⟨?_, rfl⟩
      apply Pt.ext' <;> simp only [Pt.add, Pt.mul, Bool.false_eq_true, if_false] <;> grind
    · have e : sideJN (true :: l) = N :: sideJN l := rfl
      rw [e, charge, show rotP h (N :: sideJN l) = rotP (h.mul (rotn (N.w false))) (sideJN l) from rfl, dN.1, dN.2, mul_one', ih.1, ih.2]
      refine ⟨?_, rfl⟩
      apply Pt.ext' <;> simp only [Pt.add, Pt.mul, if_true] <;> grind

theorem rotP_append (A B : List Part) (h : Pt) : rotP h (A ++ B) = rotP (rotP h A) B := by simp [rotP]

/-- condition 2 for these rings: the two congruences -/
theorem closes_iff (l0 l1 l2 l3 : List Bool) : Closes (ringJN l0 l1 l2 l3) ↔
    ((2 * (nJ l0 + nJ l2) + (nK l0 - nK l2) + (nK l3 - nK l1)) % 4 = 2 ∧
     (2 * (nJ l1 + nJ l3) + (nK l1 - nK l3) + (nK l0 - nK l2)) % 4 = 2) := by
  unfold Closes ringJN
  simp only [charge_append, rotP_append, (charge_side _ _).1, (charge_side _ _).2]
  simp only [Pt.add, Pt.mul]
  simp
  omega

/-- the same condition as it is written in the paper on rings -/
theorem closes_iff_rings (l0 l1 l2 l3 : List Bool) : Closes (ringJN l0 l1 l2 l3) ↔
    ((nK l0 + nK l2 - (nK l1 + nK l3)) % 2 = 0 ∧ (nK l1 + nK l3 - (nJ l0 + nJ l1 + nJ l2 + nJ l3)) % 2 = 0 ∧
     ((nK l2 + nK l3 - nK l0 - nK l1) + 2 * (nJ l3 - nJ l1)) % 4 = 2) := by
  rw [closes_iff]; omega

theorem corners_side (l : List Bool) : ((sideJN l).filter (·.corner)) = [alpha] := by
  unfold sideJN
  rw [List.filter_append]
  have : (l.map fun b => if b then N else J).filter (·.corner) = [] := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [List.filter_cons, ih] <;> rfl
  rw [this]; rfl

theorem corners_ring (l0 l1 l2 l3) : nCorners (ringJN l0 l1 l2 l3) = 4 := by
  simp only [nCorners, ringJN, List.filter_append, corners_side]; rfl

theorem table_ring (l0 l1 l2 l3) : ∀ p ∈ ringJN l0 l1 l2 l3, p ∈ table := by
  have hs : ∀ l, ∀ p ∈ sideJN l, p ∈ table := by
    intro l p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hp
      cases b <;> simp [table]
    · rcases List.mem_singleton.1 hp with rfl; simp [table]
  intro p hp
  simp only [ringJN, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp <;> exact hs _ p hp

theorem gain_side (l : List Bool) : lsum ((sideJN l).map Part.gain) = 30 + 24 * nK l + 16 * nJ l := by
  have g : J.gain = 16 ∧ N.gain = 24 ∧ alpha.gain = 30 := by decide +kernel
  induction l with
  | nil => rw [show sideJN [] = [alpha] from rfl]; simp [lsum, g, nJ, nK]
  | cons b l ih =>
    rw [(n_cons b l).1, (n_cons b l).2]
    cases b
    · rw [show sideJN (false :: l) = J :: sideJN l from rfl, List.map_cons, lsum, ih, g.1]; simp only [Bool.false_eq_true, if_false]; omega
    · rw [show sideJN (true :: l) = N :: sideJN l from rfl, List.map_cons, lsum, ih, g.2.1]; simp only [if_true]; omega

theorem gain_ring (l0 l1 l2 l3) : ringGain (ringJN l0 l1 l2 l3)
    = 120 + 24 * (nK l0 + nK l1 + nK l2 + nK l3) + 16 * (nJ l0 + nJ l1 + nJ l2 + nJ l3) := by
  simp only [ringGain, ringJN, List.map_append, lsum_append, gain_side]; omega

/-- **Theorem 3 (with §3.3).**  Let the ant start in a state `s` with finitely many black squares, and suppose that it
ends up in a spiral with `Jᵢ` joints and `Kᵢ` sideways joints on side `i`.  Then
* the two congruences hold,
* `K₀ + K₁ + K₂ + K₃` is even,
* two laps gain `g = 120 + 24 K + 16 J` black squares and `lim B(t)/√t = g/16 = (15 + 3K)/2 + J`,
* `g = 16 n + 8` for some `n`: the limit is a half-integer. -/
theorem theorem3 {s : State} (hs : Unit4 (hdg s)) {k0 : Nat} (hk : HasBlack k0 s) {l0 l1 l2 l3 : List Bool}
    (h : Spiral s (ringJN l0 l1 l2 l3)) :
    (2 * (nJ l0 + nJ l2) + (nK l0 - nK l2) + (nK l3 - nK l1)) % 4 = 2 ∧
    (2 * (nJ l1 + nJ l3) + (nK l1 - nK l3) + (nK l0 - nK l2)) % 4 = 2 ∧
    (nK l0 + nK l1 + nK l2 + nK l3) % 2 = 0 ∧
    ∃ g : Nat, (g : Int) = 120 + 24 * (nK l0 + nK l1 + nK l2 + nK l3) + 16 * (nJ l0 + nJ l1 + nJ l2 + nJ l3) ∧
      GrowsLike g s ∧ ∃ n : Nat, g = 16 * n + 8 := by
  have h1 := (closes_iff l0 l1 l2 l3).1 (closes_of_spiral hs h)
  have h2 := growth_of_spiral hs h hk
  rw [gain_ring] at h2
  have p0 : ∀ l : List Bool, 0 ≤ nK l ∧ 0 ≤ nJ l := fun l => ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
  have q0 := p0 l0; have q1 := p0 l1; have q2 := p0 l2; have q3 := p0 l3
  refine ⟨h1.1, h1.2, by omega, _, ?_, h2, ?_⟩
  · omega
  · refine ⟨((120 + 24 * (nK l0 + nK l1 + nK l2 + nK l3) + 16 * (nJ l0 + nJ l1 + nJ l2 + nJ l3)).toNat - 8) / 16, ?_⟩
    omega

/-- **Proposition B.**  A spiral made of parts of the table satisfies the conditions 2 and 3. -/
theorem propositionB {s : State} (hs : Unit4 (hdg s)) {P : List Part} (h : Spiral s P) : Closes P ∧ Ordered P :=
  ⟨closes_of_spiral hs h, ordered_of_spiral hs h⟩

/-- **No symmetric spiral**: a ring whose second half repeats the first one (opposite sides carry the same parts) is impossible. -/
theorem no_symmetric_spiral {s : State} (hs : Unit4 (hdg s)) {A : List Part} (h : Spiral s (A ++ A)) : False := by
  have h1 := closes_of_spiral hs h
  obtain ⟨hP, h4, _⟩ := h
  have hr : ∀ (Q : List Part), (∀ p ∈ Q, p ∈ table) → ∀ g, ∃ c : Nat, c = nCorners Q ∧ rotP g Q = g.mul (ipow c) := by
    intro Q
    induction Q with
    | nil => intro _ g; exact ⟨0, rfl, (mul_one' _).symm⟩
    | cons p Q ih =>
      intro hQ g
      have hp := rotn_table (hQ p (List.mem_cons_self ..)) false
      obtain ⟨c, h1, h2⟩ := ih (fun q hq => hQ q (List.mem_cons_of_mem _ hq)) (g.mul (rotn (p.w false)))
      have e : rotP g (p :: Q) = rotP (g.mul (rotn (p.w false))) Q := rfl
      rw [e, h2, hp, h1]
      cases hc : p.corner
      · refine ⟨_, ?_, by simp [mul_one']; rfl⟩
        simp [nCorners, hc]
      · refine ⟨nCorners Q + 1, ?_, ?_⟩
        · simp [nCorners, hc]
        · simp only [if_true]
          have : ∀ c, (⟨0, 1⟩ : Pt).mul (ipow c) = (ipow c).mul ⟨0, 1⟩ := by
            intro c; apply Pt.ext' <;> simp only [Pt.mul] <;> omega
          rw [mul_assoc', this]; rfl
  obtain ⟨c, hc, hc2⟩ := hr A (fun p hp => hP p (List.mem_append_left _ hp)) ⟨1, 0⟩
  have : c = 2 := by
    rw [hc]; unfold nCorners at h4 ⊢; rw [List.filter_append, List.length_append] at h4; omega
  subst this
  unfold Closes at h1
  rw [charge_append, hc2] at h1
  have e : (⟨1, 0⟩ : Pt).mul (ipow 2) = ⟨-1, 0⟩ := by decide
  rw [e] at h1
  have hneg : ∀ (Q : List Part) (g : Pt), charge Q ⟨-g.x, -g.y⟩ = ⟨-(charge Q g).x, -(charge Q g).y⟩ := by
    intro Q
    induction Q with
    | nil => intro g; rfl
    | cons p Q ih =>
      intro g
      have e1 : Pt.mul ⟨-g.x, -g.y⟩ (rotn (p.w false)) = ⟨-(g.mul (rotn (p.w false))).x, -(g.mul (rotn (p.w false))).y⟩ := by
        apply Pt.ext' <;> simp only [Pt.mul] <;> grind
      rw [charge, e1, ih, charge]
      apply Pt.ext' <;> simp only [Pt.add, Pt.mul] <;> grind
  have h2 := hneg A ⟨1, 0⟩
  simp only [Int.neg_zero] at h2
  rw [h2] at h1
  simp only [Pt.add] at h1
  omega

/-- gains of the nine parts in two laps, as in the table of the rings paper -/
theorem gains : table.map Part.gain = [30, 46, 46, 46, 16, 16, 24, 32, 24] := by decide +kernel
/-- speeds of the nine parts (blocks in two laps) -/
theorem speeds : table.map Part.speed = [1, 1, 1, 1, -1, 0, 1, 1, 1] := by decide +kernel

end Langton

#print axioms Langton.theorem3
#print axioms Langton.propositionB
#print axioms Langton.no_symmetric_spiral
