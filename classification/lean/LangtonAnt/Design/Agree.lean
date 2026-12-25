import LangtonAnt.Design.Step
/-! # The zones around different parts do not disagree -/
set_option maxRecDepth 100000
namespace Langton.Design
variable {R : Rg}

/-- like `strips`, with more room for the first strip -/
theorem Rg.Ok.strips2 (h : R.Ok) {p q : Nat} {x y x' y' : Int} (hpq : p < q) (hx : -12 ≤ x) (hx' : -12 ≤ x')
    (hL : (R.co p = true → -4 * R.b p + 1 ≤ y) ∧ (R.co p = false → -4 * R.b p - 4 ≤ y))
    (hT : (y ≤ R.dy (p + 1) + 12 ∧ p + 2 ≤ q) ∨ (R.co (p + 1) = true ∧ x' ≤ 4 ∧ p + 2 ≤ q) ∨ y ≤ -12)
    (hZ : (-4 * R.b q + 8 ≤ y' ∧ (R.co (q + 1) = false → y' ≤ R.dy (q + 1) + 4 * R.b (q + 1) - 12) ∧ q + 2 ≤ p + R.N) ∨
      (((R.co q = true → -4 * R.b q + (R.d q).dx + 13 ≤ y') ∧ (R.co q = false → -4 * R.b q - 4 ≤ y')) ∧ y' ≤ -12 ∧ q + 1 ≤ p + R.N ∧ (q + 2 ≤ p + R.N ∨ -4 * R.b p + 8 ≤ y))) :
    R.sq (p + 1) x y ≠ R.sq (q + 1) x' y' := by
  intro e
  have np := h.num p
  have np1 := h.num (p + 1)
  have nq := h.num q
  have nq1 := h.num (q + 1)
  obtain ⟨k, hk⟩ : ∃ k, q = p + k := ⟨q - p, by omega⟩
  have hkN : k ≤ R.N := by rcases hZ with hZ | hZ <;> omega
  have hsum : R.cn (p + 1) R.N = R.cn (p + 1) k + R.cn (p + 1 + k) (R.N - k) := by
    rw [← Rg.cn_add]; congr 1; omega
  rw [h.c4] at hsum
  have hcases : R.cn (p + 1) k = 0 ∨ R.cn (p + 1) k = 1 ∨ R.cn (p + 1) k = 2 ∨ R.cn (p + 1 + k) (R.N - k) = 1 ∨ R.cn (p + 1 + k) (R.N - k) = 0 := by omega
  have e1 : p + 1 + k = q + 1 := by omega
  have e2 : q + 1 + (R.N - k) = p + 1 + R.N := by omega
  rw [e1] at hcases
  rcases hcases with hc | hc | hc | hc | hc
  · -- further on, on the same side
    have hr := Rg.r0.cn hc
    rw [e1] at hr
    obtain ⟨f1, f2⟩ := h.sq0 hr e
    have hq0 : R.co q = false := hr.2 q (by omega) (by omega)
    have hs := h.s0 q hq0
    by_cases hqp : q = p + 1
    · subst hqp
      rcases hT with hT | hT
      · omega
      · rcases hZ with hZ | hZ
        · omega
        · have := hZ.1.2 hq0; omega
    · have hcp : R.co (p + 1) = false := hr.2 (p + 1) (by omega) (by omega)
      have hT : y ≤ R.dy (p + 1) + 12 := by
        rcases hT with hT | hT | hT
        · omega
        · rw [hcp] at hT; cases hT.1
        · omega
      have := ((h.r0_facts (n := p + 1) (r := q) ⟨by omega, fun i h1 h2 => hr.2 i h1 (by omega)⟩).2.2.2 (by omega)).1
      rcases hZ with hZ | hZ
      · omega
      · have := hZ.1.2 hq0; omega
  · -- on the next side
    have hr := Rg.r1.cn hc
    rw [e1] at hr
    obtain ⟨c, h1, h2, h3⟩ := hr
    obtain ⟨f1, f2⟩ := h.sq1 ⟨h1, h2, h3⟩ e
    have hc1 := h.s1 c h2
    have nc := h.num c
    have hd := nc.2.2.2.2.1 h2
    have hW := (h.r0_facts h1).2.1
    by_cases hqc : q = c
    · subst hqc
      rcases hZ with hZ | hZ
      · omega
      · have := hZ.1.1 h2; omega
    · have hle := h3.1
      have hq0 : R.co q = false := h3.2 q (by omega) (by omega)
      have hs := h.s0 q hq0
      have := (h.r0_facts (n := c + 1) (r := q) ⟨by omega, fun i h4 h5 => h3.2 i h4 (by omega)⟩).2.2.1
      rcases hZ with hZ | hZ
      · omega
      · have := hZ.1.2 hq0; omega
  · -- on the opposite side
    have ha := h.apart (p + 1) k hkN hc
    rw [← e1] at e
    obtain ⟨f1, f2⟩ := h.sq2 hc e
    omega
  · -- on the previous side, one lap later
    have hr := Rg.r1.cn hc
    rw [e2] at hr
    obtain ⟨c, h1, h2, h3⟩ := hr
    rw [h.sq_lap] at e
    obtain ⟨f1, f2⟩ := h.sq1 ⟨h1, h2, h3⟩ e.symm
    have hc1 := h.s1 c h2
    have nc := h.num c
    have hd := nc.2.2.2.2.1 h2
    have hW := (h.r0_facts h1).2.1
    have hl := h.lap (p + 1)
    have hlp := h.lap p
    have hsg := h.sg_num p
    unfold Rg.sg at hsg
    have hle := h3.1
    by_cases hpc : p + R.N = c
    · have hcp : R.co p = true := by
        have : R.co (p + R.N) = R.co p := by unfold Rg.co; rw [h.per]
        rw [← this, hpc]; exact h2
      have hp1 := h.s1 p hcp
      rw [hpc] at hlp hsg
      have hy := hL.1 hcp
      by_cases hqc : q + 1 = c
      · rw [hqc] at e f1 f2 hZ; omega
      · have hq0 : R.co (q + 1) = false := h1.2 _ (Nat.le_refl _) (by have := h1.1; omega)
        have hs := h.s0 _ hq0
        have := (h.r0_facts (n := q + 1) (r := c) h1).2.2.2 (by have := h1.1; omega)
        rcases hZ with hZ | hZ
        · have := hZ.2.1 hq0; omega
        · omega
    · have hp0 : R.co p = false := by
        have : R.co (p + R.N) = R.co p := by unfold Rg.co; rw [h.per]
        rw [← this]; exact h3.2 _ (by omega) (by omega)
      have hs := h.s0 p hp0
      have := (h.r0_facts (n := c + 1) (r := p + R.N) ⟨by omega, fun i h4 h5 => h3.2 i h4 (by omega)⟩).2.2.1
      have npN := h.num (p + R.N)
      have hy := hL.2 hp0
      omega
  · -- on the same side, one lap later
    have hr := Rg.r0.cn hc
    rw [e2] at hr
    rw [h.sq_lap] at e
    obtain ⟨f1, f2⟩ := h.sq0 hr e.symm
    have hl := h.lap (p + 1)
    have hlp := h.lap p
    have hsg := h.sg_num p
    unfold Rg.sg at hsg
    have npN := h.num (p + R.N)
    have hp0 : R.co p = false := by
      have : R.co (p + R.N) = R.co p := by unfold Rg.co; rw [h.per]
      rw [← this]; exact hr.2 _ (by omega) (by omega)
    have hs := h.s0 p hp0
    have hy := hL.2 hp0
    by_cases hqp : q + 1 = p + R.N
    · rcases hZ with hZ | hZ
      · omega
      · rw [hqp] at f2; omega
    · have hq0 : R.co (q + 1) = false := hr.2 _ (Nat.le_refl _) (by omega)
      have hs' := h.s0 _ hq0
      have := (h.r0_facts (n := q + 1) (r := p + R.N) ⟨by omega, fun i h4 h5 => hr.2 i h4 (by omega)⟩).2.2.2 (by omega)
      rcases hZ with hZ | hZ
      · have := hZ.2.1 hq0; omega
      · omega

/-- where a black square of the pattern lies -/
theorem Rg.Ok.T_black (h : R.Ok) {q : Nat} {x y : Int} (hT : R.T q x y = true) :
    x ≤ 4 ∧ (R.co (q + 1) = true → y ≤ R.dy (q + 1) + 4) := by
  constructor
  · apply Int.le_of_not_gt; intro hx
    rw [Rg.T, PD.A_white (h.hd _) (.inl hx)] at hT; cases hT
  · intro hc; apply Int.le_of_not_gt; intro hy
    rw [Rg.T, PD.A_white (h.hd _) (.inr ⟨hc, hy⟩)] at hT; cases hT

/-- a square of the zone of part `q + 1`, as a square of one of the two strips -/
theorem Rg.Ok.zone_cases (h : R.Ok) {q : Nat} {x y : Int} (hz : R.ZC q x y) :
    (-12 ≤ x ∧ (R.co (q + 1) = false → y ≤ R.dy (q + 1) + 4 * R.b (q + 1) - 12)) ∨
      (x < -12 ∧ -12 ≤ R.across (q + 1) x y ∧ (R.co (q + 1) = true → (R.d (q + 1)).dx + 13 ≤ R.along (q + 1) x y)
        ∧ (R.co (q + 1) = false → -4 ≤ R.along (q + 1) x y)) := by
  obtain ⟨z1, z2, z3⟩ := hz
  by_cases hx : -12 ≤ x
  · exact .inl ⟨hx, fun hc => by rw [Rg.along_eq, hc] at z3; simp only [Bool.false_eq_true, if_false] at z3; omega⟩
  · right
    have nq1 := h.num (q + 1)
    rw [Rg.across_eq, Rg.along_eq]
    unfold PD.Reg at z1
    have hdy : (R.d (q + 1)).dy (R.f (q + 1)) = R.dy (q + 1) := rfl
    have hco : (R.d (q + 1)).p.corner = R.co (q + 1) := rfl
    rw [hdy, hco] at z1
    cases hc : R.co (q + 1)
    · have := h.dx5 _ hc
      simp only [hc, Bool.false_eq_true, if_false, false_and, true_and, false_or] at z1 ⊢
      exact ⟨by omega, by omega, (fun h => h.elim), (fun _ => by omega)⟩
    · simp only [hc, Bool.true_eq_false, if_true, false_and, true_and, or_false] at z1 ⊢
      exact ⟨by omega, by omega, (fun _ => by omega), (fun h => h.elim)⟩

/-- the zones of parts that are not neighbours have no common square that is black in one of them -/
theorem Rg.Ok.zones_far (h : R.Ok) {q r : Nat} (h1 : q + 2 ≤ r) (h2 : r + 2 ≤ q + R.N) {x y x' y' : Int}
    (hz : R.ZC q x y) (hz' : R.ZC r x' y') (hT : R.T q x y = true ∨ R.T r x' y' = true) : R.sq (q + 1) x y ≠ R.sq (r + 1) x' y' := by
  have nq := h.num q
  have nq1 := h.num (q + 1)
  have nr := h.num r
  have nr1 := h.num (r + 1)
  have hN := h.N_ge
  have c1 := h.zone_cases hz
  have c2 := h.zone_cases hz'
  obtain ⟨_, z2, z3⟩ := hz
  obtain ⟨_, z2', z3'⟩ := hz'
  have b1 := fun hb => h.T_black (q := q) (x := x) (y := y) hb
  have b2 := fun hb => h.T_black (q := r) (x := x') (y := y') hb
  -- the first square
  by_cases hfst : -12 ≤ x ∧ (y ≤ R.dy (q + 1) + 12 ∨ R.co (q + 1) = true)
  · obtain ⟨a1, a2⟩ := hfst
    have hx' : y ≤ R.dy (q + 1) + 12 ∨ (R.co (q + 1) = true ∧ x' ≤ 4 ∧ (R.co (r + 1) = true → y' ≤ R.dy (r + 1) + 4)) := by
      by_cases hy : y ≤ R.dy (q + 1) + 12
      · exact .inl hy
      · right
        have hc : R.co (q + 1) = true := by rcases a2 with a2 | a2; exact absurd a2 hy; exact a2
        refine ⟨hc, ?_⟩
        rcases hT with hT | hT
        · have := (b1 hT).2 hc; omega
        · exact b2 hT
    rcases c2 with ⟨d1, d2⟩ | ⟨d1, d2, d3, d4⟩
    · refine h.strips2 (p := q) (q := r) (by omega) a1 d1 ⟨fun _ => by omega, fun _ => by omega⟩ ?_ (.inl ⟨z2', d2, h2⟩)
      rcases hx' with e | e
      · exact .inl ⟨e, h1⟩
      · exact .inr (.inl ⟨e.1, e.2.1, h1⟩)
    · rw [h.sq_next (r + 1)]
      refine h.strips2 (p := q) (q := r + 1) (by omega) a1 d2 ⟨fun _ => by omega, fun _ => by omega⟩ ?_
        (.inr ⟨⟨fun hc => ?_, fun hc => ?_⟩, by omega, by omega, .inr z2⟩)
      · rcases hx' with e | e
        · exact .inl ⟨e, by omega⟩
        · refine .inr (.inl ⟨e.1, ?_, by omega⟩)
          rw [Rg.across_eq]
          cases hc : R.co (r + 1)
          · have := h.dx5 _ hc
            simp only [Bool.false_eq_true, if_false]; omega
          · have := e.2.2 hc
            simp only [if_true]; omega
      · have := d3 hc; omega
      · have := d4 hc; omega
  · -- the first square lies along the wall behind the part
    have hs : -12 ≤ R.across (q + 1) x y ∧ (R.co (q + 1) = true → 1 ≤ R.along (q + 1) x y) ∧ (R.co (q + 1) = false → -4 ≤ R.along (q + 1) x y) := by
      rcases c1 with ⟨d1, d2⟩ | ⟨d1, d2, d3, d4⟩
      · have hc : R.co (q + 1) = false := by
          cases hc : R.co (q + 1)
          · rfl
          · exact absurd ⟨d1, .inr hc⟩ hfst
        have hy : ¬ y ≤ R.dy (q + 1) + 12 := fun hy => hfst ⟨d1, .inl hy⟩
        rw [Rg.across_eq, Rg.along_eq, hc]
        simp only [Bool.false_eq_true, if_false]
        exact ⟨by omega, (fun h => h.elim), (fun _ => by omega)⟩
      · exact ⟨d2, fun hc => by have := d3 hc; omega, d4⟩
    rw [h.sq_next (q + 1) x y]
    have hL : (R.co (q + 1) = true → -4 * R.b (q + 1) + 1 ≤ R.along (q + 1) x y - 4 * R.b (q + 1)) ∧
        (R.co (q + 1) = false → -4 * R.b (q + 1) - 4 ≤ R.along (q + 1) x y - 4 * R.b (q + 1)) :=
      ⟨fun hc => by have := hs.2.1 hc; omega, fun hc => by have := hs.2.2 hc; omega⟩
    rcases c2 with ⟨d1, d2⟩ | ⟨d1, d2, d3, d4⟩
    · exact h.strips2 (p := q + 1) (q := r) (by omega) hs.1 d1 hL (.inr (.inr (by omega))) (.inl ⟨z2', d2, by omega⟩)
    · rw [h.sq_next (r + 1)]
      refine h.strips2 (p := q + 1) (q := r + 1) (by omega) hs.1 d2 hL (.inr (.inr (by omega)))
        (.inr ⟨⟨fun hc => ?_, fun hc => ?_⟩, by omega, by omega, .inl (by omega)⟩)
      · have := d3 hc; omega
      · have := d4 hc; omega

/-- neighbours agree on the wall between them -/
theorem Rg.Ok.zones_next (h : R.Ok) {q : Nat} {x y x' y' : Int} (hz : R.ZC q x y) (hz' : R.ZC (q + 1) x' y')
    (e : R.sq (q + 1) x y = R.sq (q + 1 + 1) x' y') : R.T q x y = R.T (q + 1) x' y' := by
  rw [h.sq_next (q + 1) x y] at e
  obtain ⟨e1, e2⟩ := h.sq_inj e
  obtain ⟨z1, z2, z3⟩ := hz
  obtain ⟨z1', z2', z3'⟩ := hz'
  have := h.reg_across z1 (by omega)
  rw [h.T_right z1 (by omega), Rg.T, PD.A_left (h.hd _) (by omega) (by omega), e1]
  exact PW_mod (by omega)

theorem Rg.Ok.zones_lt (h : R.Ok) {q r : Nat} (h1 : q < r) (h2 : r + 2 ≤ q + R.N) {x y x' y' : Int}
    (hz : R.ZC q x y) (hz' : R.ZC r x' y') (e : R.sq (q + 1) x y = R.sq (r + 1) x' y') : R.T q x y = R.T r x' y' := by
  by_cases h3 : r = q + 1
  · subst h3; exact h.zones_next hz hz' e
  · have := fun hT => h.zones_far (by omega) h2 hz hz' hT e
    cases ha : R.T q x y <;> cases hb : R.T r x' y'
    · rfl
    · exact (this (.inr hb)).elim
    · exact (this (.inl ha)).elim
    · rfl

end Langton.Design
