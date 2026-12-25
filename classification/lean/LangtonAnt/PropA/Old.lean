import LangtonAnt.PropA.Frames
/-! # What was met eight or more laps ago lies inside -/
set_option maxRecDepth 100000
namespace Langton.PropA
open Langton.Design
variable {R : Rg}

theorem Wk.r0_new (h : Wk R) {a s j : Nat} (hr : R.r0 a s) : R.r0 (a + j * R.N) (s + j * R.N) := by
  refine ⟨by have := hr.1; omega, fun i h3 h4 => ?_⟩
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + j * R.N := ⟨i - j * R.N, by omega⟩
  rw [(h.lag i' j).2.2.1]; exact hr.2 _ (by omega) (by omega)

theorem r0_sub {a s q : Nat} (hr : R.r0 a q) (h1 : a ≤ s) (h2 : s ≤ q) : R.r0 a s := ⟨h1, fun i a b => hr.2 i a (by omega)⟩
theorem r0_sub' {a s q : Nat} (hr : R.r0 a q) (h1 : a ≤ s) (h2 : s ≤ q) : R.r0 s q := ⟨h2, fun i a b => hr.2 i (by omega) b⟩

/-- a square met at `a` lies, in the older frame, not beyond the end of the corner `c` -/
theorem Wk.met_corner (h : Wk R) {a c : Nat} (hr : R.r0 a c) (hc : R.co c = true) {x y : Int} (hm : Met R a x y) :
    R.U a + y ≤ R.U c + R.dy c + 4 := by
  have nc := h.num c
  by_cases hac : a < c
  · have := h.met_le hr hac hm; omega
  · obtain rfl : a = c := by have := hr.1; omega
    rcases hm with ⟨h1, _⟩ | ⟨n, _, h1, _⟩
    · have := h1.2.2.1; omega
    · have := h1.2.1; omega

/-- squares behind a corner -/
theorem Wk.ray_corner (h : Wk R) {c q : Nat} (hc : R.co c = true) (hr : R.r0 (c + 1) q) {x y : Int} (hm : Ray R q x y) :
    -(R.W c + (R.d c).dx) - 6 ≤ R.U q + y := by
  have nc := h.num c
  have s := h.s1 c hc
  have h1 := (h.side hr).2.2.1
  rcases hm with h3 | ⟨n, rfl, h3⟩
  · have := h3.2.1; omega
  · have h5 := h3.2.2
    by_cases hsn : n = c
    · subst hsn; omega
    · have := h.ray_ge hr (by have := hr.1; omega) (.inr ⟨n, rfl, h3⟩)
      have := h.num (c + 1)
      omega

theorem Wk.old_apart (h : Wk R) {a q j : Nat} (hj : 8 ≤ j) (hrel : Rel R (a + j * R.N) q) (hb1 : a + j * R.N ≤ q + R.N) (hq : 22 * R.N ≤ q) {x2 y2 x1 y1 : Int}
    (hm : Met R a x2 y2) (hray : Ray R q x1 y1) : R.sq a x2 y2 ≠ R.sq q x1 y1 := by
  intro e
  rw [h.sq_lag a j] at e
  have la := h.lag a j
  have lm := hm.low
  have lr := hray.low
  -- outward bound
  have hx2 : x2 ≤ 4 ∧ (x2 ≤ 0 ∨ v R a = -1) := by
    rcases hm with ⟨h1, h2, h3⟩ | ⟨n, _, _, h2⟩
    · refine ⟨h2, ?_⟩
      by_cases hv : v R a = -1
      · exact .inr hv
      · exact .inl (h3 hv)
    · exact ⟨by omega, .inl h2⟩
  have hx1 : -9 ≤ x1 ∨ R.co q = true := by
    cases hc : R.co q
    · left
      rcases hray with h1 | ⟨n, _, h1⟩
      · exact (h1.2.2.2.1 hc).1
      · have := h1.1; omega
    · exact .inr rfl
  have nq := h.num q
  generalize ha' : a + j * R.N = a' at *
  have na := h.num a
  cases hrel with
  | behind hr =>
    obtain ⟨e1, e2⟩ := h.sq0 hr e
    -- a part of speed 1 between them
    have key : ∀ s, a' ≤ s → s ≤ q → v R s = 1 → a' < s → R.U a' + (y2 - (R.U a' - R.U a)) ≤ R.U s - 2 * j + 8 := by
      intro s h1 h2 h3 h4
      obtain ⟨s', rfl, hs'⟩ := h.r0_old (a := a) (j := j) (ha' ▸ r0_sub hr h1 h2)
      have := h.met_le hs' (by omega) hm
      have ls := h.lag s' j
      have := ls.2.2.2.2.2.1 (by rw [← ls.2.2.2.1]; exact h3)
      omega
    rcases h.line hr with hl | ⟨s, h1, h2, h3⟩
    · -- the same line
      have hc : R.co q = true := by
        rcases hx1 with h1 | h1
        · omega
        · exact h1
      have hva : v R a = -1 := by rcases hx2.2 with h1 | h1; omega; exact h1
      have hvq := (nq.2.2.2.2.1 hc).2
      have hne : a' < q := by
        apply Nat.lt_of_le_of_ne hr.1
        intro e; subst e; omega
      have := key q hr.1 (Nat.le_refl _) hvq hne
      have : -2 ≤ y1 ∨ -4 ≤ x1 := by
        rcases hray with h1 | ⟨n, _, h1⟩
        · exact .inl h1.2.1
        · exact .inr h1.1
      omega
    · have hge := h.ray_ge (r0_sub' hr h1 (by omega)) h2 hray
      have ns := h.num s
      by_cases hs : a' < s
      · have := key s h1 (by omega) h3 hs; omega
      · obtain rfl : s = a' := by omega
        have hva : v R a = 1 := by omega
        have := la.2.2.2.2.2.1 hva
        have hco : R.co a = false := by rw [← la.2.2.1]; exact hr.2 _ (Nat.le_refl _) h2
        rcases hm with ⟨m1, _⟩ | ⟨n, _, m1, _⟩
        · have := m1.2.2.2.1 hco; omega
        · have := m1.2.1; omega
  | ahead hr hlt =>
    obtain ⟨e1, e2⟩ := h.sq0 hr e.symm
    have := (h.side hr).2.1
    have hc := hr.2 q (Nat.le_refl _) hlt
    rcases hx1 with h1 | h1
    · omega
    · rw [hc] at h1; cases h1
  | before c h1 h2 h3 =>
    obtain ⟨e1, e2⟩ := h.sq1 ⟨h1, h2, h3⟩ e
    obtain ⟨c', rfl, hc'⟩ := h.r0_old (a := a) (j := j) (ha' ▸ h1)
    have lc := h.lag c' j
    have hcc : R.co c' = true := by rw [← lc.2.2.1]; exact h2
    have nc := h.num c'
    have lcv := lc.2.2.2.2.2.1 (nc.2.2.2.2.1 hcc).2
    have m1 := h.met_corner hc' hcc hm
    have ncd := nc.2.2.2.2.1 hcc
    have s1 := h.s1 _ h2
    have hWa := (h.side hc').2.1
    have so := h.s1 _ hcc
    -- a part of speed 1 behind the corner
    have key : ∀ s, c' + j * R.N + 1 ≤ s → s ≤ q → v R s = 1 → -(R.W a' + (x2 - 2 * j)) ≤ R.U s - 2 * j + 12 := by
      intro s k1 k2 k3
      obtain ⟨s', rfl, hs'⟩ := h.r0_old (a := c' + 1) (j := j) (s := s) (by
        rw [show c' + 1 + j * R.N = c' + j * R.N + 1 by omega]; exact r0_sub h3 k1 k2)
      have ls := h.lag s' j
      have := ls.2.2.2.2.2.1 (by rw [← ls.2.2.2.1]; exact k3)
      have := (h.side hs').2.2.1
      omega
    rcases h.line h3 with hl | ⟨s, k1, k2, k3⟩
    · have hc : R.co q = true := by
        rcases hx1 with h1 | h1
        · omega
        · exact h1
      have := key q h3.1 (Nat.le_refl _) (nq.2.2.2.2.1 hc).2
      have : -2 ≤ y1 ∨ -4 ≤ x1 := by
        rcases hray with h1 | ⟨n, _, h1⟩
        · exact .inl h1.2.1
        · exact .inr h1.1
      omega
    · have hge := h.ray_ge (r0_sub' h3 k1 (by omega)) k2 hray
      have := key s k1 (by omega) k3
      have ns := h.num s
      omega
  | after c h1 h2 h3 =>
    obtain ⟨e1, e2⟩ := h.sq1 ⟨h1, h2, h3⟩ e.symm
    have hW := (h.side h1).2.1
    have hqc := h1.1
    have hca := h3.1
    by_cases haN : R.N ≤ a
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + j * R.N := ⟨c - j * R.N, by have := h1.1; omega⟩
      have lc := h.lag c' j
      have hcc : R.co c' = true := by rw [← lc.2.2.1]; exact h2
      obtain ⟨a'', ha'', hra⟩ := h.r0_old (a := c' + 1) (j := j) (s := a') (by
        rw [show c' + 1 + j * R.N = c' + j * R.N + 1 by omega]; exact h3)
      obtain rfl : a'' = a := by omega
      have := h.ray_corner hcc hra hm.ray
      have nc := h.num c'
      have := nc.2.2.2.2.1 hcc
      omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj' : 20 ≤ j' := by
        apply Nat.le_of_not_lt; intro hl
        have := Nat.mul_le_mul_right R.N (show j' + 1 ≤ 20 by omega)
        omega
      have e5 : a + (j' + 1) * R.N = a + R.N + j' * R.N := by rw [Nat.add_mul]; omega
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + j' * R.N := ⟨c - j' * R.N, by have := h1.1; omega⟩
      have lc := h.lag c' j'
      have hcc : R.co c' = true := by rw [← lc.2.2.1]; exact h2
      obtain ⟨a'', ha'', hra⟩ := h.r0_old (a := c' + 1) (j := j') (s := a') (by
        rw [show c' + 1 + j' * R.N = c' + j' * R.N + 1 by omega]; exact h3)
      obtain rfl : a'' = a + R.N := by omega
      have ll := h.lap a
      have hU : -(R.W c' + (R.d c').dx) - 4 ≤ R.U (a + R.N) := by
        have := (h.side hra).2.2.1
        have := h.s1 c' hcc
        have := h.num c'
        omega
      have ns := (h.lag a 1).2.2.2.2.2
      rw [Nat.one_mul] at ns
      have nc := h.num c'
      have := nc.2.2.2.2.1 hcc
      have nv := (h.num a).2.2.2.2.2.2.2
      have hlow : -(R.W c' + (R.d c').dx) - 14 ≤ R.U a + y2 := by
        rcases hm with ⟨m1, _⟩ | ⟨n, rfl, m1, _⟩
        · have := m1.2.1
          rcases nv with nv | nv | nv
          · have := ns.1 nv; omega
          · have := ns.2.1 nv.1; omega
          · have := ns.2.2 nv.1; omega
        · have k1 := m1.2.2
          have k2 := h.ray_corner (x := -4) (y := -4 * R.b (n + R.N) - 1) hcc hra (.inr ⟨n + R.N, by omega, by omega, by have := h.hb (n + R.N); omega, by omega⟩)
          have hb := h.hb n
          have k3 := h.co_lap n
          have ln := (h.lag n 1)
          rw [Nat.one_mul] at ln
          have nn := (h.num n).2.2.2.2.2.2.2
          rw [show n + 1 + R.N = n + R.N + 1 by omega] at k2
          cases hcn : R.co n
          · have t1 := h.s0 n hcn
            have t2 := h.s0 (n + R.N) (by rw [k3]; exact hcn)
            rcases nn with nv | nv | nv
            · have := ln.2.2.2.2.2.1 nv; omega
            · have := ln.2.2.2.2.2.2.1 nv.1; omega
            · have := ln.2.2.2.2.2.2.2 nv.1; omega
          · have t1 := h.s1 n hcn
            have t2 := h.s1 (n + R.N) (by rw [k3]; exact hcn)
            omega
      omega
  | opp hg =>
    have := h.sq2 hg e
    have hgo : R.g q = (R.g a).mul ⟨-1, 0⟩ := by rw [hg, la.2.1]
    have := h.far a q hgo hq
    omega

end Langton.PropA
