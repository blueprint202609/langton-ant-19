import LangtonAnt.PropA.Cells
/-! # From lap 24 on every square is met as two laps earlier -/
set_option maxRecDepth 100000
namespace Langton.PropA
open Langton.Design
variable {R : Rg}

/-! ### Two laps later -/

theorem Wk.two (h : Wk R) (n : Nat) : pw R (n + 2 * R.N) = pw R n ∧ pent R (n + 2 * R.N) = pent R n ∧ pext R (n + 2 * R.N) = pext R n ∧
    pcore R (n + 2 * R.N) = pcore R n ∧ del R (n + 2 * R.N) = del R n ∧ tau R (n + 2 * R.N) = tau R n := by
  have e1 : R.d (n + 2 * R.N) = R.d n := by rw [show n + 2 * R.N = n + R.N + R.N by omega, h.per, h.per]
  have e2 : R.f (n + 2 * R.N) = R.f n := by rw [show n + 2 * R.N = n + R.N + R.N by omega, h.alt, h.alt, Bool.not_not]
  refine ⟨by unfold pw; rw [e1, e2], by unfold pent; rw [e1, e2], by unfold pext; rw [e1, e2], by unfold pcore; rw [e1, e2], h.del_lag n 2, h.tau_lag n 2⟩

/-- lengths -/
theorem Wk.len (h : Wk R) (hx : ∀ n, pext R n ≤ 32 * (R.b n + 1).toNat + pent R (n + 1)) (n : Nat) :
    ((fword R n).length : Int) = (pw R n).length + 32 * R.b n + pent R (n + 1) ∧ pent R (n + 1) < 32 ∧ pent R n < 32 ∧
      (fword R n).length = pent R n + (uword R n).length := by
  obtain ⟨_, a1, a2, _, a3⟩ := h.facts n
  obtain ⟨b1, b2⟩ := h.fword_len n
  have := h.hb n; have := hx n; have := (h.facts (n + 1)).2.1
  unfold wl at b2
  refine ⟨by omega, by omega, a1, b1⟩

theorem Wk.len2 (h : Wk R) (hx : ∀ n, pext R n ≤ 32 * (R.b n + 1).toNat + pent R (n + 1)) (n : Nat) :
    ((fword R (n + 2 * R.N)).length : Int) = (fword R n).length + 32 * del R n := by
  have h1 := (h.len hx n).1
  have h2 := (h.len hx (n + 2 * R.N)).1
  rw [(h.two n).1, show n + 2 * R.N + 1 = n + 1 + 2 * R.N by omega, (h.two (n + 1)).2.1, h.grow] at h2
  omega

theorem Wk.sq_two (h : Wk R) (n : Nat) (x y : Int) : R.sq (n + 2 * R.N) x y = (R.sq n x y).add (tau R n) := by
  obtain ⟨l1, l2, _, _⟩ := h.lag n 2
  obtain ⟨a1, a2, a3⟩ := h.lap n
  obtain ⟨b1, b2, b3⟩ := h.lap (n + R.N)
  obtain ⟨s1, s2, s3, _⟩ := h.shift n
  have e : n + 2 * R.N = n + R.N + R.N := by omega
  have hU : R.U (n + 2 * R.N) = R.U n + 4 * v R n := by
    rw [e]
    rcases (h.num n).2.2.2.2.2.2.2 with hv | hv | hv
    · have := s1 hv; omega
    · have := s2 hv.1; omega
    · have := s3 hv.1; omega
  unfold Rg.sq tau
  rw [l2, l1, hU, ← mul_add']
  congr 1; apply Pt.ext' <;> simp only [Pt.add] <;> omega

/-- the next part moves `4 del n` further along the wall -/
theorem Wk.tau_next' (h : Wk R) (n : Nat) (x y : Int) : (R.sq (n + 1) x (y - 4 * del R n)).add (tau R (n + 1)) = (R.sq (n + 1) x y).add (tau R n) := by
  unfold Rg.sq tau del
  have g := h.gs n
  cases hc : R.co n
  · rw [hc] at g; simp only [Bool.false_eq_true, if_false] at g ⊢
    rw [g]; apply Pt.ext' <;> simp only [Pt.add, Pt.mul] <;> grind
  · rw [hc] at g; simp only [if_true] at g ⊢
    have := ((h.num n).2.2.2.2.1 hc).2
    rw [g, this]; apply Pt.ext' <;> simp only [Pt.add, Pt.mul] <;> grind

theorem Wk.tau_ne (h : Wk R) {n : Nat} (hd : 0 < del R n) : tau R (n + 1) ≠ tau R n := by
  intro e
  have h1 := h.tau_next' n 0 0
  rw [e] at h1
  have h2 : R.sq (n + 1) 0 (0 - 4 * del R n) = R.sq (n + 1) 0 0 := by
    have hx := congrArg Pt.x h1; have hy := congrArg Pt.y h1
    simp only [Pt.add] at hx hy
    apply Pt.ext' <;> omega
  have := (h.sq_inj h2).2; omega

/-- letters further on, inside the wall -/
theorem split (i : Nat) : ∃ q r, i = 32 * q + r ∧ r < 32 := ⟨i / 32, i % 32, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by decide)⟩

theorem Wk.own (h : Wk R) (hx : ∀ n, pext R n ≤ 32 * (R.b n + 1).toNat + pent R (n + 1)) {n k : Nat} (hk : k ≤ (fword R n).length) :
    cell R (n + 2 * R.N) k = (cell R n k).add (tau R n) ∧ lett R (n + 2 * R.N) k = lett R n k := by
  have l2 := h.len2 hx n
  have := h.ord n
  have t := h.two n
  refine ⟨?_, by unfold lett; rw [t.1]⟩
  by_cases hc : k ≤ (pw R n).length
  · rw [h.cell_core hk hc, h.cell_core (by omega) (by rw [t.1]; exact hc), t.1, h.sq_two]
  · obtain ⟨q, r, e, hr⟩ := split (k - (pw R n).length)
    obtain rfl : k = (pw R n).length + (32 * q + r) := by omega
    have c2 := h.cell_tail (n := n + 2 * R.N) (q := q) hr (by rw [t.1]; omega)
    rw [t.1] at c2
    rw [c2, h.cell_tail hr hk, show n + 2 * R.N + 1 = n + 1 + 2 * R.N by omega, h.sq_two, h.grow, ← h.tau_next']
    congr 2; omega

theorem Wk.nxt (h : Wk R) (hx : ∀ n, pext R n ≤ 32 * (R.b n + 1).toNat + pent R (n + 1)) {n k : Nat} (hk : k ≤ (fword R n).length) (hc : (pw R n).length ≤ k) :
    cell R (n + 2 * R.N) (k + 32 * (del R n).toNat) = (cell R n k).add (tau R (n + 1)) ∧ lett R (n + 2 * R.N) (k + 32 * (del R n).toNat) = lett R n k := by
  have l2 := h.len2 hx n
  have := h.ord n
  have t := h.two n
  constructor
  · obtain ⟨q, r, e, hr⟩ := split (k - (pw R n).length)
    obtain rfl : k = (pw R n).length + (32 * q + r) := by omega
    have c2 := h.cell_tail (n := n + 2 * R.N) (q := q + (del R n).toNat) hr (by rw [t.1]; omega)
    rw [t.1] at c2
    rw [show (pw R n).length + (32 * q + r) + 32 * (del R n).toNat = (pw R n).length + (32 * (q + (del R n).toNat) + r) by omega,
      c2, h.cell_tail hr hk, show n + 2 * R.N + 1 = n + 1 + 2 * R.N by omega, h.sq_two, h.grow]
    congr 2; omega
  · unfold lett; rw [t.1, if_neg (by omega), if_neg (by omega)]
    congr 1; omega

/-! ### What is met -/

/-- the word of a part -/
theorem Wk.met_core (h : Wk R) {n k : Nat} (hk : k < (fword R n).length) (hc : k < (pw R n).length) :
    ∃ x y, cell R n k = R.sq n x y ∧ Core R n x y ∧ x ≤ 4 ∧ (v R n ≠ -1 → x ≤ 0) := by
  have b := scan_spec (box_all _ (h.hd n) (R.f n)) k hc
  simp only [boxOk, decide_eq_true_eq] at b
  exact ⟨_, _, h.cell_core (by omega) (by omega), ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1⟩, b.2.2.2.1, b.2.2.2.2.2.2⟩

/-- the wall behind it -/
theorem Wk.met_tail (h : Wk R) (hx : ∀ n, pext R n ≤ 32 * (R.b n + 1).toNat + pent R (n + 1)) {n k : Nat} (hk : k < (fword R n).length) (hc : (pw R n).length ≤ k) :
    ∃ q r : Nat, ∃ x y0 : Int, r < 32 ∧ k = (pw R n).length + (32 * q + r) ∧ -1 ≤ y0 ∧ y0 ≤ 4 ∧ cell R n k = R.sq (n + 1) x (y0 + 4 * q - 4 * R.b n) ∧
      Tail R n x (y0 + 4 * q - 4 * R.b n) ∧ x ≤ 0 := by
  obtain ⟨q, r, e, hr⟩ := split (k - (pw R n).length)
  obtain rfl : k = (pw R n).length + (32 * q + r) := by omega
  have l := h.len hx n
  have b := box_V r hr
  refine ⟨q, r, _, _, hr, rfl, b.2.2.1, b.2.2.2, h.cell_tail hr (by omega), ⟨b.1, ?_, ?_⟩, b.2.1⟩ <;> omega

/-! ### Copying -/

/-- the squares met in the two units, seen in a common way -/
theorem Wk.visit (h : Wk R) (hx : ∀ n, pext R n ≤ 32 * (R.b n + 1).toNat + pent R (n + 1)) {n' k' : Nat} (hk' : k' < (fword R n').length) :
    ∃ a x y, cell R n' k' = R.sq a x y ∧ Met R a x y ∧ (Core R a x y ∧ (k' < (pw R n').length) ∨ ∃ m, a = m + 1 ∧ Tail R m x y ∧ ¬ (k' < (pw R n').length)) ∧
      (k' < (pw R n').length ∧ a = n' ∨ (pw R n').length ≤ k' ∧ a = n' + 1 ∧ ∃ q r : Nat, ∃ y0 : Int, r < 32 ∧ k' = (pw R n').length + (32 * q + r) ∧ -1 ≤ y0 ∧ y0 ≤ 4 ∧
        y = y0 + 4 * q - 4 * R.b n') := by
  by_cases hc : k' < (pw R n').length
  · obtain ⟨x, y, h1, h2, h3, h4⟩ := h.met_core hk' hc
    exact ⟨n', x, y, h1, .inl ⟨h2, h3, h4⟩, .inl ⟨h2, hc⟩, .inl ⟨hc, rfl⟩⟩
  · obtain ⟨q, r, x, y0, h1, h2, h3, h4, h5, h6, h7⟩ := h.met_tail hx hk' (by omega)
    exact ⟨n' + 1, x, _, h5, .inr ⟨n', rfl, h6, h7⟩, .inr ⟨n', rfl, h6, hc⟩, .inr ⟨by omega, rfl, q, r, y0, h1, h2, h3, h4, rfl⟩⟩

/-- how an earlier visit is related to the present one -/
theorem Wk.earlier (h : Wk R) (hx : ∀ n, pext R n ≤ 32 * (R.b n + 1).toNat + pent R (n + 1)) {S : Prop} {n k n' k' q t : Nat} {x1 y1 : Int}
    (hq : 22 * R.N ≤ q) (hS : S → 24 * R.N ≤ q) (hn : Now R S q t x1 y1) (e : cell R n k = R.sq q x1 y1)
    (hqn : q = n ∧ k < (pw R n).length ∨ q = n + 1)
    (hlt : n' < n ∨ n' = n ∧ k' < k) (hk' : k' < (fword R n').length) (ec : cell R n' k' = cell R n k) :
    n < n' + 9 * R.N ∧
    ((tau R n' = tau R t ∧ (S → 0 < del R n' → (pw R n').length ≤ k' → (k' : Int) < (pw R n').length + 32 * (R.b n' - del R n'))) ∨
     (pw R n').length ≤ k' ∧ tau R (n' + 1) = tau R t ∧ (S → 0 < del R n' → (pw R n').length + 32 * del R n' ≤ k')) := by
  obtain ⟨a, x, y, v1, v2, v3, v4⟩ := h.visit hx hk'
  have haq : a ≤ q := by
    rcases v4 with ⟨c, rfl⟩ | ⟨c, rfl, _⟩
    · omega
    · rcases hqn with ⟨rfl, hc⟩ | rfl
      · rcases hlt with hl | ⟨rfl, hl⟩
        · omega
        · omega
      · omega
  have e2 : R.sq a x y = R.sq q x1 y1 := by rw [← v1, ec, e]
  obtain ⟨j, r1, r2, r3, _⟩ := h.rel haq
  have hj : j ≤ 7 := by
    apply Nat.le_of_not_lt; intro hj
    exact h.old_apart hj r1 r2 hq v2 hn.ray e2
  have hjN := Nat.mul_le_mul_right R.N hj
  have hN := h.N_ge
  have ha : n' ≤ a ∧ a ≤ n' + 1 := by
    rcases v4 with ⟨_, rfl⟩ | ⟨_, rfl, _⟩
    · exact ⟨Nat.le_refl _, Nat.le_succ _⟩
    · exact ⟨Nat.le_succ _, Nat.le_refl _⟩
  have hqn' : n ≤ q := by
    rcases hqn with ⟨h1, _⟩ | h1
    · exact Nat.le_of_eq h1.symm
    · rw [h1]; exact Nat.le_succ _
  refine ⟨by clear v4 v3 hqn; omega, ?_⟩
  have g := h.near hj r1 r2 r3 hq v2 v3 hn hS e2
  rcases v4 with ⟨c, rfl⟩ | ⟨c, rfl, qq, r, y0, c1, c2, c3, c4, c5⟩
  · rcases g with ⟨g1, _⟩ | ⟨m, _, ⟨_, g2⟩, _⟩
    · exact .inl ⟨g1, fun _ _ _ => by omega⟩
    · exact absurd c g2
  · rcases g with ⟨g1, g2⟩ | ⟨m, g1, _, g3, g4⟩
    · right; refine ⟨c, g1, fun s0 hd => ?_⟩
      have := g2 n' rfl s0 hd; omega
    · left; obtain rfl : m = n' := by omega
      exact ⟨g3, fun s0 hd _ => by have := g4 s0 hd; omega⟩

end Langton.PropA
