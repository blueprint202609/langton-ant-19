import LangtonAnt.PropA.Copy
/-! # From 24 laps to all laps -/
set_option maxRecDepth 100000
namespace Langton.PropA
open Langton.Design
variable {R : Rg}

theorem turns_get {s : State} {T L i : Nat} (h : i < (turns s T L).length) : (turns s T L)[i] = turnAt s (T + i) := by simp [turns]

theorem add_cancel' {a b c : Pt} (h : a.add c = b.add c) : a = b := by
  have h1 := congrArg Pt.x h; have h2 := congrArg Pt.y h
  simp only [Pt.add] at h1 h2
  apply Pt.ext' <;> omega

def ul (R : Rg) (n : Nat) : Nat := (uword R n).length

theorem turns_of {s : State} {T : Nat} {w : List Bool} (h : ∀ m (hm : m < w.length), turnAt s (T + m) = w[m]) : ∀ L, L ≤ w.length → turns s T L = w.take L := by
  intro L hL
  apply List.ext_getElem
  · rw [turns_length, List.length_take]; omega
  · intro i h1 h2
    rw [List.getElem_take, turns_get]
    exact h i _

/-- the pose at every time, as long as the words are followed -/
theorem Wk.pose (h : Wk R) (hx : ∀ n, pext R n ≤ 32 * (R.b n + 1).toNat + pent R (n + 1)) {s : State}
    (h0 : (pos s, hdg s) = walk (V.take (pent R 0)) (R.sq 0 0 0) (R.g 0)) : ∀ n m, m ≤ ul R n →
    (∀ t, t < tm (ul R) n + m → ∃ n' m', t = tm (ul R) n' + m' ∧ m' < ul R n' ∧ turnAt s t = lett R n' (pent R n' + m')) →
    (pos (run (tm (ul R) n + m) s), hdg (run (tm (ul R) n + m) s)) = walk ((fword R n).take (pent R n + m)) (R.sq n 0 0) (R.g n) := by
  have step : ∀ n, (pos (run (tm (ul R) n) s), hdg (run (tm (ul R) n) s)) = walk (V.take (pent R n)) (R.sq n 0 0) (R.g n) →
      ∀ m, m ≤ ul R n → (∀ t, t < tm (ul R) n + m → ∃ n' m', t = tm (ul R) n' + m' ∧ m' < ul R n' ∧ turnAt s t = lett R n' (pent R n' + m')) →
      (pos (run (tm (ul R) n + m) s), hdg (run (tm (ul R) n + m) s)) = walk ((fword R n).take (pent R n + m)) (R.sq n 0 0) (R.g n) := by
    intro n hs m hm ht
    have e1 := (h.facts n).2.2.2.1
    have : turns s (tm (ul R) n) m = (uword R n).take m := by
      apply List.ext_getElem
      · rw [turns_length, List.length_take]; unfold ul at hm; omega
      · intro i h1 h2
        rw [List.getElem_take, turns_get]
        rw [turns_length] at h1
        have hi : i < ul R n := by omega
        have hi' : i < (uword R n).length := hi
        rw [show (uword R n)[i] = lett R n (pent R n + i) from h.letter hi']
        obtain ⟨n', m', a, b, c⟩ := ht (tm (ul R) n + i) (by omega)
        have q : n = n' ∧ i = m' := by
          rcases Nat.lt_trichotomy n n' with q | q | q
          · have := tm_lt' (ul R) (m := i) (m' := m') (.inl q) hi; omega
          · subst q; exact ⟨rfl, by omega⟩
          · have := tm_lt' (ul R) (m := m') (m' := i) (.inl q) b; omega
        rw [q.1, q.2] at c ⊢; exact c
    rw [pose_run, this]
    have e2 : (fword R n).take (pent R n + m) = V.take (pent R n) ++ (uword R n).take m := by
      unfold fword
      have := take_app (V.take (pent R n)) (uword R n) m
      rwa [e1] at this
    rw [e2, walk_append, ← hs]
  have start : ∀ n, (∀ t, t < tm (ul R) n → ∃ n' m', t = tm (ul R) n' + m' ∧ m' < ul R n' ∧ turnAt s t = lett R n' (pent R n' + m')) →
      (pos (run (tm (ul R) n) s), hdg (run (tm (ul R) n) s)) = walk (V.take (pent R n)) (R.sq n 0 0) (R.g n) := by
    intro n
    induction n with
    | zero => intro _; exact h0
    | succ n ih =>
      intro ht
      rw [tm] at ht
      have := step n (ih fun t h1 => ht t (by omega)) (ul R n) (Nat.le_refl _) ht
      rw [List.take_of_length_le (by rw [(h.fword_len n).1]; exact Nat.le_refl _), h.next_pose hx] at this
      exact this
  intro n m hm ht
  exact step n (start n fun t h1 => ht t (by omega)) m hm ht

/-- every square met from two laps before `M` on is white at the beginning (it lies outside) -/
def White (R : Rg) (M : Nat) (s : State) : Prop := ∀ n k, M ≤ n + 2 * R.N → k < (fword R n).length → bl s (cell R n k) = false

open Classical in
theorem Wk.forever (h : Wk R) (hx : ∀ n, pext R n ≤ 32 * (R.b n + 1).toNat + pent R (n + 1)) {s : State}
    (h0 : (pos s, hdg s) = walk (V.take (pent R 0)) (R.sq 0 0 0) (R.g 0)) {M : Nat} (hM : 24 * R.N ≤ M)
    (known : ∀ n, n < M → ∀ m, m < ul R n → turnAt s (tm (ul R) n + m) = lett R n (pent R n + m))
    (hw : White R M s) : ∀ n m, m < ul R n → turnAt s (tm (ul R) n + m) = lett R n (pent R n + m) := by
  have hN := h.N_ge
  refine copy_unit (ul R) (lt := fun n m => lett R n (pent R n + m)) (cell := fun n m => cell R n (pent R n + m)) (K := 2 * R.N) (M := M) ?_ known ?_
  · intro n m hm ht
    exact congrArg Prod.fst (h.pose hx h0 n m (by omega) ht)
  intro n hn m hm
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 2 * R.N := ⟨n - 2 * R.N, by omega⟩
  have hk : pent R (n0 + 2 * R.N) + m < (fword R (n0 + 2 * R.N)).length := by rw [(h.fword_len _).1]; unfold ul at hm; omega
  have t0 := h.two n0
  have l2 := h.len2 hx n0
  have l0 := h.len hx n0
  have od := h.ord n0
  rw [t0.2.1] at hk
  generalize hkk : pent R n0 + m = k at hk
  obtain ⟨a, x, y, v1, v2, v3, v4⟩ := h.visit hx hk
  rw [t0.1] at v3 v4
  -- the part to copy with
  have big : 0 < del R n0 → 36 ≤ 4 * R.b (n0 + 2 * R.N) ∧ (del R n0 = 2 → 72 ≤ 4 * R.b (n0 + 2 * R.N)) := by
    intro hd
    have := h.big (n0 + 2 * R.N) (by omega) (by rw [t0.2.2.2.2.1]; exact hd)
    rwa [t0.2.2.2.2.1] at this
  have lg := h.lag n0 2
  have lg1 := (h.lag (n0 + 1) 2).2.2.2.1
  rw [show n0 + 1 + 2 * R.N = n0 + 2 * R.N + 1 by omega] at lg1
  have gr := h.grow n0
  -- the choice
  have choice : ∃ (t : Nat) (k0 : Nat) (x0 y0 : Int), Now R True a (t + 2 * R.N) x y ∧ (t = n0 ∨ t = n0 + 1) ∧
      k = k0 + (if tau R n0 = tau R t then 0 else 32 * (del R n0).toNat) ∧ pent R n0 ≤ k0 ∧ k0 < (fword R n0).length ∧
      cell R (n0 + 2 * R.N) k = (cell R n0 k0).add (tau R t) ∧ lett R n0 k0 = lett R (n0 + 2 * R.N) k ∧
      ∃ a0, a = a0 + 2 * R.N ∧ cell R n0 k0 = R.sq a0 x0 y0 ∧ Now R False a0 t x0 y0 ∧ (a0 = n0 ∧ k0 < (pw R n0).length ∨ a0 = n0 + 1) := by
    rcases v4 with ⟨c1, c2⟩ | ⟨c1, c2, q, r, y0, c3, c4, c5, c6, c7⟩
    · -- a square of the word of the part
      subst c2
      have hk0 : k < (fword R n0).length := by
        by_cases hd : del R n0 = 0
        · omega
        · have := h.big n0 (by omega) (by omega); omega
      have o := h.own hx (n := n0) (k := k) (by omega)
      obtain ⟨x0, y0, m1, m2, m3, m4⟩ := h.met_core hk0 c1
      refine ⟨n0, k, x0, y0, .inl ⟨?_, rfl⟩, .inl rfl, by rw [if_pos rfl]; rfl, by omega, hk0, o.1, o.2.symm, n0, rfl, m1, .inl ⟨m2, rfl⟩, .inl ⟨rfl, c1⟩⟩
      rcases v3 with v3 | ⟨_, _, _, v3⟩
      · exact v3.1
      · exact absurd c1 v3
    · -- a square of the wall
      have vt : Tail R (n0 + 2 * R.N) x y := by
        rcases v3 with v3 | ⟨m', v3, v5, _⟩
        · exact absurd v3.2 (by omega)
        · obtain rfl : m' = n0 + 2 * R.N := by omega
          exact v5
      have hk' : (fword R n0).length + 32 * del R n0 = ((fword R (n0 + 2 * R.N)).length : Int) := l2.symm
      have gw := fun hd => h.grown (r := n0) hd
      by_cases hown : 0 < del R n0 ∧ y ≤ -5 - 16 * v R (n0 + 1) - 4 * del R n0
      · -- copy with the part itself
        have hv := (gw hown.1).1
        have hk0 : k < (fword R n0).length := by omega
        have o := h.own hx (n := n0) (k := k) (by omega)
        have ct := h.cell_tail (n := n0) (q := q) c3 (by omega)
        rw [← c4] at ct
        have bv := box_V r c3
        refine ⟨n0, k, _, _, .inr ⟨n0 + 2 * R.N, c2, vt, .inr ⟨rfl, ?_⟩⟩, .inl rfl, by rw [if_pos rfl]; rfl, by omega, hk0, o.1, o.2.symm,
          n0 + 1, by omega, ct, .inr ⟨n0, rfl, ⟨bv.1, by omega, by omega⟩, .inr ⟨rfl, hown.1, ?_, fun f => f.elim⟩⟩, .inr rfl⟩
        · refine ⟨by rw [t0.2.2.2.2.1]; exact hown.1, ?_, fun _ => ?_⟩ <;> rw [lg1]
          · omega
          · rw [t0.2.2.2.2.1]; exact hown.2
        · have hy : y = y0 + 4 * q - 4 * R.b (n0 + 2 * R.N) := c7
          have hsame : (disp (V.take r)).y = y0 ∨ True := .inr trivial
          have e1 := h.cell_tail (n := n0 + 2 * R.N) (q := q) c3 (by rw [t0.1]; omega)
          rw [t0.1, ← c4, v1, c2] at e1
          have := (h.sq_inj e1).2
          omega
      · -- copy with the next part
        have hq0 : (del R n0).toNat ≤ q ∧ Nxt R True n0 (y + 4 * R.b (n0 + 2 * R.N) - 4 * R.b n0) := by
          by_cases hd : del R n0 = 0
          · exact ⟨by omega, .inl hd⟩
          · have hd' : 0 < del R n0 := by omega
            have b := big hd'
            have g := gw hd'
            have key : ((R.co n0 = true ∨ v R n0 = -1) → 15 + 4 * del R n0 ≤ y + 4 * R.b (n0 + 2 * R.N)) ∧ 3 + 4 * del R n0 ≤ y + 4 * R.b (n0 + 2 * R.N) := by
              cases hc : R.co n0
              · rcases (g.2.1 hc).1 with g | g
                · refine ⟨fun hx => ?_, by omega⟩
                  rcases hx with hx | hx
                  · cases hx
                  · omega
                · rcases g.2 with g | g
                  · exact ⟨fun _ => by omega, by omega⟩
                  · have := b.2 g.2; exact ⟨fun _ => by omega, by omega⟩
              · rcases g.2.2 hc with g | g
                · exact ⟨fun _ => by omega, by omega⟩
                · have := b.2 g.2; exact ⟨fun _ => by omega, by omega⟩
            refine ⟨by have := key.2; omega, .inr ⟨fun hx => ?_, fun _ _ => ?_⟩⟩
            · have := key.1 hx; exact ⟨by omega, fun _ => by omega⟩
            · have := key.2; exact ⟨by omega, fun _ => by omega⟩
        obtain ⟨q0, rfl⟩ : ∃ q0, q = q0 + (del R n0).toNat := ⟨q - (del R n0).toNat, by omega⟩
        have hk0 : (pw R n0).length + (32 * q0 + r) < (fword R n0).length := by omega
        have o := h.nxt hx (n := n0) (k := (pw R n0).length + (32 * q0 + r)) (by omega) (by omega)
        have ek : (pw R n0).length + (32 * q0 + r) + 32 * (del R n0).toNat = k := by omega
        rw [ek] at o
        have ct := h.cell_tail (n := n0) (q := q0) c3 (by omega)
        have bv := box_V r c3
        have hy : (disp (V.take r)).y + 4 * q0 - 4 * R.b n0 = y := by
          have e1 := h.cell_tail (n := n0 + 2 * R.N) (q := q0 + (del R n0).toNat) c3 (by rw [t0.1]; omega)
          rw [t0.1, ← c4, v1, c2] at e1
          have := (h.sq_inj e1).2
          omega
        have hpl := (h.facts n0)
        refine ⟨n0 + 1, (pw R n0).length + (32 * q0 + r), _, _, .inr ⟨n0 + 2 * R.N, c2, vt, .inl ⟨by omega, ?_⟩⟩, .inr rfl, ?_, by omega, hk0, o.1, o.2.symm,
          n0 + 1, by omega, ct, .inr ⟨n0, rfl, ⟨bv.1, by omega, by omega⟩, .inl ⟨rfl, ?_⟩⟩, .inr rfl⟩
        · unfold Nxt at hq0 ⊢
          rw [t0.2.2.2.2.1, lg.2.2.1, lg.2.2.2.1]
          rw [show y + 4 * R.b (n0 + 2 * R.N) - 4 * R.b n0 + 4 * R.b n0 = y + 4 * R.b (n0 + 2 * R.N) by omega] at hq0
          exact hq0.2
        · by_cases hd : del R n0 = 0
          · rw [hd]; split <;> omega
          · rw [if_neg fun e => h.tau_ne (by omega) e.symm]; omega
        · rw [hy]
          rcases hq0.2 with q1 | ⟨q1, q2⟩
          · exact .inl q1
          · right
            refine ⟨fun hx => ⟨?_, fun f => f.elim⟩, fun hx hy => ⟨?_, fun f => f.elim⟩⟩
            · have := (q1 hx).2 trivial; omega
            · have := (q2 hx hy).2 trivial; omega
  obtain ⟨t, k0, x0, y0, w1, w2, w3, w4, w5, w6, w7, a0, w8, w9, w10, w11⟩ := choice
  have hq22 : 22 * R.N ≤ a0 := by rcases w11 with w | w <;> omega
  refine ⟨fun n' => if tau R n' = tau R t then 0 else 32 * (del R n').toNat, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the part itself moves by `del`
    dsimp only
    rw [t0.2.2.2.2.2, t0.2.2.2.2.1]; omega
  · dsimp only
    rw [t0.2.2.2.2.2, t0.2.2.2.2.1, Nat.add_sub_cancel]
    unfold ul; have := (h.fword_len n0).1; omega
  · dsimp only
    rw [t0.2.2.2.2.2, t0.2.2.2.2.1, Nat.add_sub_cancel, t0.2.1, hkk, ← w7]; congr 1; omega
  · -- earlier visits, copied
    intro n' m' hlt hm' ec
    dsimp only at ec ⊢
    rw [t0.2.2.2.2.2, t0.2.2.2.2.1, Nat.add_sub_cancel, show pent R n0 + (m - (if tau R n0 = tau R t then 0 else 32 * (del R n0).toNat)) = k0 by omega]
    rw [t0.2.1, hkk] at ec
    have hk' : pent R n' + m' < (fword R n').length := by rw [(h.fword_len _).1]; unfold ul at hm'; omega
    obtain ⟨r1, r2⟩ := h.earlier hx (S := True) (n := n0 + 2 * R.N) (k := k) (by omega) (fun _ => by omega) w1 v1
      (by rcases v4 with ⟨c1, c2⟩ | ⟨c1, c2, _⟩
          · left; rw [t0.1]; exact ⟨c2, c1⟩
          · exact .inr c2)
      (by rcases hlt with g | ⟨g, g'⟩
          · exact .inl g
          · right; subst g; rw [t0.2.1]; exact ⟨rfl, by omega⟩) hk' ec
    obtain ⟨p, rfl⟩ : ∃ p, n' = p + 2 * R.N := ⟨n' - 2 * R.N, by omega⟩
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 2 * R.N := ⟨p - 2 * R.N, by omega⟩
    have tp := h.two p
    have lp := h.len2 hx p
    have lq := h.len hx p
    have dp := h.ord p
    have gp := h.grow p
    have b0 : 0 < del R p → 0 ≤ R.b p := by
      intro hd
      have e1 := h.grow p'; have e2 := (h.two p').2.2.2.2.1; have := h.hb p'
      rw [← hp'] at e1 e2; omega
    have ek : pent R (p + 2 * R.N) + m' = pent R p + m' := by rw [tp.2.1]
    rw [h.tau_lag t 2] at r2
    rw [ek] at ec r2 hk' ⊢
    rw [tp.2.2.2.2.2, tp.1, tp.2.2.2.2.1] at r2
    rw [tp.2.2.2.2.2, tp.2.2.2.2.1, Nat.add_sub_cancel]
    have ulp : ul R p + pent R p = (fword R p).length := by rw [(h.fword_len p).1]; unfold ul; omega
    -- copy with the part itself, or with the next one
    have own' : tau R p = tau R t → pent R p + m' < (fword R p).length → _ := fun e1 e2 => h.own hx (n := p) (k := pent R p + m') (by omega)
    by_cases ht : tau R p = tau R t
    · have hl : pent R p + m' < (fword R p).length := by
        by_cases hd : del R p = 0
        · omega
        · have b0 := b0 (by omega)
          by_cases hc : (pw R p).length ≤ pent R p + m'
          · rcases r2 with r2 | r2
            · have := r2.2 trivial (by omega) hc; omega
            · exfalso
              have : tau R (p + 1) = tau R t := by
                rw [← r2.2.1, show p + 2 * R.N + 1 = p + 1 + 2 * R.N by omega]; exact (h.tau_lag (p + 1) 2).symm
              exact h.tau_ne (by omega : 0 < del R p) (this.trans ht.symm)
          · omega
      have o := h.own hx (n := p) (k := pent R p + m') (by omega)
      rw [if_pos ht]
      refine ⟨by omega, by omega, by rw [Nat.sub_zero]; omega, ?_, by rw [Nat.sub_zero]; exact o.2.symm⟩
      rw [Nat.sub_zero]
      rw [o.1, w6, ht] at ec; exact add_cancel' ec
    · rcases r2 with r2 | ⟨r3, r4, r5⟩
      · exact absurd r2.1 ht
      · have e1 : tau R (p + 1) = tau R t := by
          rw [← r4, show p + 2 * R.N + 1 = p + 1 + 2 * R.N by omega]; exact (h.tau_lag (p + 1) 2).symm
        have hd : 0 < del R p := by
          have := h.ord p
          by_cases hd : del R p = 0
          · exact absurd ((h.tau_next hd).symm.trans e1) ht
          · omega
        have r5 := r5 trivial hd
        have en := (h.facts p).2.2.2.2
        have ex := (h.facts p).2.2.1
        rw [if_neg ht]
        have o := h.nxt hx (n := p) (k := pent R p + (m' - 32 * (del R p).toNat)) (by omega) (by omega)
        rw [show pent R p + (m' - 32 * (del R p).toNat) + 32 * (del R p).toNat = pent R p + m' by omega] at o
        refine ⟨by omega, by omega, by omega, ?_, o.2.symm⟩
        rw [o.1, w6, e1] at ec; exact add_cancel' ec
  · -- and back
    intro p m' hlt hm' ec
    dsimp only at hlt ec ⊢
    rw [t0.2.2.2.2.2, t0.2.2.2.2.1, Nat.add_sub_cancel] at hlt ec
    rw [show pent R n0 + (m - (if tau R n0 = tau R t then 0 else 32 * (del R n0).toNat)) = k0 by omega] at ec
    have hk' : pent R p + m' < (fword R p).length := by rw [(h.fword_len _).1]; unfold ul at hm'; omega
    obtain ⟨r1, r2⟩ := h.earlier hx (S := False) (n := n0) (k := k0) hq22 (fun f => f.elim) w10 w9 w11
      (by rcases hlt with g | ⟨g, g'⟩
          · exact .inl g
          · right; subst g; exact ⟨rfl, by omega⟩) hk' ec
    have tp := h.two p
    have lp := h.len2 hx p
    have dp := h.ord p
    have ulp : ul R (p + 2 * R.N) + pent R p = (fword R (p + 2 * R.N)).length := by rw [(h.fword_len _).1, tp.2.1]; unfold ul; omega
    rw [tp.2.2.2.2.2, tp.2.2.2.2.1, tp.2.1, t0.2.1, hkk, w6]
    by_cases ht : tau R p = tau R t
    · have o := h.own hx (n := p) (k := pent R p + m') (by omega)
      rw [if_pos ht, Nat.add_zero, o.1, ec, ht]
      exact ⟨by omega, rfl⟩
    · rcases r2 with r2 | ⟨r3, r4, _⟩
      · exact absurd r2.1 ht
      · have o := h.nxt hx (n := p) (k := pent R p + m') (by omega) r3
        rw [if_neg ht, ← Nat.add_assoc, o.1, ec, r4]
        exact ⟨by omega, rfl⟩
  · rw [t0.2.1, hkk]; exact hw _ _ (by omega) hk
  · show bl s (cell R (n0 + 2 * R.N - 2 * R.N) (pent R (n0 + 2 * R.N - 2 * R.N) + (m - (if tau R (n0 + 2 * R.N) = tau R t then 0 else 32 * (del R (n0 + 2 * R.N)).toNat)))) = false
    rw [Nat.add_sub_cancel, t0.2.2.2.2.2, t0.2.2.2.2.1, show pent R n0 + (m - (if tau R n0 = tau R t then 0 else 32 * (del R n0).toNat)) = k0 by omega]
    exact hw _ _ (by omega) w5

end Langton.PropA
