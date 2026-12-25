import LangtonAnt.Design.CheckA
import LangtonAnt.Design.CheckB
/-! # What one block of the wall and one part do to the board, in the frame of the part -/
set_option maxRecDepth 100000
namespace Langton.Design

theorem pds_chk : ∀ d ∈ pds, ∀ f, d.chk f = true ∧ d.chk2 f = true := by
  intro d hd f
  simp only [pds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases f
  · exact ⟨c_alpha_false, e_alpha_false⟩
  · exact ⟨c_alpha_true, e_alpha_true⟩
  · exact ⟨c_beta_false, e_beta_false⟩
  · exact ⟨c_beta_true, e_beta_true⟩
  · exact ⟨c_gamma_false, e_gamma_false⟩
  · exact ⟨c_gamma_true, e_gamma_true⟩
  · exact ⟨c_delta_false, e_delta_false⟩
  · exact ⟨c_delta_true, e_delta_true⟩
  · exact ⟨c_X_false, e_X_false⟩
  · exact ⟨c_X_true, e_X_true⟩
  · exact ⟨c_J_false, e_J_false⟩
  · exact ⟨c_J_true, e_J_true⟩
  · exact ⟨c_N_false, e_N_false⟩
  · exact ⟨c_N_true, e_N_true⟩
  · exact ⟨c_P_false, e_P_false⟩
  · exact ⟨c_P_true, e_P_true⟩
  · exact ⟨c_Q_false, e_Q_false⟩
  · exact ⟨c_Q_true, e_Q_true⟩

/-- numbers of the table -/
theorem pds_num : ∀ d ∈ pds, d.p ∈ table ∧ -12 ≤ d.dx ∧ d.dx ≤ 0 ∧ (∀ f, 5 ≤ d.dy f ∧ d.dy f ≤ 18) ∧ (d.p.corner = true → d.dx ≤ -8)
    ∧ (∀ f, d.p.sh f % 4 = 2 ∧ -2 ≤ d.p.sh f ∧ d.p.sh f ≤ 6)
    ∧ (∀ f, -2 ≤ d.p.sh f + d.dy (!f) - d.dy f ∧ d.p.sh f + d.dy (!f) - d.dy f ≤ 2 ∧ (d.p.sh f + d.dy (!f) - d.dy f) % 4 = 2
        ∧ (d.p.corner = true → d.p.sh f + d.dy (!f) - d.dy f = 2)) := by
  intro d hd
  simp only [pds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by simp [table, d_alpha, d_beta, d_gamma, d_delta, d_X, d_J, d_N, d_P, d_Q], by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem table_pds : ∀ p ∈ table, ∃ d ∈ pds, d.p = p := by
  intro p hp
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨d_alpha, by simp [pds], rfl⟩
  · exact ⟨d_beta, by simp [pds], rfl⟩
  · exact ⟨d_gamma, by simp [pds], rfl⟩
  · exact ⟨d_delta, by simp [pds], rfl⟩
  · exact ⟨d_X, by simp [pds], rfl⟩
  · exact ⟨d_J, by simp [pds], rfl⟩
  · exact ⟨d_N, by simp [pds], rfl⟩
  · exact ⟨d_P, by simp [pds], rfl⟩
  · exact ⟨d_Q, by simp [pds], rfl⟩

/-- the state that belongs to a packed board of the window 128 -/
def refS (N : Nat) (x y : Int) (e1 e0 : Bool) : State := { black := fun a c => cellW N a c, x := x, y := y, dx := hx e1 e0, dy := hy e1 e0 }

theorem refS_rel (N p : Nat) (x y : Int) (e1 e0) (h : 0 ≤ x + 64 ∧ x + 64 < 128 ∧ 0 ≤ y + 56 ∧ (p : Int) = x + 64 + 128 * (y + 56)) :
    Rel 128 64 56 0 e1 e0 N p (refS N x y e1 e0) :=
  ⟨fun _ _ => rfl, h.2.2.2, rfl, rfl, by show ((0 : Nat) : Int) ≤ x + 64; omega, by show x + 64 + ((0 : Nat) : Int) < (128 : Nat); omega,
    by show ((0 : Nat) : Int) ≤ y + 56; omega⟩

/-- the pose -/
def At (t : State) (x y dx dy : Int) : Prop := t.x = x ∧ t.y = y ∧ t.dx = dx ∧ t.dy = dy

/-- general transport: `t` shows the colours of the packed board on `U` -/
theorem local_run {t : State} {N : Nat} {x y : Int} {l : List Bool} {q : Int → Int → Bool} {k : K} (U : Int → Int → Prop)
    (hp : At t x y 1 0) (hN : 0 ≤ x + 64 ∧ x + 64 < 128 ∧ 0 ≤ y + 56)
    (hU : ∀ a c, U a c → t.black a c = cellW N a c) (hq : ∀ a c, q a c = true → U a c)
    (hk : folK 128 64 56 q l k false true N (x + 64 + 128 * (y + 56)).toNat = true) :
    turns t 0 l.length = l ∧ (∀ a c, q a c = false → (run l.length t).black a c = t.black a c) ∧
    ∃ e1 e0 N' p', k e1 e0 N' p' = true ∧ At (run l.length t) (dec 128 64 56 p').1 (dec 128 64 56 p').2 (hx e1 e0) (hy e1 e0) ∧
      ∀ a c, U a c → (run l.length t).black a c = cellW N' a c := by
  have hr := refS_rel N (x + 64 + 128 * (y + 56)).toNat x y false true ⟨hN.1, hN.2.1, hN.2.2, by omega⟩
  obtain ⟨h1, h2, e1, e0, N', p', h3, h4⟩ := folK_spec l hr hk
  have hag : Agree U 0 0 t (refS N x y false true) :=
    ⟨by rw [hp.1]; exact (Int.add_zero _).symm, by rw [hp.2.1]; exact (Int.add_zero _).symm, hp.2.2.1, hp.2.2.2,
      fun a c h => by rw [Int.add_zero, Int.add_zero]; exact hU a c h⟩
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6⟩ := hag.run l.length fun i hi => hq _ _ (h2 i hi)
  refine ⟨?_, fun a c hac => ?_, e1, e0, N', p', h4, ?_, fun a c h => ?_⟩
  · rw [← h1]
    conv => lhs; rw [h1]
    apply List.map_congr_left; intro i hi
    exact g6 _ (by rw [Nat.zero_add]; exact List.mem_range.1 hi)
  · apply run_black_of_unvisited
    intro i hi he
    obtain ⟨⟨f1, f2, _⟩, _⟩ := hag.run i fun j hj => hq _ _ (h2 j (by omega))
    have := h2 i hi
    rw [show (run i (refS N x y false true)).x = a by omega, show (run i (refS N x y false true)).y = c by omega, hac] at this
    cases this
  · have hd := h3.decode
    refine ⟨?_, ?_, by rw [g3]; exact h3.dx, by rw [g4]; exact h3.dy⟩
    · rw [hd, g1, Int.add_zero]
    · rw [hd, g2, Int.add_zero]
  · have := g5 a c h
    rw [Int.add_zero, Int.add_zero] at this
    rw [this, h3.b]; rfl

/-! ### The part -/

theorem PD.loc_box {d : PD} (hd : d ∈ pds) {f w u} (h : d.Loc f w u) : (-28 ≤ w ∧ w ≤ 8) ∧ -17 ≤ u ∧ u ≤ 34 := by
  obtain ⟨_, h1, h2, h3, h4, _⟩ := pds_num d hd
  obtain ⟨l1, l2, l3, l4, l5⟩ := h
  have := h3 f
  unfold PD.along at l3
  unfold PD.Reg at l4
  cases hc : d.p.corner
  · simp only [hc] at l3 l4 l5; simp at l3 l4; omega
  · have := h4 hc
    have := l5 hc
    simp only [hc, if_true] at l3; omega

theorem partL {d : PD} (hd : d ∈ pds) (f : Bool) {t : State} (hp : At t 0 (-16) 1 0)
    (hU : ∀ a c, d.Loc f a c → t.black a c = d.pre f a c) :
    turns t 0 (d.pass f).length = d.pass f ∧ (∀ a c, d.touch f a c = false → (run (d.pass f).length t).black a c = t.black a c) ∧
    (if d.p.corner then At (run (d.pass f).length t) (d.dx - 12) (d.dy f) 0 1 else At (run (d.pass f).length t) d.dx (d.dy f + 12) 1 0) ∧
    (∀ a c, d.Loc f a c → (d.along f a c ≤ 10 → d.Reg (!f) (a - 2) (c - d.p.sh f) →
        (run (d.pass f).length t).black a c = d.A (!f) (a - 2) (c - d.p.sh f)) ∧
      (11 ≤ d.along f a c → d.along f a c ≤ 12 → (run (d.pass f).length t).black a c = Mid (d.across f a c) (d.along f a c - 12))) := by
  obtain ⟨c1, c2⟩ := pds_chk d hd f
  unfold PD.chk2 at c2
  rw [Bool.and_eq_true] at c2
  have hpre : ∀ a c, d.Loc f a c → cellW (d.N f) a c = d.pre f a c := by
    intro a c h
    obtain ⟨b1, b2⟩ := PD.loc_box hd h
    have := boxAll_spec c2.1 b1 b2
    simpa [h] using this
  obtain ⟨h1, h2, e1, e0, N', p', h3, h4, h5⟩ := local_run (t := t) (N := d.N f) (x := 0) (y := -16) (l := d.pass f) (q := d.touch f)
    (d.Loc f) hp (by omega) (fun a c h => by rw [hU a c h, hpre a c h])
    (fun a c h => by
      simp only [PD.touch, decide_eq_true_eq] at h
      exact ⟨h.1, by omega, by omega, h.2.2.2.1, fun hc => by have := h.2.2.2.2.1 hc; omega⟩) c1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨k1, k2, k3⟩ := h3
  rw [k1] at h4
  refine ⟨h1, h2, ?_, fun a c h => ?_⟩
  · cases hc : d.p.corner
    · simp only [hc, Bool.false_eq_true, if_false, Prod.mk.injEq] at h4 k2
      rw [k2.1, k2.2] at h4; exact h4
    · simp only [hc, if_true, Prod.mk.injEq] at h4 k2; rw [k2.1, k2.2] at h4; exact h4
  · obtain ⟨b1, b2⟩ := PD.loc_box hd h
    have := boxAll_spec k3 b1 b2
    simp only [PD.post, h, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq] at this
    rw [h5 a c h]
    exact ⟨fun g1 g2 => this.1.resolve_left (fun g => g ⟨g1, g2⟩), fun g1 g2 => this.2.resolve_left (fun g => g ⟨g1, g2⟩)⟩

/-! ### One block of the wall -/

def wTouch (w u : Int) : Bool := decide (-12 ≤ w ∧ w ≤ 4 ∧ -1 ≤ u ∧ u ≤ 4)

def wChk : Bool :=
  (allBelow 17 fun i => allBelow 6 fun j => cellW wallN ((i : Int) - 12) ((j : Int) - 1) ==
    (if (j : Int) - 1 ≤ 0 then Mid ((i : Int) - 12) ((j : Int) - 1) else PW ((i : Int) - 12) ((j : Int) - 1)))

noncomputable def wRun : Bool :=
  folK 128 64 56 wTouch V (fun d1 d0 N' p' => decide (dec 128 64 56 p' = (0, 4)) && (decide ((hx d1 d0, hy d1 d0) = ((1 : Int), (0 : Int)))
    && allBelow 17 fun i => allBelow 6 fun j => cellW N' ((i : Int) - 12) ((j : Int) - 1) ==
      (if (j : Int) - 1 ≤ 2 then PW ((i : Int) - 14) ((j : Int) - 3) || decide (i < 2) && cellW N' ((i : Int) - 12) ((j : Int) - 1)
        else Mid ((i : Int) - 12) ((j : Int) - 5))))
    false true wallN 7232

theorem wChk_ok : wChk = true := by decide +kernel
theorem wRun_ok : wRun = true := by decide +kernel

theorem blockL {t : State} (hp : At t 0 0 1 0) (hm : ∀ w e, -12 ≤ w → w ≤ 4 → -1 ≤ e → e ≤ 0 → t.black w e = Mid w e)
    (hw : ∀ w u, -12 ≤ w → w ≤ 4 → 1 ≤ u → u ≤ 4 → t.black w u = PW w u) :
    turns t 0 32 = V ∧ At (run 32 t) 0 4 1 0 ∧ (∀ a c, wTouch a c = false → (run 32 t).black a c = t.black a c) ∧
    (∀ w u, -10 ≤ w → w ≤ 4 → -1 ≤ u → u ≤ 2 → (run 32 t).black w u = PW (w - 2) (u - 2)) ∧
    (∀ w u, -12 ≤ w → w ≤ 4 → 3 ≤ u → u ≤ 4 → (run 32 t).black w u = Mid w (u - 4)) := by
  have hc : ∀ a c, (-12 ≤ a ∧ a ≤ 4 ∧ -1 ≤ c ∧ c ≤ 4) → t.black a c = cellW wallN a c := by
    intro a c h
    have := allBelow_spec (allBelow_spec wChk_ok (a + 12).toNat (by omega)) (c + 1).toNat (by omega)
    rw [show ((a + 12).toNat : Int) - 12 = a by omega, show ((c + 1).toNat : Int) - 1 = c by omega, beq_iff_eq] at this
    rw [this]
    split
    · exact hm _ _ h.1 h.2.1 h.2.2.1 (by omega)
    · exact hw _ _ h.1 h.2.1 (by omega) h.2.2.2
  obtain ⟨h1, h2, e1, e0, N', p', h3, h4, h5⟩ := local_run (t := t) (N := wallN) (x := 0) (y := 0) (l := V) (q := wTouch)
    (fun a c => -12 ≤ a ∧ a ≤ 4 ∧ -1 ≤ c ∧ c ≤ 4) hp (by omega) hc (fun a c h => by simpa [wTouch] using h) wRun_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at h3
  obtain ⟨k1, k2, k3⟩ := h3
  rw [k1, k2.1, k2.2] at h4
  have key : ∀ a c, (-12 ≤ a ∧ a ≤ 4 ∧ -1 ≤ c ∧ c ≤ 4) → cellW N' a c =
      (if c ≤ 2 then PW (a - 2) (c - 2) || decide ((a + 12).toNat < 2) && cellW N' a c else Mid a (c - 4)) := by
    intro a c h
    have := allBelow_spec (allBelow_spec k3 (a + 12).toNat (by omega)) (c + 1).toNat (by omega)
    rw [show ((a + 12).toNat : Int) - 12 = a by omega, show ((c + 1).toNat : Int) - 1 = c by omega, beq_iff_eq,
      show ((a + 12).toNat : Int) - 14 = a - 2 by omega, show ((c + 1).toNat : Int) - 3 = c - 2 by omega,
      show ((c + 1).toNat : Int) - 5 = c - 4 by omega] at this
    exact this
  refine ⟨h1, h4, h2, fun w u g1 g2 g3 g4 => ?_, fun w u g1 g2 g3 g4 => ?_⟩
  · have h6 := h5 w u ⟨by omega, g2, g3, by omega⟩
    have h7 := key w u ⟨by omega, g2, g3, by omega⟩
    rw [if_pos g4, show decide ((w + 12).toNat < 2) = false by simp; omega, Bool.false_and, Bool.or_false] at h7
    rw [← h7]; exact h6
  · have h6 := h5 w u ⟨g1, g2, by omega, g4⟩
    have h7 := key w u ⟨g1, g2, by omega, g4⟩
    rw [if_neg (by omega)] at h7
    rw [← h7]; exact h6

/-! ### Facts about the boards -/

theorem PW_pos {w u : Int} (h : 0 < w) : PW w u = false := by unfold PW; rw [decide_eq_false (by omega)]; rfl
theorem Mid_pos {w u : Int} (h : 0 < w) : Mid w u = false := by unfold Mid; rw [decide_eq_false (by omega)]; rfl
theorem PW_mod {w u u' : Int} (h : u % 4 = u' % 4) : PW w u = PW w u' := by unfold PW; rw [h]

theorem high_bit {N k i : Nat} (h : Nat.beq (Nat.shiftRight N k) 0 = true) (hi : k ≤ i) : N.testBit i = false := by
  have h : N >>> k = 0 := Nat.eq_of_beq_eq_true h
  have := congrArg (fun M => M.testBit (i - k)) h
  simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at this
  rwa [show k + (i - k) = i by omega] at this

/-- nothing is black beyond the walls -/
theorem PD.A_white {d : PD} (hd : d ∈ pds) {f w u} (h : 4 < w ∨ (d.p.corner = true ∧ d.dy f + 4 < u)) : d.A f w u = false := by
  obtain ⟨_, n1, n2, n3, n4, _⟩ := pds_num d hd
  have n3 := n3 f
  obtain ⟨_, c2⟩ := pds_chk d hd f
  simp only [PD.chk2, Bool.and_eq_true] at c2
  obtain ⟨_, c3, c4, c5, _⟩ := c2
  have hcell : (4 < w ∨ (d.p.corner = true ∧ d.dy f + 4 < u)) → cellW (d.N f) w u = false := by
    intro h
    unfold cellW cell
    by_cases hw : 0 ≤ w + 64 ∧ w + 64 < (128 : Nat) ∧ 0 ≤ u + 56
    · rw [decide_eq_true hw, Bool.true_and]
      rcases h with h | ⟨hc, h⟩
      · by_cases hu : u < 44
        · have h1 := allBelow_spec c4 (u + 56).toNat (by omega)
          have h1 : (d.N f >>> (128 * (u + 56).toNat + 69)) % 2 ^ 59 = 0 := Nat.eq_of_beq_eq_true h1
          have h2 := congrArg (fun M => M.testBit ((w + 64).toNat - 69)) h1
          simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit] at h2
          rw [decide_eq_true (by omega), Bool.true_and] at h2
          rwa [show 128 * (u + 56).toNat + 69 + ((w + 64).toNat - 69) = (w + 64).toNat + 128 * (u + 56).toNat by omega] at h2
        · exact high_bit c3 (by omega)
      · rw [hc] at c5
        exact high_bit c5 (by omega)
    · rw [decide_eq_false hw]; rfl
  unfold PD.A
  by_cases h1 : u < -12
  · rw [if_pos h1]
    rcases h with h | h
    · exact PW_pos (by omega)
    · omega
  rw [if_neg h1]
  cases hc : d.p.corner
  · simp only [Bool.false_eq_true, if_false]
    rw [hc] at h hcell
    split
    · rcases h with h | h
      · exact PW_pos (by omega)
      · cases h.1
    · exact hcell h
  · simp only [if_true]
    have n4 := n4 hc
    split
    · rcases h with h | h
      · omega
      · exact PW_pos (by omega)
    · exact hcell h

/-- in front of the part the board is that of the wall -/
theorem PD.A_left {d : PD} (hd : d ∈ pds) {f w u} (hw : -12 ≤ w) (hu : u ≤ -12) : d.A f w u = PW w u := by
  by_cases h8 : 4 < w
  · rw [PD.A_white hd (.inl h8), PW_pos (by omega)]
  by_cases h : u < -12
  · unfold PD.A; rw [if_pos h]
  · obtain rfl : u = -12 := by omega
    obtain ⟨_, c2⟩ := pds_chk d hd f
    simp only [PD.chk2, Bool.and_eq_true] at c2
    have := allBelow_spec c2.2.2.2.2.2.1 (w + 28).toNat (by omega)
    rw [show ((w + 28).toNat : Int) - 28 = w by omega, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rw [this.resolve_right (by omega)]; exact PW_mod (by decide)

/-- behind the part it is that of the next wall -/
theorem PD.A_right {d : PD} (hd : d ∈ pds) {f w u} (hw : -12 ≤ d.across f w u) (hu : 8 ≤ d.along f w u) :
    d.A f w u = PW (d.across f w u) (d.along f w u) := by
  obtain ⟨_, n1, n2, n3, n4, _⟩ := pds_num d hd
  have n3 := n3 f
  obtain ⟨_, c2⟩ := pds_chk d hd f
  simp only [PD.chk2, Bool.and_eq_true] at c2
  have c6 := c2.2.2.2.2.2.2
  unfold PD.across at hw ⊢
  unfold PD.along at hu ⊢
  cases hc : d.p.corner
  · simp only [hc, Bool.false_eq_true, if_false] at hw hu c6 ⊢
    by_cases h : d.dy f + 8 < u
    · unfold PD.A; rw [if_neg (by omega), hc, if_neg (by decide), if_pos h]
    · obtain rfl : u = d.dy f + 8 := by omega
      by_cases h8 : 4 < w
      · rw [PD.A_white hd (.inl h8), PW_pos (by omega)]
      · have := allBelow_spec c6 (w - d.dx + 12).toNat (by omega)
        rw [show ((w - d.dx + 12).toNat : Int) = w - d.dx + 12 by omega, beq_iff_eq] at this
        rw [show w - d.dx + 12 - 12 = w - d.dx by omega, show d.dx - 12 + (w - d.dx + 12) = w by omega] at this
        rw [this]; exact PW_mod (by omega)
  · simp only [hc, if_true] at hw hu c6 ⊢
    have n4 := n4 hc
    by_cases h : w < d.dx - 8
    · unfold PD.A; rw [if_neg (by omega), hc, if_pos rfl, if_pos h]
    · obtain rfl : w = d.dx - 8 := by omega
      by_cases h8 : d.dy f + 4 < u
      · rw [PD.A_white hd (.inr ⟨hc, h8⟩), PW_pos (by omega)]
      · have := allBelow_spec c6 (u - d.dy f + 12).toNat (by omega)
        rw [show ((u - d.dy f + 12).toNat : Int) = u - d.dy f + 12 by omega, beq_iff_eq] at this
        rw [show u - d.dy f + 12 - 12 = u - d.dy f by omega, show d.dy f - 12 + (u - d.dy f + 12) = u by omega] at this
        rw [this]; exact PW_mod (by omega)

theorem PD.disp_eq {d : PD} (hd : d ∈ pds) (f : Bool) : disp (d.p.w f) = ⟨d.dx, d.dy f⟩ := by
  obtain ⟨_, c2⟩ := pds_chk d hd f
  simp only [PD.chk2, Bool.and_eq_true, decide_eq_true_eq] at c2
  exact c2.2.2.2.2.1.1

end Langton.Design
