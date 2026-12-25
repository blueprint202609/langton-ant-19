import LangtonAnt.Design.View
/-! # One block of the wall, one part: the description of the board is kept -/
set_option maxRecDepth 100000
namespace Langton.Design

variable {R : Rg}

/-- the squares near part `q + 1` and along the walls on both sides of it -/
def Rg.ZC (R : Rg) (q : Nat) (x y : Int) : Prop :=
  (R.d (q + 1)).Reg (R.f (q + 1)) x y ∧ -4 * R.b q + 8 ≤ y ∧ R.along (q + 1) x y ≤ 4 * R.b (q + 1) - 12

/-- the colours that the word of part `q + 1` needs -/
def Rg.T (R : Rg) (q : Nat) (x y : Int) : Bool := (R.d (q + 1)).A (R.f (q + 1)) x y

/-- The ant stands `j` blocks in front of part `p + 1`.  Around every part of the coming lap the board is as it should be;
near the wall that is being built the squares behind the ant are ready, those in front of it are as before. -/
structure Rg.Inv (R : Rg) (p : Nat) (j : Int) (Y : State) : Prop where
  ps : pos Y = R.sq (p + 1) 0 (-4 * j)
  hd : hdg Y = R.g (p + 1)
  far : ∀ q, p + 1 ≤ q → q + 2 ≤ p + R.N → ∀ x y, R.ZC q x y → bl Y (R.sq (q + 1) x y) = R.T q x y
  ahead : ∀ x y, R.ZC p x y → -4 * j + 1 ≤ y → bl Y (R.sq (p + 1) x y) = R.T p x y
  behind : ∀ q, q + 1 = p + R.N → ∀ x y, R.ZC q x y → R.along (q + 1) x y ≤ 4 * (R.b p - j) - 2 - R.sa p →
    bl Y (R.sq (q + 1) x y) = R.T q x y
  mid : ∀ w e, -12 ≤ w → -1 ≤ e → e ≤ 0 → bl Y (R.sq (p + 1) w (-4 * j + e)) = Mid w e

theorem Rg.Ok.N_ge (h : R.Ok) : 4 ≤ R.N := by
  have h1 := h.c4 0
  have h2 : ∀ k, R.cn 0 k ≤ k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => simp only [Rg.cn]; split <;> omega
  have := h2 R.N; omega

theorem Rg.Ok.reg_across (h : R.Ok) {n : Nat} {x y : Int} (hr : (R.d n).Reg (R.f n) x y) (hl : 5 ≤ R.along n x y) :
    -12 ≤ R.across n x y := by
  have hn := h.num n
  rw [Rg.along_eq] at hl
  rw [Rg.across_eq]
  unfold PD.Reg at hr
  have hdy : (R.d n).dy (R.f n) = R.dy n := rfl
  rw [hdy] at hr
  have hco : (R.d n).p.corner = R.co n := rfl
  rw [hco] at hr
  cases hc : R.co n
  · simp only [hc, Bool.false_eq_true, if_false, false_and, true_and, false_or] at hl hr ⊢; omega
  · have := hn.2.2.2.2.1 hc
    simp only [hc, Bool.true_eq_false, if_true, false_and, true_and, or_false] at hl hr ⊢; omega

/-- the colours behind a part are those of the wall -/
theorem Rg.Ok.T_right (h : R.Ok) {q : Nat} {x y : Int} (hr : (R.d (q + 1)).Reg (R.f (q + 1)) x y) (hl : 8 ≤ R.along (q + 1) x y) :
    R.T q x y = PW (R.across (q + 1) x y) (R.along (q + 1) x y) :=
  PD.A_right (h.hd _) (h.reg_across hr (by omega)) hl

theorem Rg.Ok.block (h : R.Ok) {p : Nat} {j : Int} {Y : State} (hI : R.Inv p j Y) (h5 : 5 ≤ j) (hj : j ≤ R.b p - 3) :
    turns Y 0 32 = V ∧ R.Inv p (j - 1) (run 32 Y) := by
  have hg := h.gu (p + 1)
  have np := h.num p
  have np1 := h.num (p + 1)
  have hN := h.N_ge
  have hZ : ∀ w u, -12 ≤ w → w ≤ 8 → -4 * R.b p + 8 ≤ u → u ≤ 0 → R.ZC p w u := by
    intro w u h1 h2 h3 h4
    refine ⟨.inl h1, h3, ?_⟩
    rw [Rg.along_eq]; split <;> omega
  -- the wall ahead of the ant
  have hahead : ∀ w u, -12 ≤ w → 1 ≤ u → u ≤ 8 → bl Y (R.sq (p + 1) w (-4 * j + u)) = PW w u := by
    intro w u h1 h2 h3
    by_cases hw : w ≤ 8
    · rw [hI.ahead _ _ (hZ w _ h1 hw (by omega) (by omega)) (by omega)]
      rw [Rg.T, PD.A_left (h.hd _) h1 (by omega)]; exact PW_mod (by omega)
    · rw [hI.ahead w _ ⟨.inl h1, by omega, by rw [Rg.along_eq]; split <;> omega⟩ (by omega)]
      rw [Rg.T, PD.A_white (h.hd _) (.inl (by omega)), PW_pos (by omega)]
  have hv : ∀ a c, (view (R.sq (p + 1) 0 (-4 * j)) (R.g (p + 1)) Y).black a c = bl Y (R.sq (p + 1) a (-4 * j + c)) := by
    intro a c; show bl Y _ = _; rw [sq_add]
  have hat : At (view (R.sq (p + 1) 0 (-4 * j)) (R.g (p + 1)) Y) 0 0 1 0 := by
    rw [view_at hg]
    refine ⟨?_, by rw [hI.hd, mul_one']⟩
    rw [sq_add, hI.ps]; congr 1; omega
  obtain ⟨b1, b2, b3, b4, b5⟩ := blockL hat (fun w e h1 _ h3 h4 => by rw [hv]; exact hI.mid w e h1 h3 h4)
    (fun w u h1 _ h3 h4 => by rw [hv]; exact hahead w u h1 h3 (by omega))
  rw [view_turns _ hg] at b1
  have hun := fun {P} => h.untouched (P := P) b3
  rw [view_run _ hg] at b2 b4 b5
  rw [view_at hg] at b2
  have hv' : ∀ a c, (view (R.sq (p + 1) 0 (-4 * j)) (R.g (p + 1)) (run 32 Y)).black a c = bl (run 32 Y) (R.sq (p + 1) a (-4 * j + c)) := by
    intro a c
    show bl (run 32 Y) ((R.sq (p + 1) 0 (-4 * j)).add ((R.g (p + 1)).mul ⟨a, c⟩)) = _
    rw [sq_add]
  -- a square of the same frame outside the block
  have hsame : ∀ w u, (4 < w ∨ u < -4 * j - 1 ∨ -4 * j + 4 < u) → bl (run 32 Y) (R.sq (p + 1) w u) = bl Y (R.sq (p + 1) w u) := by
    intro w u hc
    apply hun
    intro a c ht e
    have := h.sq_inj e
    simp only [wTouch, decide_eq_true_eq] at ht; omega
  refine ⟨b1, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [b2.1, sq_add]; congr 1; omega
  · rw [b2.2, mul_one']
  · -- the parts of the coming lap
    intro q hq1 hq2 x y hz
    rw [← hI.far q hq1 hq2 x y hz]
    apply hun
    intro a c ht e
    simp only [wTouch, decide_eq_true_eq] at ht
    obtain ⟨z1, z2, z3⟩ := hz
    by_cases hqp : q = p + 1
    · subst hqp
      rw [h.sq_next (p + 1)] at e
      have := h.sq_inj e
      rw [Rg.along_eq] at this
      cases hc : R.co (p + 1)
      · simp only [hc, Bool.false_eq_true, if_false] at this; omega
      · have := np1.2.2.2.2.1 hc
        simp only [hc, if_true] at *; omega
    · by_cases hx : -12 ≤ x
      · exact h.strips (p := p) (q := q) (x := a) (y := -4 * j + c) (x' := x) (y' := y) (by omega) (by omega) hx
          (.inl ⟨by omega, by omega, by omega⟩)
          (.inl ⟨z2, fun hc => by rw [Rg.along_eq, hc] at z3; simp only [Bool.false_eq_true, if_false] at z3; omega, by omega⟩) e.symm
      · rw [h.sq_next (q + 1)] at e
        have nq1 := h.num (q + 1)
        have hz' : -12 ≤ R.across (q + 1) x y ∧ (R.co (q + 1) = true → (R.d (q + 1)).dx + 13 ≤ R.along (q + 1) x y)
            ∧ (R.co (q + 1) = false → -4 ≤ R.along (q + 1) x y) := by
          rw [Rg.across_eq, Rg.along_eq]
          unfold PD.Reg at z1
          have hdy : (R.d (q + 1)).dy (R.f (q + 1)) = R.dy (q + 1) := rfl
          have hco : (R.d (q + 1)).p.corner = R.co (q + 1) := rfl
          rw [hdy, hco] at z1
          cases hc : R.co (q + 1)
          · have := h.dx5 _ hc
            simp only [hc, Bool.false_eq_true, if_false, false_and, true_and, false_or] at z1 ⊢
            exact ⟨by omega, (fun h => h.elim), (fun _ => by omega)⟩
          · simp only [hc, Bool.true_eq_false, if_true, false_and, true_and, or_false] at z1 ⊢
            exact ⟨by omega, (fun _ => by omega), (fun h => h.elim)⟩
        refine h.strips (p := p) (q := q + 1) (x := a) (y := -4 * j + c) (by omega) (by omega) hz'.1
          (.inl ⟨by omega, by omega, by omega⟩) (.inr ⟨⟨fun hc => ?_, fun hc => ?_⟩, by omega, by omega⟩) e.symm
        · have := hz'.2.1 hc; omega
        · have := hz'.2.2 hc; omega
  · -- the wall ahead
    intro x y hz hy
    rw [hsame _ _ (by omega)]
    exact hI.ahead x y hz (by omega)
  · -- the wall behind
    intro q hq x y hz hl
    have hback := h.sq_back p x y
    rw [← hq] at hback
    have hsa := h.sa_num p
    by_cases hold : R.along (q + 1) x y ≤ 4 * (R.b p - j) - 2 - R.sa p
    · rw [← hI.behind q hq x y hz hold, hback, hsame _ _ (by omega)]
    · have hac := h.reg_across hz.1 (by omega)
      rw [h.T_right hz.1 (by omega), hback]
      generalize R.across (q + 1) x y = A at *
      generalize R.along (q + 1) x y = L at *
      by_cases hA : A + 2 ≤ 4
      · have := b4 (A + 2) (L - 4 * R.b p + R.sa p + 4 * j) (by omega) hA (by omega) (by omega)
        rw [hv'] at this
        rw [show -4 * j + (L - 4 * R.b p + R.sa p + 4 * j) = L - 4 * R.b p + R.sa p by omega] at this
        rw [this, show A + 2 - 2 = A by omega]; exact PW_mod (by omega)
      · rw [hsame _ _ (by omega), PW_pos (by omega)]
        by_cases hu : L - 4 * R.b p + R.sa p ≤ -4 * j
        · have := hI.mid (A + 2) (L - 4 * R.b p + R.sa p + 4 * j) (by omega) (by omega) (by omega)
          rw [show -4 * j + (L - 4 * R.b p + R.sa p + 4 * j) = L - 4 * R.b p + R.sa p by omega] at this
          rw [this, Mid_pos (by omega)]
        · have := hahead (A + 2) (L - 4 * R.b p + R.sa p + 4 * j) (by omega) (by omega) (by omega)
          rw [show -4 * j + (L - 4 * R.b p + R.sa p + 4 * j) = L - 4 * R.b p + R.sa p by omega] at this
          rw [this, PW_pos (by omega)]
  · -- the front
    intro w e h1 h2 h3
    by_cases hw : w ≤ 4
    · have := b5 w (e + 4) h1 hw (by omega) (by omega)
      rw [hv'] at this
      rw [show -4 * (j - 1) + e = -4 * j + (e + 4) by omega, this]; congr 1; omega
    · rw [hsame _ _ (by omega), show -4 * (j - 1) + e = -4 * j + (e + 4) by omega, hahead _ _ h1 (by omega) (by omega),
        PW_pos (by omega), Mid_pos (by omega)]

/-- the pass through a part -/
theorem Rg.Ok.part (h : R.Ok) {p : Nat} {Y : State} (hI : R.Inv p 4 Y) :
    turns Y 0 ((R.d (p + 1)).pass (R.f (p + 1))).length = (R.d (p + 1)).pass (R.f (p + 1)) ∧
      R.Inv (p + 1) (R.b (p + 1) - 3) (run ((R.d (p + 1)).pass (R.f (p + 1))).length Y) := by
  have hg := h.gu (p + 1)
  have np := h.num p
  have np1 := h.num (p + 1)
  have hN := h.N_ge
  have hsa := h.sa_num p
  have hsa1 := h.sa_num (p + 1)
  have hbl := h.b_lap p
  have hbl1 := h.b_lap (p + 1)
  have hdy : (R.d (p + 1)).dy (R.f (p + 1)) = R.dy (p + 1) := rfl
  have hco : (R.d (p + 1)).p.corner = R.co (p + 1) := rfl
  have halong : ∀ x y, (R.d (p + 1)).along (R.f (p + 1)) x y = R.along (p + 1) x y := fun _ _ => rfl
  have hacross : ∀ x y, (R.d (p + 1)).across (R.f (p + 1)) x y = R.across (p + 1) x y := fun _ _ => rfl
  generalize hlen : ((R.d (p + 1)).pass (R.f (p + 1))).length = len
  have hv : ∀ Y a c, (view (R.sq (p + 1) 0 0) (R.g (p + 1)) Y).black a c = bl Y (R.sq (p + 1) a c) := by
    intro Y a c
    show bl Y ((R.sq (p + 1) 0 0).add ((R.g (p + 1)).mul ⟨a, c⟩)) = _
    rw [sq_add, Int.zero_add]
  have hat : At (view (R.sq (p + 1) 0 0) (R.g (p + 1)) Y) 0 (-16) 1 0 := by
    rw [view_at hg]
    refine ⟨?_, by rw [hI.hd, mul_one']⟩
    rw [sq_add, hI.ps]; congr 1
  -- the board in front of the ant, near the part
  have hknow : ∀ a c, (R.d (p + 1)).Reg (R.f (p + 1)) a c → -15 ≤ c → R.along (p + 1) a c ≤ 16 → bl Y (R.sq (p + 1) a c) = R.T p a c := by
    intro a c h1 h2 h3
    exact hI.ahead a c ⟨h1, by omega, by omega⟩ (by omega)
  have hfront : ∀ a c, -12 ≤ a → -17 ≤ c → c ≤ -16 → bl Y (R.sq (p + 1) a c) = Mid a (c + 16) := by
    intro a c h1 h2 h3
    have := hI.mid a (c + 16) h1 (by omega) (by omega)
    rwa [show (-4 * 4 + (c + 16) : Int) = c by omega] at this
  obtain ⟨b1, b2, b3, b4⟩ := partL (h.hd (p + 1)) (R.f (p + 1)) hat (fun a c hl => by
    rw [hv]
    obtain ⟨l1, l2, l3, l4, l5⟩ := hl
    unfold PD.pre
    by_cases hc : c ≤ -16
    · rw [if_pos hc]
      refine hfront a c ?_ l1 hc
      rcases l4 with l4 | l4 | l4
      · exact l4
      · rw [hdy] at l4; omega
      · rw [hdy, hco] at l4; have := h.dx5 _ l4.1; omega
    · rw [if_neg hc]; exact hknow a c l4 (by omega) l3)
  rw [hlen] at b1 b2 b3 b4
  rw [view_turns _ hg] at b1
  have hun := fun {P} => h.untouched (P := P) b2
  rw [view_run _ hg] at b3 b4
  simp only [hv, halong, hacross] at b4
  have htouch : ∀ a c, (R.d (p + 1)).touch (R.f (p + 1)) a c = true → -17 ≤ c ∧ a ≤ 4 ∧ R.along (p + 1) a c ≤ 12 ∧
      (R.co (p + 1) = true → c ≤ R.dy (p + 1) + 4 ∧ (-12 ≤ a ∨ R.dy (p + 1) - 12 ≤ c)) ∧ (R.co (p + 1) = false → -12 ≤ a) := by
    intro a c ht
    simp only [PD.touch, decide_eq_true_eq, halong, hco, hdy] at ht
    refine ⟨ht.1, ht.2.1, ht.2.2.1, fun hc => ⟨ht.2.2.2.2.1 hc, ?_⟩, ht.2.2.2.2.2⟩
    rcases ht.2.2.2.1 with l4 | l4 | l4
    · exact .inl l4
    · exact .inr l4.2
    · rw [hco, hc] at l4; cases l4.1
  have hsame : ∀ w u, (4 < w ∨ u < -17 ∨ 12 < R.along (p + 1) w u ∨ (R.co (p + 1) = true ∧ R.dy (p + 1) + 4 < u)) →
      bl (run len Y) (R.sq (p + 1) w u) = bl Y (R.sq (p + 1) w u) := by
    intro w u hc
    apply hun
    intro a c ht e
    rw [Int.zero_add] at e
    obtain ⟨rfl, rfl⟩ := h.sq_inj e
    have := htouch _ _ ht
    rcases hc with hc | hc | hc | hc
    · omega
    · omega
    · omega
    · have := (this.2.2.2.1 hc.1).1; omega
  refine ⟨b1, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- the new position
    cases hc : R.co (p + 1)
    · rw [hco, hc, if_neg (by decide), view_at hg] at b3
      rw [b3.1, sq_add, h.sq_next, Rg.across_eq, Rg.along_eq, hc, hdy]
      simp only [Bool.false_eq_true, if_false]
      congr 1 <;> omega
    · rw [hco, hc, if_pos rfl, view_at hg] at b3
      rw [b3.1, sq_add, h.sq_next, Rg.across_eq, Rg.along_eq, hc, hdy]
      simp only [if_true]
      congr 1 <;> omega
  · cases hc : R.co (p + 1)
    · rw [hco, hc, if_neg (by decide), view_at hg] at b3
      rw [b3.2, mul_one', h.gs (p + 1), hc]; rfl
    · rw [hco, hc, if_pos rfl, view_at hg] at b3
      rw [b3.2, h.gs (p + 1), hc]; rfl
  · -- the parts of the coming lap
    intro q hq1 hq2 x y hz
    obtain ⟨z1, z2, z3⟩ := id hz
    by_cases hqN : q + 1 = p + R.N
    · have hback := h.sq_back p x y
      rw [← hqN] at hback
      have hbq : R.b (q + 1) = R.b (p + R.N) := by rw [hqN]
      by_cases hold : R.along (q + 1) x y ≤ 4 * (R.b p - 4) - 2 - R.sa p
      · rw [← hI.behind q hqN x y hz hold, hback, hsame _ _ (by omega)]
      · have hac := h.reg_across z1 (by omega)
        rw [h.T_right z1 (by omega), hback]
        generalize R.across (q + 1) x y = A at *
        generalize R.along (q + 1) x y = L at *
        generalize hY : L - 4 * R.b p + R.sa p = c at *
        have hcs : c ≤ R.sh (p + 1) - 12 := by omega
        have hal : R.along (p + 1) (A + 2) c ≤ 10 := by rw [Rg.along_eq]; split <;> omega
        have hreg : (R.d (p + 1)).Reg (R.f (p + 1)) (A + 2) c := .inl (by omega)
        by_cases hA : A + 2 ≤ 8
        · have := (b4 (A + 2) c ⟨by omega, hA, by rw [halong]; omega, hreg, fun hc => by rw [hdy]; omega⟩).1 hal (.inl (by omega))
          rw [this, PD.A_left (h.hd _) (by omega) (by show c - R.sh (p + 1) ≤ -12; omega), show A + 2 - 2 = A by omega]
          apply PW_mod
          have h6 := (pds_num _ (h.hd (p + 1))).2.2.2.2.2.1 (R.f (p + 1))
          omega
        · rw [hsame _ _ (by omega), PW_pos (by omega)]
          by_cases hu : c ≤ -16
          · rw [hfront _ _ (by omega) (by omega) hu, Mid_pos (by omega)]
          · rw [hknow _ _ hreg (by omega) (by omega)]; exact PD.A_white (h.hd _) (.inl (by omega))
    · have hold := hI.far q (by omega) (by omega) x y hz
      rw [← hold]
      apply hun
      intro a c ht e
      rw [Int.zero_add] at e
      obtain ⟨t1, t2, t3, t4, t5⟩ := htouch _ _ ht
      rw [Rg.along_eq] at t3
      -- the touched square as an element of a strip
      have hT : (-12 ≤ a ∧ -4 * R.b p + 11 ≤ c ∧ c ≤ R.dy (p + 1) + 12) ∨ (R.co (p + 1) = true ∧ a < -12 ∧ -12 ≤ c - R.dy (p + 1)) := by
        cases hc : R.co (p + 1)
        · simp only [hc, Bool.false_eq_true, if_false] at t3; have := t5 hc; omega
        · simp only [hc, if_true] at t3; have := t4 hc
          by_cases ha : -12 ≤ a
          · exact .inl ⟨ha, by omega, by omega⟩
          · exact .inr ⟨rfl, by omega, by omega⟩
      -- the square near part `q + 1` as an element of a strip
      have hZ : (-12 ≤ x ∧ (R.co (q + 1) = false → y ≤ R.dy (q + 1) + 4 * R.b (q + 1) - 12)) ∨
          (-12 ≤ R.across (q + 1) x y ∧ (R.co (q + 1) = true → (R.d (q + 1)).dx + 13 ≤ R.along (q + 1) x y)
            ∧ (R.co (q + 1) = false → -4 ≤ R.along (q + 1) x y)) := by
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
            exact ⟨by omega, (fun h => h.elim), (fun _ => by omega)⟩
          · simp only [hc, Bool.true_eq_false, if_true, false_and, true_and, or_false] at z1 ⊢
            exact ⟨by omega, (fun _ => by omega), (fun h => h.elim)⟩
      rcases hT with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · rcases hZ with ⟨y1, y2⟩ | ⟨y1, y2, y3⟩
        · exact h.strips (p := p) (q := q) (by omega) a1 y1 (.inl ⟨a2, a3, by omega⟩) (.inl ⟨z2, y2, by omega⟩) e.symm
        · rw [h.sq_next (q + 1)] at e
          refine h.strips (p := p) (q := q + 1) (by omega) a1 y1 (.inl ⟨a2, a3, by omega⟩) (.inr ⟨⟨fun hc => ?_, fun hc => ?_⟩, by omega, by omega⟩) e.symm
          · have := y2 hc; omega
          · have := y3 hc; omega
      · rw [h.sq_next (p + 1) a c, Rg.across_eq, Rg.along_eq] at e
        simp only [a1, if_true] at e t3
        rcases hZ with ⟨y1, y2⟩ | ⟨y1, y2, y3⟩
        · exact h.strips (p := p + 1) (q := q) (by omega) a3 y1 (.inr ⟨a1, by omega, by omega, by omega⟩) (.inl ⟨z2, y2, by omega⟩) e.symm
        · rw [h.sq_next (q + 1)] at e
          refine h.strips (p := p + 1) (q := q + 1) (by omega) a3 y1 (.inr ⟨a1, by omega, by omega, by omega⟩) (.inr ⟨⟨fun hc => ?_, fun hc => ?_⟩, by omega, by omega⟩) e.symm
          · have := y2 hc; omega
          · have := y3 hc; omega
  · -- the wall ahead
    intro x y hz hy
    have hold := hI.far (p + 1) (Nat.le_refl _) (by omega) x y hz
    rw [← hold]
    obtain ⟨x0, y0, e1, e2⟩ := Rg.sq_shift (R := R) (p + 1) x (y + 4 * R.b (p + 1))
    have e := h.sq_next (p + 1) x0 y0
    rw [e1, e2, show y + 4 * R.b (p + 1) - 4 * R.b (p + 1) = y by omega] at e
    rw [← e]; apply hsame; omega
  · -- the wall behind, and the part itself in the next lap
    intro q hq x y hz hl
    obtain rfl : q = p + R.N := by omega
    have hf : R.f (p + R.N + 1) = !R.f (p + 1) := by rw [show p + R.N + 1 = p + 1 + R.N by omega, h.alt]
    have hdd : R.d (p + R.N + 1) = R.d (p + 1) := by rw [show p + R.N + 1 = p + 1 + R.N by omega, h.per]
    obtain ⟨z1, z2, z3⟩ := id hz
    have hlapsq := h.sq_lap (p + 1) (x + 2) (y + R.sh (p + 1))
    rw [show p + 1 + R.N = p + R.N + 1 by omega, show x + 2 - 2 = x by omega, show y + R.sh (p + 1) - R.sh (p + 1) = y by omega] at hlapsq
    rw [← hlapsq]
    have h6 := (pds_num _ (h.hd (p + 1))).2.2.2.2.2.2 (R.f (p + 1))
    have h7 := (pds_num _ (h.hd (p + 1))).2.2.2.2.2.1 (R.f (p + 1))
    have hsh : (R.d (p + 1)).p.sh (R.f (p + 1)) = R.sh (p + 1) := rfl
    have hsg : R.sg (p + 1) = (R.d (p + 1)).p.sh (R.f (p + 1)) + (R.d (p + 1)).dy (!R.f (p + 1)) - (R.d (p + 1)).dy (R.f (p + 1)) := by
      unfold Rg.sg Rg.sh Rg.dy; rw [h.per, h.alt]
    have hdyn : R.dy (p + R.N + 1) = (R.d (p + 1)).dy (!R.f (p + 1)) := by unfold Rg.dy; rw [hdd, hf]
    have hcon : R.co (p + R.N + 1) = R.co (p + 1) := by unfold Rg.co; rw [hdd]
    rw [hsh, hdy] at h6 hsg
    rw [hsh] at h7
    have hT : R.T (p + R.N) x y = (R.d (p + 1)).A (!R.f (p + 1)) x y := by unfold Rg.T; rw [hdd, hf]
    rw [hT]
    have hal : R.along (p + 1) (x + 2) (y + R.sh (p + 1)) = R.along (p + R.N + 1) x y + R.sa (p + 1) := by
      rw [Rg.along_eq, Rg.along_eq, hcon, hdd, hdyn]; unfold Rg.sa
      cases hc : R.co (p + 1)
      · simp only [Bool.false_eq_true, if_false]; omega
      · simp only [if_true]; omega
    have hal10 : R.along (p + 1) (x + 2) (y + R.sh (p + 1)) ≤ 10 := by omega
    -- the square is described in the present lap, too
    have hz1 : -12 ≤ x ∨ (R.co (p + 1) = true ∧ R.dy (p + R.N + 1) - 12 ≤ y) ∨
        (R.co (p + 1) = false ∧ -12 ≤ x - (R.d (p + 1)).dx ∧ -12 ≤ (x - (R.d (p + 1)).dx) + (y - R.dy (p + R.N + 1))) := by
      have := z1; unfold PD.Reg at this
      rw [hdd, hco, hf] at this
      rw [hdyn]; exact this
    have hreg : (R.d (p + 1)).Reg (R.f (p + 1)) (x + 2) (y + R.sh (p + 1)) := by
      unfold PD.Reg; rw [hco, hdy]
      rcases hz1 with h1 | h1 | h1
      · left; omega
      · right; left; refine ⟨h1.1, ?_⟩; have := h6.2.2.2 h1.1; omega
      · right; right; refine ⟨h1.1, by omega, by omega⟩
    by_cases hlow : y + R.sh (p + 1) ≤ -18
    · -- the old wall behind
      rw [hsame _ _ (by omega)]
      have hx : -12 ≤ x := by
        rcases hz1 with h1 | h1 | h1
        · exact h1
        · have := (pds_num _ (h.hd (p + 1))).2.2.2.1 (!R.f (p + 1)); omega
        · have := (pds_num _ (h.hd (p + 1))).2.2.2.1 (!R.f (p + 1)); have := h.dx5 _ h1.1; omega
      rw [PD.A_left (h.hd _) hx (by omega)]
      obtain ⟨q, hq⟩ : ∃ q, q + 1 = p + R.N := ⟨p + R.N - 1, by omega⟩
      obtain ⟨x0, y0, e1, e2⟩ := Rg.sq_shift (R := R) (p + R.N) x (y + R.sh (p + 1) + 4 * R.b p - R.sa p)
      have e := h.sq_back p x0 y0
      rw [e1, e2, show y + R.sh (p + 1) + 4 * R.b p - R.sa p - 4 * R.b p + R.sa p = y + R.sh (p + 1) by omega] at e
      rw [← e, ← hq]
      rw [← hq] at e1 e2
      have nq1 := h.num (q + 1)
      have nq := h.num q
      have hbq : R.b (q + 1) = R.b (p + R.N) := by rw [hq]
      have hz0 : R.ZC q x0 y0 := by
        refine ⟨?_, ?_, by omega⟩
        · unfold PD.Reg
          show -12 ≤ x0 ∨ (R.co (q + 1) = true ∧ R.dy (q + 1) - 12 ≤ y0) ∨
            (R.co (q + 1) = false ∧ -12 ≤ x0 - (R.d (q + 1)).dx ∧ -12 ≤ (x0 - (R.d (q + 1)).dx) + (y0 - R.dy (q + 1)))
          rw [Rg.across_eq] at e1; rw [Rg.along_eq] at e2
          cases hc : R.co (q + 1)
          · simp only [hc, Bool.false_eq_true, if_false] at e1 e2; right; right; exact ⟨rfl, by omega, by omega⟩
          · simp only [hc, if_true] at e1 e2; right; left; exact ⟨rfl, by omega⟩
        · rw [Rg.across_eq] at e1; rw [Rg.along_eq] at e2
          cases hc : R.co (q + 1)
          · simp only [hc, Bool.false_eq_true, if_false] at e1 e2; omega
          · simp only [hc, if_true] at e1 e2; omega
      rw [hI.behind q hq x0 y0 hz0 (by omega), h.T_right hz0.1 (by omega), e1, e2]
      exact PW_mod (by omega)
    · by_cases hin : x + 2 ≤ 8 ∧ (R.co (p + 1) = true → y + R.sh (p + 1) ≤ R.dy (p + 1) + 8)
      · have := (b4 (x + 2) (y + R.sh (p + 1)) ⟨by omega, hin.1, by rw [halong]; omega, hreg, hin.2⟩).1 hal10 (by
          rw [hsh, show x + 2 - 2 = x by omega, show y + R.sh (p + 1) - R.sh (p + 1) = y by omega]
          have := z1; rw [hdd, hf] at this; exact this)
        rw [hsh, show x + 2 - 2 = x by omega, show y + R.sh (p + 1) - R.sh (p + 1) = y by omega] at this
        exact this
      · -- far outside: white before and after
        have hw : 4 < x ∨ (R.co (p + 1) = true ∧ R.dy (p + 1) + 8 < y + R.sh (p + 1)) := by
          by_cases hx8 : x + 2 ≤ 8
          · right
            cases hc : R.co (p + 1)
            · exact (hin ⟨hx8, fun h => by rw [hc] at h; cases h⟩).elim
            · refine ⟨rfl, ?_⟩
              apply Int.lt_of_not_ge; intro hge
              exact hin ⟨hx8, fun _ => hge⟩
          · left; omega
        rw [hsame _ _ (by rcases hw with hw | hw; exact .inl (by omega); exact .inr (.inr (.inr ⟨hw.1, by omega⟩)))]
        rw [PD.A_white (h.hd _) (f := !R.f (p + 1)) (w := x) (u := y) (by
          rcases hw with hw | hw
          · exact .inl hw
          · right; refine ⟨hw.1, ?_⟩; have := h6.2.2.2 hw.1; omega)]
        by_cases hu : y + R.sh (p + 1) ≤ -16
        · rcases hw with hw | hw
          · rw [hfront _ _ (by omega) (by omega) hu, Mid_pos (by omega)]
          · omega
        · rw [hknow _ _ hreg (by omega) (by omega)]
          exact PD.A_white (h.hd _) (by
            rcases hw with hw | hw
            · exact .inl (by omega)
            · exact .inr ⟨hw.1, by rw [hdy]; omega⟩)
  · -- the front
    intro w e h1 h2 h3
    obtain ⟨x0, y0, e1, e2⟩ := Rg.sq_shift (R := R) (p + 1) w (e + 12)
    have he := h.sq_next (p + 1) x0 y0
    rw [e1, e2, show e + 12 - 4 * R.b (p + 1) = -4 * (R.b (p + 1) - 3) + e by omega] at he
    rw [← he]
    have hreg : (R.d (p + 1)).Reg (R.f (p + 1)) x0 y0 := by
      unfold PD.Reg; rw [hco, hdy]
      rw [Rg.across_eq] at e1; rw [Rg.along_eq] at e2
      cases hc : R.co (p + 1)
      · simp only [hc, Bool.false_eq_true, if_false] at e1 e2; right; right; exact ⟨rfl, by omega, by omega⟩
      · simp only [hc, if_true] at e1 e2; right; left; exact ⟨rfl, by omega⟩
    have hy0 : -15 ≤ y0 := by
      rw [Rg.across_eq] at e1; rw [Rg.along_eq] at e2
      cases hc : R.co (p + 1)
      · simp only [hc, Bool.false_eq_true, if_false] at e1 e2; omega
      · simp only [hc, if_true] at e1 e2; omega
    by_cases hin : x0 ≤ 8 ∧ (R.co (p + 1) = true → y0 ≤ R.dy (p + 1) + 8)
    · have := (b4 x0 y0 ⟨by omega, hin.1, by rw [halong]; omega, hreg, hin.2⟩).2 (by omega) (by omega)
      rw [this, e1, e2]; congr 1; omega
    · have hw : 0 < w ∧ (4 < x0 ∨ (R.co (p + 1) = true ∧ R.dy (p + 1) + 4 < y0)) := by
        rw [Rg.across_eq] at e1; rw [Rg.along_eq] at e2
        cases hc : R.co (p + 1)
        · simp only [hc, Bool.false_eq_true, if_false] at e1 e2
          have : ¬ x0 ≤ 8 := fun h8 => hin ⟨h8, fun h => by rw [hc] at h; cases h⟩
          omega
        · have := np1.2.2.2.2.1 hc
          simp only [hc, if_true] at e1 e2
          have : ¬ y0 ≤ R.dy (p + 1) + 8 := fun h8 => hin ⟨by omega, fun _ => h8⟩
          exact ⟨by omega, .inr ⟨rfl, by omega⟩⟩
      rw [Mid_pos hw.1, hsame _ _ (by rcases hw.2 with hw | hw; exact .inl hw; exact .inr (.inr (.inr hw))), hknow _ _ hreg hy0 (by omega)]
      exact PD.A_white (h.hd _) hw.2

end Langton.Design
