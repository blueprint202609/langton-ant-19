import LangtonAnt.Macro
import LangtonAnt.ReadyM
/-! # A fast run: bands of the board, templates for walls and parts, highway test at the end -/
set_option maxRecDepth 100000
namespace Langton

theorem run_near : ∀ (n : Nat) (s : State), s.dx.natAbs + s.dy.natAbs = 1 →
    ((run n s).x - s.x).natAbs ≤ n ∧ ((run n s).y - s.y).natAbs ≤ n
  | 0, s, _ => by simp [run]
  | n + 1, s, h => by
    have h1 : (step s).dx.natAbs + (step s).dy.natAbs = 1 := by
      simp only [step]; split <;> omega
    have h2 : ((step s).x - s.x).natAbs ≤ 1 ∧ ((step s).y - s.y).natAbs ≤ 1 := by
      simp only [step]; split <;> omega
    have h3 := run_near n (step s) h1
    rw [run]; omega

theorem hx_hy (d1 d0 : Bool) : (hx d1 d0).natAbs + (hy d1 d0).natAbs = 1 := by cases d1 <;> cases d0 <;> decide

/-- a continuation that is only `true` on states that lead to the highway -/
def Sound (W : Nat) (o r : Int) (k : K) : Prop :=
  ∀ d1 d0 N p s, Rel W o r 0 d1 d0 N p s → k d1 d0 N p = true → Highway s

theorem Sound.guard {W o r k} (h : Sound W o r k) : Sound W o r (Langton.guard W k) := by
  intro d1 d0 N p s hr hk
  obtain ⟨h1, h2⟩ := guard_spec hr hk
  exact h _ _ _ _ _ (h1.mono (by omega)) h2

/-! ### Bands -/

def bBase (W p : Nat) : Nat := Nat.mul W (Nat.sub (Nat.div p W) 33)
def bCut (W N p : Nat) : Nat := Nat.mod (Nat.shiftRight N (bBase W p)) (Nat.pow 2 (Nat.mul W 67))

/-- `m ≤ 32` steps on 67 rows of the board -/
noncomputable def bandK (W m : Nat) (k : K) : K := fun d1 d0 N p =>
  cond (Nat.ble m 32 && (Nat.ble 33 (Nat.div p W) && safe W p))
    (sim W m (fun e1 e0 B q => k e1 e0 (Nat.xor N (Nat.shiftLeft (Nat.xor (bCut W N p) B) (bBase W p))) (Nat.add q (bBase W p)))
      d1 d0 (bCut W N p) (Nat.sub p (bBase W p))) false

theorem bandK_spec {W o r m k d1 d0 N p s} (h : Rel W o r 0 d1 d0 N p s) (hk : bandK W m k d1 d0 N p = true) :
    ∃ e1 e0 N' p', Rel W o r 0 e1 e0 N' p' (run m s) ∧ k e1 e0 N' p' = true := by
  unfold bandK at hk
  cases hc : (Nat.ble m 32 && (Nat.ble 33 (Nat.div p W) && safe W p))
  · rw [hc] at hk; cases hk
  rw [hc] at hk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨hm, hy, hs⟩ := hc
  have h32 := h.safe hs
  obtain ⟨p1, p2, p3, hp⟩ := h.pos
  have hW : 0 < W := by omega
  have hl := h32.l; have hu := h32.u; have hd := h32.d; have hpI := h.p
  have hdiv : Nat.div p W = (s.y + r).toNat := by
    show p / W = _
    rw [hp, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega)]; omega
  generalize hy0 : Nat.sub (Nat.div p W) 33 = y0 at *
  have hy0' : p / W - 33 = y0 := hy0
  have hdiv : p / W = (s.y + r).toNat := hdiv
  have hy : 33 ≤ p / W := hy
  have hb : bBase W p = W * y0 := by rw [bBase, hy0]; rfl
  have hbp : W * y0 ≤ p := by
    rw [hp]; exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left _ _)
  have hbit : ∀ i, i < W * 67 → (bCut W N p).testBit i = N.testBit (i + W * y0) := by
    intro i hi
    show ((N >>> bBase W p) % 2 ^ (W * 67)).testBit i = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb, decide_eq_true hi, Bool.true_and, Nat.add_comm]
  generalize hB : bCut W N p = B at *
  rw [hb] at hk
  let s' : State := { s with black := fun a c => cell W B (a + o) (c + (r - y0)) }
  have e1 : (W : Int) * (s.y + (r - y0)) = W * (s.y + r) - W * y0 := by
    rw [show s.y + (r - y0) = (s.y + r) - y0 by omega, Int.mul_sub]
  have h' : Rel W o (r - y0) 32 d1 d0 B (Nat.sub p (W * y0)) s' := by
    refine ⟨fun a c => rfl, ?_, h.dx, h.dy, hl, hu, ?_⟩
    · show ((p - W * y0 : Nat) : Int) = (s.x + o) + W * (s.y + (r - y0))
      rw [e1, Int.natCast_sub hbp, Int.natCast_mul]; omega
    · show (32 : Nat) ≤ s.y + (r - y0); omega
  obtain ⟨e1', e0', B', q', r1, r2⟩ := sim_spec m (m := 0) (h'.mono (by omega)) hk
  refine ⟨_, _, _, _, ?_, r2⟩
  have hnear : ∀ i, ((run i s').x - s.x).natAbs ≤ i ∧ ((run i s').y - s.y).natAbs ≤ i := fun i =>
    run_near i s' (by show s.dx.natAbs + s.dy.natAbs = 1; rw [h.dx, h.dy]; exact hx_hy _ _)
  refine graft h (h'.mono (Nat.zero_le _)) (show p = Nat.sub p (W * y0) + W * y0 from (Nat.sub_add_cancel hbp).symm)
    (fun a c => (0 ≤ a + o ∧ a + o < W) ∧ 0 ≤ c + (r - y0) ∧ c + (r - y0) < 67) ?_ ?_ r1 ?_ ?_
  · rintro a c ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨h1, h2, h3⟩, ?_, ?_⟩
    · show 0 ≤ a + o + ((s.x + o) - (s.x + o)) ∧ _ + ((s.x + o) - (s.x + o)) < _; omega
    · rw [hbit]
      have : W * (c + (r - y0)).toNat ≤ W * 66 := Nat.mul_le_mul_left _ (by omega)
      omega
  · intro i hi
    have := hnear i
    refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · have := hnear m
    show 0 ≤ (run m s').x + o + ((s.x + o) - (s.x + o)) ∧ (run m s').x + o + ((s.x + o) - (s.x + o)) < _
    omega
  · show 0 ≤ (s.y + r) - (s.y + (r - y0)); omega

theorem Sound.band {W o r m k} (h : Sound W o r k) : Sound W o r (bandK W m k) := by
  intro d1 d0 N p s hr hk
  obtain ⟨_, _, _, _, h1, h2⟩ := bandK_spec hr hk
  exact highway_run (h _ _ _ _ _ h1 h2)

/-! ### Templates -/

/-- `n` steps from the square `q`: colours `P` on the mask `M`, changes `F`, final square `q'`, final heading `e` -/
structure Tpl where
  n : Nat
  M : Nat
  P : Nat
  F : Nat
  q : Nat
  q' : Nat
  lo : Nat
  hi : Nat
  e1 : Bool
  e0 : Bool

def inM (W : Nat) (T : Tpl) (p : Nat) : Bool :=
  Nat.beq (Nat.land 1 (Nat.shiftRight T.M p)) 1 && (Nat.ble T.lo (Nat.mod p W) && Nat.ble (Nat.mod p W) T.hi)

noncomputable def simM (W : Nat) (T : Tpl) (n : Nat) (k : K) : K :=
  Nat.rec (motive := fun _ => K) k (fun _ ih => guard W (fun d1 d0 N p => cond (inM W T p) (sim W 1 ih d1 d0 N p) false)) n

noncomputable def Tpl.ok (W : Nat) (T : Tpl) (d1 d0 : Bool) : Bool :=
  Nat.ble 1 W && simM W T T.n (fun e1 e0 B q => Nat.beq (Nat.xor T.P B) T.F && (Nat.beq q T.q' && (e1 == T.e1 && (e0 == T.e0
    && (Nat.ble T.lo (Nat.mod q W) && Nat.ble (Nat.mod q W) T.hi))))) d1 d0 T.P T.q

/-- the board shows the colours of the template -/
def Tpl.fit (W : Nat) (T : Tpl) (X p : Nat) : Bool :=
  Nat.beq (Nat.land T.M X) T.P && (Nat.ble T.q p && (Nat.ble (Nat.mod T.q W) (Nat.add T.lo (Nat.mod p W))
    && Nat.ble (Nat.succ (Nat.add T.hi (Nat.mod p W))) (Nat.add W (Nat.mod T.q W))))

theorem simM_spec {W : Nat} {o r : Int} {T : Tpl} {k} (n : Nat) : ∀ {d1 d0 N p s}, Rel W o r 0 d1 d0 N p s → simM W T n k d1 d0 N p = true →
    (∀ i, i < n → ∃ q, T.M.testBit q = true ∧ T.lo ≤ q % W ∧ q % W ≤ T.hi ∧
      ((run i s).x + o).toNat + W * ((run i s).y + r).toNat = q ∧ (run i s).x + o = (q % W : Nat) ∧ 0 ≤ (run i s).y + r) ∧
    ∃ e1 e0 N' p', Rel W o r 0 e1 e0 N' p' (run n s) ∧ k e1 e0 N' p' = true := by
  induction n with
  | zero => intro d1 d0 N p s h hk; exact ⟨fun i hi => by omega, _, _, _, _, h, hk⟩
  | succ n ih =>
    intro d1 d0 N p s h hk
    obtain ⟨h1, h2⟩ := guard_spec h (k := fun d1 d0 N p => cond (inM W T p) (sim W 1 (simM W T n k) d1 d0 N p) false) hk
    have h2 : cond (inM W T p) (sim W 1 (simM W T n k) d1 d0 N p) false = true := h2
    cases hb : inM W T p
    · rw [hb] at h2; cases h2
    rw [hb] at h2
    obtain ⟨_, _, _, _, h3, h4⟩ := sim_spec 1 (m := 0) (h1.mono (by omega)) h2
    obtain ⟨h5, h6⟩ := ih h3 h4
    refine ⟨fun i hi => ?_, h6⟩
    cases i with
    | succ i => exact h5 i (by omega)
    | zero =>
      simp only [inM, Bool.and_eq_true, Nat.ble_eq] at hb
      obtain ⟨b1, b2, b3⟩ := hb
      have b1 := Nat.eq_of_beq_eq_true b1
      rw [land_one] at b1
      obtain ⟨p1, p2, p3, hp⟩ := h.pos
      refine ⟨p, ?_, b2, b3, hp.symm, ?_, p3⟩
      · cases hb : T.M.testBit p
        · rw [hb] at b1; cases b1
        · rfl
      · show s.x + o = _
        rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega

theorem Tpl.apply {W : Nat} {o r : Int} {T : Tpl} {d1 d0 N p s} (hok : T.ok W d1 d0 = true) (h : Rel W o r 0 d1 d0 N p s) {X : Nat}
    (hX : ∀ i, T.M.testBit i = true → X.testBit i = N.testBit (i + (p - T.q)))
    (hf : T.fit W X p = true) :
    Rel W o r 0 T.e1 T.e0 (Nat.xor N (Nat.shiftLeft T.F (Nat.sub p T.q))) (Nat.add T.q' (Nat.sub p T.q)) (run T.n s) := by
  simp only [Tpl.ok, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨hW, hok⟩ := hok
  simp only [Tpl.fit, Bool.and_eq_true, Nat.ble_eq] at hf
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have f1 : T.M &&& X = T.P := Nat.eq_of_beq_eq_true f1
  have f3 : T.q % W ≤ T.lo + p % W := f3
  have f4 : T.hi + p % W + 1 ≤ W + T.q % W := f4
  have hqm := Nat.mod_lt T.q hW
  have hqd := Nat.div_add_mod T.q W
  let s' : State := { black := fun a c => cell W T.P (a + 0) (c + 0), x := (T.q % W : Nat), y := (T.q / W : Nat), dx := hx d1 d0, dy := hy d1 d0 }
  have h' : Rel W 0 0 0 d1 d0 T.P T.q s' := by
    refine ⟨fun _ _ => rfl, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · show (T.q : Int) = ((T.q % W : Nat) + 0 : Int) + W * ((T.q / W : Nat) + 0)
      rw [Int.add_zero, Int.add_zero, ← Int.natCast_mul]; omega
    · show ((0 : Nat) : Int) ≤ ((T.q % W : Nat) : Int) + 0; omega
    · show ((T.q % W : Nat) : Int) + 0 + (0 : Nat) < W; omega
    · show ((0 : Nat) : Int) ≤ ((T.q / W : Nat) : Int) + 0; exact Int.add_nonneg (Int.natCast_nonneg _) (Int.le_refl _)
  obtain ⟨hv, e1, e0, B', q', r1, r2⟩ := simM_spec T.n h' hok
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at r2
  obtain ⟨g1, g2, rfl, rfl, g5, g6⟩ := r2
  have g1 := Nat.eq_of_beq_eq_true g1
  have g2 := Nat.eq_of_beq_eq_true g2
  subst g2
  obtain ⟨p1, p2, p3, hp⟩ := h.pos
  obtain ⟨u1, u2, u3, hu⟩ := r1.pos
  have hpx : p % W = (s.x + o).toNat := by rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hpy : p / W = (s.y + r).toNat := by
    rw [hp, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega)]; omega
  have hqx : T.q' % W = ((run T.n s').x + 0).toNat := by rw [hu, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdc : (s.x + o) - (s'.x + 0) = (p % W : Nat) - (T.q % W : Nat) := by
    show _ - (((T.q % W : Nat) : Int) + 0) = _; omega
  have g5 : T.lo ≤ T.q' % W := g5
  have g6 : T.q' % W ≤ T.hi := g6
  rw [← g1]
  refine graft h h' (show p = T.q + Nat.sub p T.q from (Nat.add_sub_cancel' f2).symm)
    (fun a c => ∃ q, T.M.testBit q = true ∧ T.lo ≤ q % W ∧ q % W ≤ T.hi ∧ (a + 0).toNat + W * (c + 0).toNat = q ∧ a + 0 = (q % W : Nat) ∧ 0 ≤ c + 0)
    ?_ hv r1 ?_ ?_
  · rintro a c ⟨q, a1, a2, a3, a4, a5, a6⟩
    have := Nat.mod_lt q hW
    rw [hdc]
    refine ⟨⟨by omega, by omega, a6⟩, ⟨by omega, by omega⟩, ?_⟩
    rw [a4, ← f1, Nat.testBit_and, a1, Bool.true_and, hX q a1]; rfl
  · rw [hdc]; omega
  · show 0 ≤ (s.y + r) - (((T.q / W : Nat) : Int) + 0)
    have : T.q / W ≤ p / W := Nat.div_le_div_right f2
    omega

/-- templates with a common starting square whose masks lie in the first `2 ^ sz` squares -/
structure Grp where
  q : Nat
  sz : Nat
  L : List Tpl

noncomputable def Grp.ok (W : Nat) (G : Grp) (d1 d0 : Bool) : Bool :=
  G.L.all fun T => T.ok W d1 d0 && (Nat.beq T.q G.q && Nat.beq (Nat.shiftRight T.M G.sz) 0)

/-- the first template that fits; `els` if there is none -/
noncomputable def firstT (W : Nat) (G : Grp) (k els : K) : K := fun d1 d0 N p =>
  (fun X : Nat => List.rec (motive := fun _ => Bool) (els d1 d0 N p)
    (fun T _ ih => cond (T.fit W X p) (k T.e1 T.e0 (Nat.xor N (Nat.shiftLeft T.F (Nat.sub p T.q))) (Nat.add T.q' (Nat.sub p T.q))) ih) G.L)
    (Nat.mod (Nat.shiftRight N (Nat.sub p G.q)) (Nat.pow 2 G.sz))

theorem firstT_sound {W : Nat} {o r : Int} {G : Grp} {k els d1 d0 N p s} (hG : G.ok W d1 d0 = true) (hk : Sound W o r k) (he : Sound W o r els)
    (h : Rel W o r 0 d1 d0 N p s) (hh : firstT W G k els d1 d0 N p = true) : Highway s := by
  unfold firstT at hh
  unfold Grp.ok at hG
  rw [List.all_eq_true] at hG
  obtain ⟨q, sz, L⟩ := G
  simp only at hG hh
  generalize hX : Nat.mod (Nat.shiftRight N (Nat.sub p q)) (Nat.pow 2 sz) = X at hh
  have hX : (N >>> (p - q)) % 2 ^ sz = X := hX
  induction L with
  | nil => exact he _ _ _ _ _ h hh
  | cons T L ih =>
    have hh : cond (T.fit W X p) (k T.e1 T.e0 (Nat.xor N (Nat.shiftLeft T.F (Nat.sub p T.q))) (Nat.add T.q' (Nat.sub p T.q)))
      (List.rec (motive := fun _ => Bool) (els d1 d0 N p)
    (fun T _ ih => cond (T.fit W X p) (k T.e1 T.e0 (Nat.xor N (Nat.shiftLeft T.F (Nat.sub p T.q))) (Nat.add T.q' (Nat.sub p T.q))) ih) L) = true := hh
    cases hf : T.fit W X p
    · rw [hf] at hh; exact ih (fun T' h' => hG T' (List.mem_cons_of_mem _ h')) hh
    · rw [hf] at hh
      have h1 := hG T (List.mem_cons_self ..)
      simp only [Bool.and_eq_true] at h1
      obtain ⟨h1, h2, h3⟩ := h1
      have h2 := Nat.eq_of_beq_eq_true h2
      have h3 : T.M >>> sz = 0 := Nat.eq_of_beq_eq_true h3
      refine highway_run (hk _ _ _ _ _ (T.apply h1 h (X := X) (fun i hi => ?_) hf) hh)
      have : i < sz := by
        apply Nat.lt_of_not_le; intro hle
        have h4 := congrArg (fun M => M.testBit (i - sz)) h3
        simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at h4
        rw [show sz + (i - sz) = i by omega, hi] at h4; cases h4
      rw [← hX, h2, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true this, Bool.true_and, Nat.add_comm]

/-- templates that do not change the heading, each applied if it fits -/
noncomputable def seqT (W : Nat) (L : List Tpl) (k : K) : K := fun d1 d0 =>
  List.rec (motive := fun _ => Nat → Nat → Bool) (k d1 d0)
    (fun T _ ih N p => cond (T.fit W (Nat.shiftRight N (Nat.sub p T.q)) p)
      (ih (Nat.xor N (Nat.shiftLeft T.F (Nat.sub p T.q))) (Nat.add T.q' (Nat.sub p T.q))) (ih N p)) L

noncomputable def seqOk (W : Nat) (L : List Tpl) (d1 d0 : Bool) : Bool :=
  L.all fun T => T.ok W d1 d0 && (T.e1 == d1 && T.e0 == d0)

theorem seqT_sound {W : Nat} {o r : Int} {L : List Tpl} {k d1 d0} (hL : seqOk W L d1 d0 = true) (hk : Sound W o r k) :
    ∀ {N p s}, Rel W o r 0 d1 d0 N p s → seqT W L k d1 d0 N p = true → Highway s := by
  unfold seqOk at hL
  rw [List.all_eq_true] at hL
  induction L with
  | nil => intro N p s h hh; exact hk _ _ _ _ _ h hh
  | cons T L ih =>
    intro N p s h hh
    have ih := @ih fun T' h' => hL T' (List.mem_cons_of_mem _ h')
    have hh : cond (T.fit W (Nat.shiftRight N (Nat.sub p T.q)) p)
      (seqT W L k d1 d0 (Nat.xor N (Nat.shiftLeft T.F (Nat.sub p T.q))) (Nat.add T.q' (Nat.sub p T.q))) (seqT W L k d1 d0 N p) = true := hh
    cases hf : T.fit W (Nat.shiftRight N (Nat.sub p T.q)) p
    · rw [hf] at hh; exact ih h hh
    · rw [hf] at hh
      have h1 := hL T (List.mem_cons_self ..)
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨h1, h2, h3⟩ := h1
      have h4 := T.apply h1 h (fun i _ => by
        show (N >>> (p - T.q)).testBit i = _
        rw [Nat.testBit_shiftRight, Nat.add_comm]) hf
      rw [h2, h3] at h4
      exact highway_run (ih h4 hh)

/-! ### The loop -/

/-- the tables, by heading -/
structure Tabs where
  A : Bool → Bool → Grp
  w : Bool → Bool → List Tpl
  B : Bool → Bool → Grp
  H : Bool → Bool → List Tpl
  R : Nat → RM

structure Tabs.Ok (W : Nat) (T : Tabs) : Prop where
  A : ∀ d1 d0, (T.A d1 d0).ok W d1 d0 = true
  w : ∀ d1 d0, seqOk W (T.w d1 d0) d1 d0 = true
  B : ∀ d1 d0, (T.B d1 d0).ok W d1 d0 = true
  H : ∀ d1 d0, seqOk W (T.H d1 d0) d1 d0 = true
  R : ∀ i, (T.R i).ok (hws i) W = true

/-- walls, part, walls, part, … -/
noncomputable def macroK (W : Nat) (T : Tabs) (fuel : Nat) (k : K) : K :=
  Nat.rec (motive := fun _ => K) k
    (fun _ m d1 d0 N p => seqT W (T.w d1 d0) (fun e1 e0 N p => firstT W (T.B e1 e0) m k e1 e0 N p) d1 d0 N p) fuel

theorem Sound.macro {W : Nat} {o r : Int} {T : Tabs} {k} (hT : T.Ok W) (hk : Sound W o r k) : ∀ fuel, Sound W o r (macroK W T fuel k)
  | 0 => hk
  | n + 1 => fun d1 d0 N p s h hh => by
    refine seqT_sound (k := fun e1 e0 N p => firstT W (T.B e1 e0) (macroK W T n k) k e1 e0 N p) (hT.w d1 d0) ?_ h hh
    intro d1 d0 N p s h hh
    exact firstT_sound (hT.B d1 d0) (Sound.macro hT hk n) hk h hh

/-- did 32 steps move the ant by 4 squares? -/
def moved (W p p' : Nat) : Bool :=
  Nat.beq (Nat.add p 4) p' || (Nat.beq (Nat.add p' 4) p || (Nat.beq (Nat.add p (Nat.mul W 4)) p' || Nat.beq (Nat.add p' (Nat.mul W 4)) p))

noncomputable def auto (W : Nat) (T : Tabs) (n : Nat) (k : K) : K :=
  Nat.rec (motive := fun _ => K) k (fun _ ih d1 d0 N p => bandK W 32 (fun e1 e0 N' p' =>
    cond (moved W p p') (firstT W (T.A e1 e0) (macroK W T 5000 ih) ih e1 e0 N' p') (ih e1 e0 N' p')) d1 d0 N p) n

theorem Sound.auto {W : Nat} {o r : Int} {T : Tabs} {k} (hT : T.Ok W) (hk : Sound W o r k) : ∀ n, Sound W o r (Langton.auto W T n k)
  | 0 => hk
  | n + 1 => fun d1 d0 N p s h hh => by
    have hi := Sound.auto hT hk n
    obtain ⟨e1, e0, N', p', h1, h2⟩ := bandK_spec (k := fun e1 e0 N' p' =>
      cond (moved W p p') (firstT W (T.A e1 e0) (macroK W T 5000 (Langton.auto W T n k)) (Langton.auto W T n k) e1 e0 N' p')
        (Langton.auto W T n k e1 e0 N' p')) h hh
    apply highway_run (m := 32)
    have h2 : cond (moved W p p') (firstT W (T.A e1 e0) (macroK W T 5000 (Langton.auto W T n k)) (Langton.auto W T n k) e1 e0 N' p')
        (Langton.auto W T n k e1 e0 N' p') = true := h2
    cases hm : moved W p p'
    · rw [hm] at h2; exact hi _ _ _ _ _ h1 h2
    · rw [hm] at h2; exact firstT_sound (hT.A e1 e0) (Sound.macro hT hi 5000) hi h1 h2

noncomputable def bands (W n : Nat) (k : K) : K := Nat.rec (motive := fun _ => K) k (fun _ ih => bandK W 32 ih) n

theorem Sound.bands {W o r k} (hk : Sound W o r k) : ∀ n, Sound W o r (Langton.bands W n k)
  | 0 => hk
  | n + 1 => (Sound.bands hk n).band

/-- hint for one case: direction `i` of the highway, `32 a + b` plain steps, `n` rounds of `auto`, `e` steps -/
structure Hint where
  i : Nat
  a : Nat
  b : Nat
  n : Nat
  e : Nat

noncomputable def caseK (W : Nat) (T : Tabs) (h : Hint) : K :=
  bands W h.a (bandK W h.b (fun d1 d0 N p => seqT W (T.H d1 d0) (auto W T h.n (bandK W h.e (readyM (hws h.i) (T.R h.i) W))) d1 d0 N p))

theorem caseK_sound {W : Nat} {o r : Int} {T : Tabs} (hT : T.Ok W) (h : Hint) : Sound W o r (caseK W T h) := by
  refine Sound.bands (Sound.band ?_) _
  intro d1 d0 N p s hr hh
  refine seqT_sound (hT.H d1 d0) (Sound.auto hT (Sound.band ?_) _) hr hh
  intro d1 d0 N p s hr hh
  exact (readyM_spec (hws_ok h.i).2 (hT.R h.i) (hws_ok h.i).1 hr hh).highway (hws_ok h.i).1

/-! ### Walking along the reverse orbit -/

/-- For every entry `(j, h)`: walk `j` more inverse steps, erase the mark that was just painted, run the case. -/
noncomputable def walkK (W : Nat) (T : Tabs) (L : List (Nat × Hint)) (k : K) : K :=
  List.rec (motive := fun _ => K) k (fun c _ ih => bands W (Nat.div c.1 32) (bandK W (Nat.mod c.1 32) (fun d1 d0 N p =>
    cond (guard W (flipK W (fun d1 d0 N p => eraseK p (caseK W T c.2) d1 d0 N p)) d1 d0 N p) (ih d1 d0 N p) false))) L

theorem bands_spec {W o r k} (n : Nat) : ∀ {d1 d0 N p s}, Rel W o r 0 d1 d0 N p s → bands W n k d1 d0 N p = true →
    ∃ e1 e0 N' p', Rel W o r 0 e1 e0 N' p' (run (32 * n) s) ∧ k e1 e0 N' p' = true := by
  induction n with
  | zero => intro d1 d0 N p s h hk; exact ⟨_, _, _, _, h, hk⟩
  | succ n ih =>
    intro d1 d0 N p s h hk
    obtain ⟨_, _, _, _, h1, h2⟩ := bandK_spec (k := bands W n k) h hk
    have := ih h1 h2
    rwa [← run_add, show 32 + 32 * n = 32 * (n + 1) by omega] at this

/-- the labels of the entries, starting from `j0` -/
def ends : Nat → List (Nat × Hint) → List Nat
  | _, [] => []
  | j, c :: L => (j + c.1) :: ends (j + c.1) L

theorem walkK_spec {W : Nat} {o r : Int} {T : Tabs} {k} (hT : T.Ok W) {s : State} (L : List (Nat × Hint)) : ∀ {j d1 d0 N p},
    Rel W o r 0 d1 d0 N p (run j (flip s)) → walkK W T L k d1 d0 N p = true →
    (∀ l ∈ ends j L, Highway (erase (rev l s) (rev l s).x (rev l s).y)) ∧
    ∃ e1 e0 N' p', Rel W o r 0 e1 e0 N' p' (run ((ends j L).getLastD j) (flip s)) ∧ k e1 e0 N' p' = true := by
  induction L with
  | nil => intro j d1 d0 N p h hk; exact ⟨fun l (hl : l ∈ []) => (List.not_mem_nil hl).elim, ⟨_, _, _, _, h, hk⟩⟩
  | cons c L ih =>
    intro j d1 d0 N p h hk
    obtain ⟨_, _, _, _, h1, h2⟩ := bands_spec _ h hk
    obtain ⟨d1, d0, N, p, h3, h4⟩ := bandK_spec h1 h2
    rw [← run_add, ← run_add, show 32 * Nat.div c.1 32 + Nat.mod c.1 32 = c.1 from Nat.div_add_mod _ _] at h3
    have h4 : cond (guard W (flipK W (fun d1 d0 N p => eraseK p (caseK W T c.2) d1 d0 N p)) d1 d0 N p) (walkK W T L k d1 d0 N p) false = true := h4
    cases hg : guard W (flipK W (fun d1 d0 N p => eraseK p (caseK W T c.2) d1 d0 N p)) d1 d0 N p
    · rw [hg] at h4; cases h4
    rw [hg] at h4
    obtain ⟨i1, i2⟩ := ih h3 h4
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases List.mem_cons.1 hl with rfl | hl
      · obtain ⟨g1, g2⟩ := guard_spec h3 hg
        have h5 := (g1.mono (m' := 0 + 1) (by omega)).flip
        rw [← rev_eq_flip] at h5
        obtain ⟨_, h6, h7⟩ := eraseK_spec h5 g2
        have hd := h5.decode
        rw [hd] at h6
        exact caseK_sound hT _ _ _ _ _ _ h6 h7
      · exact i1 l hl
    · have : (ends j (c :: L)).getLastD j = (ends (j + c.1) L).getLastD (j + c.1) := by
        show ((j + c.1) :: ends (j + c.1) L).getLastD j = _
        rw [List.getLastD_cons]
      rw [this]; exact i2

end Langton
