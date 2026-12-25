import LangtonAnt.Reverse
/-! # Checks for single deletions on the reverse orbit -/
set_option maxRecDepth 100000
namespace Langton

theorem Highway.run {s : State} (h : Highway s) (m : Nat) : Highway (run m s) := by
  obtain ⟨N, h⟩ := h
  refine ⟨N + 103 * m, fun t => ?_⟩
  rw [turnAt_run, show m + (N + 103 * m + t) = N + (104 * m + t) by omega, h]
  congr 1; omega

theorem Rel.eraseq {W o r m d1 d0 N p s} (h : Rel W o r m d1 d0 N p s) {q : Nat} (hq : N.testBit q = true) :
    Rel W o r m d1 d0 (Nat.xor N (Nat.shiftLeft 1 q)) p (erase s (dec W o r q).1 (dec W o r q).2) := by
  obtain ⟨p1, p2, p3, _⟩ := h.pos
  have hW : 0 < W := by omega
  have hql := Nat.mod_lt q hW
  refine ⟨fun a c => ?_, h.p, h.dx, h.dy, h.l, h.u, h.d⟩
  show (if a = _ ∧ c = _ then false else s.black a c) = (_ && (N ^^^ (1 <<< q)).testBit _)
  rw [h.b, cell, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  have hqq : q = q % W + W * (q / W) := by rw [Nat.add_comm]; exact (Nat.div_add_mod q W).symm
  by_cases hw : 0 ≤ a + o ∧ a + o < W ∧ 0 ≤ c + r
  · by_cases hz : a = (dec W o r q).1 ∧ c = (dec W o r q).2
    · have : q = (a + o).toNat + W * (c + r).toNat := by
        rw [hz.1, hz.2]; simp only [dec]
        have e1 : (((q % W : Nat) : Int) - o + o).toNat = q % W := by rw [Int.sub_add_cancel, Int.toNat_natCast]
        have e2 : (((q / W : Nat) : Int) - r + r).toNat = q / W := by rw [Int.sub_add_cancel, Int.toNat_natCast]
        rw [e1, e2]; exact hqq
      rw [if_pos hz, ← this]; simp [hq]
    · have : ¬ q = (a + o).toNat + W * (c + r).toNat := by
        intro he; apply hz
        have h1 : q % W = (a + o).toNat := by rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : q / W = (c + r).toNat := by
          rw [he, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega)]; omega
        simp only [dec, h1, h2]; omega
      rw [if_neg hz]; simp [this]
  · have hz : ¬ (a = (dec W o r q).1 ∧ c = (dec W o r q).2) := by
      simp only [dec]; generalize q / W = j; generalize q % W = i at hql; omega
    rw [if_neg hz]; simp [hw]

/-! ### Combinators -/

def guard (W : Nat) (k : K) : K := fun d1 d0 N p => cond (safe W p) (k d1 d0 N p) false

theorem guard_spec {W o r k d1 d0 N p s} (h : Rel W o r 0 d1 d0 N p s) (hk : guard W k d1 d0 N p = true) :
    Rel W o r 32 d1 d0 N p s ∧ k d1 d0 N p = true := by
  unfold guard at hk
  cases hs : safe W p
  · rw [hs] at hk; cases hk
  · rw [hs] at hk; exact ⟨h.safe hs, hk⟩

/-- `j` steps -/
noncomputable def runK (W j : Nat) (k : K) : K := loop W (Nat.div j 32) (guard W (sim W (Nat.mod j 32) k))

theorem runK_spec {W o r k d1 d0 N p s} (j : Nat) (h : Rel W o r 0 d1 d0 N p s) (hk : runK W j k d1 d0 N p = true) :
    ∃ e1 e0 N' p', Rel W o r 0 e1 e0 N' p' (run j s) ∧ k e1 e0 N' p' = true := by
  obtain ⟨_, _, _, _, h1, h2⟩ := loop_spec _ h hk
  obtain ⟨h3, h4⟩ := guard_spec h1 h2
  have hj : j % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨_, _, _, _, h5, h6⟩ := sim_spec (j % 32) (m := 0) (h3.mono (by omega)) h4
  rw [← run_add] at h5
  have : 32 * Nat.div j 32 + j % 32 = j := Nat.div_add_mod j 32
  rw [this] at h5
  exact ⟨_, _, _, _, h5, h6⟩

/-- `j` inverse steps; the continuation sees the state turned round -/
noncomputable def revK (W j : Nat) (k : K) : K := guard W (flipK W (runK W j k))

theorem revK_spec {W o r k d1 d0 N p s} (j : Nat) (h : Rel W o r 0 d1 d0 N p s) (hk : revK W j k d1 d0 N p = true) :
    ∃ e1 e0 N' p', Rel W o r 0 e1 e0 N' p' (run j (flip s)) ∧ k e1 e0 N' p' = true := by
  obtain ⟨h1, h2⟩ := guard_spec h hk
  exact runK_spec j ((h1.mono (m' := 1) (by omega)).flip) h2

/-- erase the (black) square `q` -/
def eraseK (q : Nat) (k : K) : K := fun d1 d0 N p =>
  cond (Nat.beq (Nat.land 1 (Nat.shiftRight N q)) 1) (k d1 d0 (Nat.xor N (Nat.shiftLeft 1 q)) p) false

theorem eraseK_spec {W o r m k d1 d0 N p q s} (h : Rel W o r m d1 d0 N p s) (hk : eraseK q k d1 d0 N p = true) :
    N.testBit q = true ∧ Rel W o r m d1 d0 (Nat.xor N (Nat.shiftLeft 1 q)) p (erase s (dec W o r q).1 (dec W o r q).2)
      ∧ k d1 d0 (Nat.xor N (Nat.shiftLeft 1 q)) p = true := by
  unfold eraseK at hk
  rw [land_one] at hk
  cases hb : N.testBit q
  · rw [hb] at hk; cases hk
  · rw [hb] at hk; exact ⟨rfl, h.eraseq hb, hk⟩

/-- the mark `j` erased from the board after `j` inverse steps: highway -/
noncomputable def markK (W : Nat) (c : Nat × Nat × Nat × Nat) : K :=
  Nat.rec (motive := fun _ => K) (fun _ _ _ _ => false) (fun _ _ =>
    revK W c.1 (guard W (flipK W (fun d1 d0 N p => eraseK p (goes c.2.1 W c.2.2.1 c.2.2.2) d1 d0 N p)))) (Nat.sub 33 c.2.2.2)

theorem markK_spec {W o r d1 d0 N p s c} (h : Rel W o r 0 d1 d0 N p s) (hk : markK W c d1 d0 N p = true) :
    Highway (erase (rev c.1 s) (rev c.1 s).x (rev c.1 s).y) := by
  unfold markK at hk
  have hs : Nat.sub 33 c.2.2.2 = 33 - c.2.2.2 := rfl
  rw [hs] at hk
  cases he : 33 - c.2.2.2 with
  | zero => rw [he] at hk; cases hk
  | succ z =>
    rw [he] at hk
    obtain ⟨_, _, _, _, h1, h2⟩ := revK_spec c.1 h hk
    obtain ⟨h3, h4⟩ := guard_spec h1 h2
    have h5 := (h3.mono (m' := 0 + 1) (by omega)).flip
    rw [← rev_eq_flip] at h5
    obtain ⟨_, h6, h7⟩ := eraseK_spec h5 h4
    have hd := h5.decode
    rw [hd] at h6
    exact goes_highway (by omega) h6 h7

/-- a square of the seed erased: highway -/
noncomputable def seedK (W : Nat) (c : Nat × Nat × Nat × Nat) : K :=
  Nat.rec (motive := fun _ => K) (fun _ _ _ _ => false) (fun _ _ => eraseK c.1 (goes c.2.1 W c.2.2.1 c.2.2.2))
    (Nat.sub 33 c.2.2.2)

theorem seedK_spec {W o r d1 d0 N p s c} (h : Rel W o r 0 d1 d0 N p s) (hk : seedK W c d1 d0 N p = true) :
    Highway (erase s (dec W o r c.1).1 (dec W o r c.1).2) := by
  unfold seedK at hk
  have hs : Nat.sub 33 c.2.2.2 = 33 - c.2.2.2 := rfl
  rw [hs] at hk
  cases he : 33 - c.2.2.2 with
  | zero => rw [he] at hk; cases hk
  | succ z =>
    rw [he] at hk
    obtain ⟨_, h6, h7⟩ := eraseK_spec h hk
    exact goes_highway (by omega) h6 h7

/-- conjunction over a list -/
noncomputable def allK {α : Type} (f : α → K) (l : List α) : K := fun d1 d0 N p =>
  List.rec (motive := fun _ => Bool) true (fun a _ ih => cond (f a d1 d0 N p) ih false) l

theorem allK_spec {α : Type} {f : α → K} {l : List α} {d1 d0 N p} (h : allK f l d1 d0 N p = true) :
    ∀ a ∈ l, f a d1 d0 N p = true := by
  induction l with
  | nil => intro a ha; cases ha
  | cons b l ih =>
    have h : cond (f b d1 d0 N p) (allK f l d1 d0 N p) false = true := h
    cases hb : f b d1 d0 N p
    · rw [hb] at h; cases h
    · rw [hb] at h
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hb
      · exact ih h a ha

/-! ### A square that is not met -/

/-- `m` steps, never standing on the square `q` -/
noncomputable def avoidK (W q m : Nat) (k : K) : K :=
  Nat.rec (motive := fun _ => K) k (fun _ ih => guard W (fun d1 d0 N p => cond (Nat.beq p q) false (sim W 1 ih d1 d0 N p))) m

theorem avoidK_spec {W o r q k} (m : Nat) : ∀ {d1 d0 N p s}, Rel W o r 0 d1 d0 N p s → avoidK W q m k d1 d0 N p = true →
    (∀ t, t < m → dec W o r q ≠ ((run t s).x, (run t s).y)) ∧
    ∃ e1 e0 N' p', Rel W o r 0 e1 e0 N' p' (run m s) ∧ k e1 e0 N' p' = true := by
  induction m with
  | zero => intro d1 d0 N p s h hk; exact ⟨fun t ht => by omega, _, _, _, _, h, hk⟩
  | succ m ih =>
    intro d1 d0 N p s h hk
    have hk : guard W (fun d1 d0 N p => cond (Nat.beq p q) false (sim W 1 (avoidK W q m k) d1 d0 N p)) d1 d0 N p = true := hk
    obtain ⟨h1, h2⟩ := guard_spec h hk
    have h2 : cond (Nat.beq p q) false (sim W 1 (avoidK W q m k) d1 d0 N p) = true := h2
    cases hb : Nat.beq p q
    · rw [hb] at h2
      obtain ⟨_, _, _, _, h3, h4⟩ := sim_spec 1 (m := 0) (h1.mono (by omega)) h2
      obtain ⟨h5, h6⟩ := ih h3 h4
      refine ⟨fun t ht => ?_, h6⟩
      cases t with
      | zero =>
        intro he
        have := dec_inj (he.trans h.decode.symm)
        rw [this, Nat.beq_refl] at hb; cases hb
      | succ t => exact h5 t (by omega)
    · rw [hb] at h2; cases h2

/-- the pose is `Ready` and the highway will never read the square `q` -/
def readyOff (h : HW) (W q : Nat) : K := fun d1 d0 N p => readyChk h W d1 d0 N p &&
  !decide (h.U ((dec W 0 0 q).1 - (dec W 0 0 p).1) ((dec W 0 0 q).2 - (dec W 0 0 p).2))

theorem readyOff_spec {i W o r q d1 d0 N p s} (hk : (hws i).check = true ∧ (hws i).small = true)
    (h : Rel W o r 0 d1 d0 N p s) (hc : readyOff (hws i) W q d1 d0 N p = true) :
    ∀ t, dec W o r q ≠ ((run t s).x, (run t s).y) := by
  simp only [readyOff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  intro t he
  have hv := (readyChk_spec hk.1 hk.2 h hc.1).visits hk.1 t
  apply hc.2
  have hp := h.decode
  simp only [dec, Prod.mk.injEq] at he hp ⊢
  rw [← he.1, ← he.2, ← hp.1, ← hp.2] at hv
  have e1 : ((q % W : Nat) : Int) - 0 - (((p % W : Nat) : Int) - 0) = (q % W : Nat) - o - ((p % W : Nat) - o) := by omega
  have e2 : ((q / W : Nat) : Int) - 0 - (((p / W : Nat) : Int) - 0) = (q / W : Nat) - r - ((p / W : Nat) - r) := by omega
  rw [e1, e2]; exact hv

theorem hws_ok (i : Nat) : (hws i).check = true ∧ (hws i).small = true :=
  match i with
  | 0 => ⟨hw0_ok, hw0_small⟩
  | 1 => ⟨hw1_ok, hw1_small⟩
  | 2 => ⟨hw2_ok, hw2_small⟩
  | _ + 3 => ⟨hw3_ok, hw3_small⟩

/-- the ant stands on `q` now, and not during the following `m - 1` steps -/
noncomputable def lastK (W q m : Nat) (k : K) : K :=
  guard W (fun d1 d0 N p => cond (Nat.beq p q) (sim W 1 (avoidK W q (Nat.pred m) k) d1 d0 N p) false)

theorem lastK_spec {W o r q k m d1 d0 N p s} (hm : 0 < m) (h : Rel W o r 0 d1 d0 N p s) (hk : lastK W q m k d1 d0 N p = true) :
    p = q ∧ (∀ t, 0 < t → t < m → dec W o r q ≠ ((run t s).x, (run t s).y)) ∧
    ∃ e1 e0 N' p', Rel W o r 0 e1 e0 N' p' (run m s) ∧ k e1 e0 N' p' = true := by
  obtain ⟨h1, h2⟩ := guard_spec h hk
  cases hb : Nat.beq p q
  · rw [hb] at h2; cases h2
  · rw [hb] at h2
    obtain ⟨_, _, _, _, h3, h4⟩ := sim_spec 1 (m := 0) (h1.mono (by omega)) h2
    obtain ⟨h5, h6⟩ := avoidK_spec _ h3 h4
    refine ⟨Nat.eq_of_beq_eq_true hb, fun t ht1 ht2 => ?_, ?_⟩
    · have := h5 (t - 1) (by show t - 1 < m - 1; omega)
      rw [← run_add, show 1 + (t - 1) = t by omega] at this
      exact this
    · rw [← run_add, show 1 + Nat.pred m = m by show 1 + (m - 1) = m; omega] at h6
      exact h6

end Langton
