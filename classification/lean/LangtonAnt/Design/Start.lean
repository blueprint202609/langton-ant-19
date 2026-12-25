import LangtonAnt.Design.Agree
/-! # A finite board that begins the spiral -/
set_option maxRecDepth 100000
namespace Langton.Design
variable {R : Rg}

/-- the zone of part `q + 1` as far as it is needed when the ant stands `b p - 3` blocks in front of part `p + 1` -/
def Rg.WC (R : Rg) (p q : Nat) (x y : Int) : Prop :=
  R.ZC q x y ∧ (q = p → -4 * R.b p + 13 ≤ y) ∧ (q + 1 = p + R.N → R.along (q + 1) x y ≤ 10 - R.sa p)

theorem Rg.Ok.wc_lt (h : R.Ok) {p q r : Nat} (hq : p ≤ q) (hqr : q < r) (hr : r < p + R.N) {x y x' y' : Int}
    (hz : R.WC p q x y) (hz' : R.WC p r x' y') (e : R.sq (q + 1) x y = R.sq (r + 1) x' y') : R.T q x y = R.T r x' y' := by
  by_cases h1 : r + 2 ≤ q + R.N
  · exact h.zones_lt hqr h1 hz.1 hz'.1 e
  · exfalso
    obtain rfl : q = p := by omega
    have hr' : r + 1 = q + R.N := by omega
    have h2 := hz.2.1 rfl
    have h3 := hz'.2.2 hr'
    have hb := h.sq_back q x' y'
    rw [← hr', ← e] at hb
    have := (h.sq_inj hb).2
    omega

theorem Rg.Ok.wc (h : R.Ok) {p q r : Nat} (hq : p ≤ q) (hq' : q < p + R.N) (hr : p ≤ r) (hr' : r < p + R.N) {x y x' y' : Int}
    (hz : R.WC p q x y) (hz' : R.WC p r x' y') (e : R.sq (q + 1) x y = R.sq (r + 1) x' y') : R.T q x y = R.T r x' y' := by
  rcases Nat.lt_trichotomy q r with h1 | h1 | h1
  · exact h.wc_lt hq h1 hr' hz hz' e
  · subst h1; obtain ⟨rfl, rfl⟩ := h.sq_inj e; rfl
  · exact (h.wc_lt hr h1 hq' hz' hz e.symm).symm

theorem Rg.Ok.wc_mid (h : R.Ok) {p r : Nat} (hr : p ≤ r) (hr' : r < p + R.N) {w e x y : Int} (hw : -12 ≤ w) (h1 : -1 ≤ e) (h2 : e ≤ 0)
    (hz : R.WC p r x y) : R.sq (p + 1) w (-4 * (R.b p - 3) + e) ≠ R.sq (r + 1) x y := by
  intro he
  have np := h.num p
  have hN := h.N_ge
  by_cases hrp : r = p
  · subst hrp; have := (h.sq_inj he).2; have := hz.2.1 rfl; omega
  · by_cases hrN : r + 1 = p + R.N
    · have h3 := hz.2.2 hrN
      have hb := h.sq_back p x y
      rw [← hrN, ← he] at hb
      have := (h.sq_inj hb).2
      omega
    · have c := h.zone_cases hz.1
      obtain ⟨_, z2, z3⟩ := hz.1
      have nr1 := h.num (r + 1)
      rcases c with ⟨d1, d2⟩ | ⟨d1, d2, d3, d4⟩
      · exact h.strips2 (p := p) (q := r) (by omega) hw d1 ⟨fun _ => by omega, fun _ => by omega⟩ (.inr (.inr (by omega)))
          (.inl ⟨z2, d2, by omega⟩) he
      · rw [h.sq_next (r + 1)] at he
        refine h.strips2 (p := p) (q := r + 1) (by omega) hw d2 ⟨fun _ => by omega, fun _ => by omega⟩ (.inr (.inr (by omega)))
          (.inr ⟨⟨fun hc => ?_, fun hc => ?_⟩, by omega, by omega, .inr (by omega)⟩) he
        · have := d3 hc; omega
        · have := d4 hc; omega

/-- the black squares of the first board -/
def Rg.Bk (R : Rg) (p : Nat) (z : Pt) : Prop :=
  (∃ q x y, p ≤ q ∧ q < p + R.N ∧ R.WC p q x y ∧ z = R.sq (q + 1) x y ∧ R.T q x y = true) ∨
  (∃ w e, -12 ≤ w ∧ -1 ≤ e ∧ e ≤ 0 ∧ z = R.sq (p + 1) w (-4 * (R.b p - 3) + e) ∧ Mid w e = true)

open Classical in
noncomputable def Rg.start (R : Rg) (p : Nat) : State :=
  { x := (R.sq (p + 1) 0 (-4 * (R.b p - 3))).x, y := (R.sq (p + 1) 0 (-4 * (R.b p - 3))).y,
    dx := (R.g (p + 1)).x, dy := (R.g (p + 1)).y, black := fun a c => decide (R.Bk p ⟨a, c⟩) }

theorem Rg.bl_start (R : Rg) (p : Nat) (z : Pt) : bl (R.start p) z = true ↔ R.Bk p z := by
  simp only [bl, Rg.start, decide_eq_true_eq]

theorem Rg.Ok.start_zone (h : R.Ok) {p q : Nat} (hq : p ≤ q) (hq' : q < p + R.N) {x y : Int} (hz : R.WC p q x y) :
    bl (R.start p) (R.sq (q + 1) x y) = R.T q x y := by
  apply Bool.eq_iff_iff.2
  rw [R.bl_start]
  constructor
  · rintro (⟨r, x', y', h1, h2, h3, h4, h5⟩ | ⟨w, e, h1, h2, h3, h4, h5⟩)
    · rw [h.wc hq hq' h1 h2 hz h3 h4]; exact h5
    · exact (h.wc_mid hq hq' h1 h2 h3 hz h4.symm).elim
  · intro hT; exact .inl ⟨q, x, y, hq, hq', hz, rfl, hT⟩

/-- the first board fits the description -/
theorem Rg.Ok.start_inv (h : R.Ok) (p : Nat) : R.Inv p (R.b p - 3) (R.start p) := by
  have hN := h.N_ge
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro q h1 h2 x y hz
    exact h.start_zone (by omega) (by omega) ⟨hz, fun e => by omega, fun e => by omega⟩
  · intro x y hz hy
    exact h.start_zone (Nat.le_refl _) (by omega) ⟨hz, fun _ => by omega, fun e => by omega⟩
  · intro q hq x y hz hl
    exact h.start_zone (by omega) (by omega) ⟨hz, fun e => by omega, fun _ => by omega⟩
  · intro w e h1 h2 h3
    apply Bool.eq_iff_iff.2
    rw [R.bl_start]
    constructor
    · rintro (⟨r, x', y', k1, k2, k3, k4, k5⟩ | ⟨w', e', k1, k2, k3, k4, k5⟩)
      · exact (h.wc_mid k1 k2 h1 h2 h3 k3 k4).elim
      · obtain ⟨rfl, k6⟩ := h.sq_inj k4
        obtain rfl : e = e' := by omega
        exact k5
    · intro hT; exact .inr ⟨w, e, h1, h2, h3, rfl, hT⟩

/-! ### There are finitely many black squares -/

/-- a set of squares contained in a list -/
def Fin (S : Pt → Prop) : Prop := ∃ L : List Pt, ∀ z, S z → z ∈ L

theorem Fin.mono {S S' : Pt → Prop} (h : Fin S) (h1 : ∀ z, S' z → S z) : Fin S' := by
  obtain ⟨L, hL⟩ := h; exact ⟨L, fun z hz => hL z (h1 z hz)⟩

theorem Fin.or {S S' : Pt → Prop} (h : Fin S) (h' : Fin S') : Fin fun z => S z ∨ S' z := by
  obtain ⟨L, hL⟩ := h; obtain ⟨L', hL'⟩ := h'
  exact ⟨L ++ L', fun z hz => List.mem_append.2 (hz.imp (hL z) (hL' z))⟩

theorem Fin.nat {S : Nat → Pt → Prop} (h : ∀ n, Fin (S n)) (m : Nat) : Fin fun z => ∃ n, n < m ∧ S n z := by
  induction m with
  | zero => exact ⟨[], fun z hz => by obtain ⟨n, h1, _⟩ := hz; omega⟩
  | succ m ih =>
    refine (ih.or (h m)).mono ?_
    rintro z ⟨n, h1, h2⟩
    by_cases hn : n = m
    · subst hn; exact .inr h2
    · exact .inl ⟨n, by omega, h2⟩

theorem Fin.int {S : Int → Pt → Prop} (h : ∀ i, Fin (S i)) (a c : Int) : Fin fun z => ∃ i, a ≤ i ∧ i ≤ c ∧ S i z := by
  refine (Fin.nat (S := fun n => S (a + n)) (fun n => h _) (c - a + 1).toNat).mono ?_
  rintro z ⟨i, h1, h2, h3⟩
  exact ⟨(i - a).toNat, by omega, by rw [show a + ((i - a).toNat : Int) = i by omega]; exact h3⟩

theorem Fin.box (F : Int → Int → Pt) (a c a' c' : Int) : Fin fun z => ∃ x, a ≤ x ∧ x ≤ c ∧ ∃ y, a' ≤ y ∧ y ≤ c' ∧ z = F x y :=
  Fin.int (fun x => Fin.int (fun y => ⟨[F x y], fun z hz => by simp [hz]⟩) a' c') a c

theorem Fin.hasBlack {s : State} (h : Fin fun z => bl s z = true) : ∃ k, HasBlack k s := by
  obtain ⟨L, hL⟩ := h
  have : ∀ L : List Pt, ∃ l : List (Int × Int), l.Nodup ∧ ∀ a c, (a, c) ∈ l ↔ ((⟨a, c⟩ : Pt) ∈ L ∧ s.black a c = true) := by
    intro L
    induction L with
    | nil => exact ⟨[], List.nodup_nil, by simp⟩
    | cons z L ih =>
      obtain ⟨l, h1, h2⟩ := ih
      by_cases hz : (z.x, z.y) ∉ l ∧ s.black z.x z.y = true
      · refine ⟨(z.x, z.y) :: l, List.nodup_cons.2 ⟨hz.1, h1⟩, fun a c => ?_⟩
        rw [List.mem_cons, List.mem_cons, h2]
        constructor
        · rintro (e | ⟨e1, e2⟩)
          · cases e; exact ⟨.inl rfl, hz.2⟩
          · exact ⟨.inr e1, e2⟩
        · rintro ⟨e | e, e2⟩
          · subst e; exact .inl rfl
          · exact .inr ⟨e, e2⟩
      · refine ⟨l, h1, fun a c => ?_⟩
        rw [List.mem_cons, h2]
        constructor
        · rintro ⟨e1, e2⟩; exact ⟨.inr e1, e2⟩
        · rintro ⟨e | e, e2⟩
          · subst e
            by_cases hm : (a, c) ∈ l
            · exact (h2 a c).1 hm
            · exact (hz ⟨hm, e2⟩).elim
          · exact ⟨e, e2⟩
  obtain ⟨l, h1, h2⟩ := this L
  exact ⟨l.length, l, h1, rfl, fun a c => ⟨fun hb => (h2 a c).2 ⟨hL _ hb, hb⟩, fun hm => ((h2 a c).1 hm).2⟩⟩

theorem Rg.Ok.start_fin (h : R.Ok) (p : Nat) : ∃ k, HasBlack k (R.start p) := by
  apply Fin.hasBlack
  refine Fin.mono (Fin.or
    (Fin.nat (S := fun k z => ∃ x, -4 * R.b (p + k + 1) - 40 ≤ x ∧ x ≤ 4 ∧ ∃ y, -4 * R.b (p + k) - 40 ≤ y ∧ y ≤ 4 * R.b (p + k + 1) + 40 ∧
      z = R.sq (p + k + 1) x y) (fun k => Fin.box _ _ _ _ _) R.N)
    (Fin.box (fun w e => R.sq (p + 1) w (-4 * (R.b p - 3) + e)) (-12) 0 (-1) 0)) ?_
  intro z hz
  rcases (R.bl_start p z).1 hz with ⟨q, x, y, h1, h2, h3, h4, h5⟩ | ⟨w, e, h1, h2, h3, h4, h5⟩
  · left
    obtain ⟨k, rfl⟩ : ∃ k, q = p + k := ⟨q - p, by omega⟩
    have nq := h.num (p + k + 1)
    have hb := h.T_black h5
    obtain ⟨z1, z2, z3⟩ := h3.1
    have hx : -4 * R.b (p + k + 1) - 40 ≤ x ∧ y ≤ 4 * R.b (p + k + 1) + 40 := by
      unfold PD.Reg at z1
      have hdy : (R.d (p + k + 1)).dy (R.f (p + k + 1)) = R.dy (p + k + 1) := rfl
      have hco : (R.d (p + k + 1)).p.corner = R.co (p + k + 1) := rfl
      rw [hdy, hco] at z1
      rw [Rg.along_eq] at z3
      cases hc : R.co (p + k + 1)
      · simp only [hc, Bool.false_eq_true, if_false, false_and, true_and, false_or] at z1 z3; omega
      · have := hb.2 hc
        simp only [hc, if_true] at z3; omega
    exact ⟨k, by omega, x, hx.1, hb.1, y, by omega, hx.2, h4⟩
  · right
    refine ⟨w, h1, ?_, e, h2, h3, h4⟩
    apply Int.le_of_not_gt; intro hw
    rw [Mid_pos hw] at h5; cases h5

end Langton.Design
