import LangtonAnt.Design.Ring
/-!
# Proposition A: frames of the parts when walls may be short

Between the parts there may be walls of any length `≥ -1` (`-1`: the words overlap).  `Wk` collects what is known about the
places of the parts in all laps.
-/
set_option maxRecDepth 100000
namespace Langton.PropA
open Langton.Design

/-- speed of part `n` -/
def v (R : Rg) (n : Nat) : Int := (R.d n).p.speed
/-- growth of the wall behind part `n` in two laps -/
def del (R : Rg) (n : Nat) : Int := v R (n + 1) - (if R.co n then -1 else v R n)

structure Wk (R : Rg) : Prop where
  hd : ∀ n, R.d n ∈ pds
  per : ∀ n, R.d (n + R.N) = R.d n
  alt : ∀ n, R.f (n + R.N) = !R.f n
  gu : ∀ n, Unit4 (R.g n)
  gs : ∀ n, R.g (n + 1) = if R.co n then (R.g n).mul ⟨0, 1⟩ else R.g n
  s0 : ∀ n, R.co n = false → R.W (n + 1) = R.W n + (R.d n).dx ∧ R.U (n + 1) = R.U n + R.dy n + 4 * R.b n
  s1 : ∀ n, R.co n = true → R.W (n + 1) = R.U n + R.dy n ∧ R.U (n + 1) = -(R.W n + (R.d n).dx) + 4 * R.b n
  lap : ∀ n, R.g (n + R.N) = R.g n ∧ R.W (n + R.N) = R.W n + 2 ∧ R.U (n + R.N) = R.U n + R.sh n
  c4 : ∀ n, R.cn n R.N = 4
  hb : ∀ n, -1 ≤ R.b n
  ord : ∀ n, 0 ≤ del R n
  grow : ∀ n, R.b (n + 2 * R.N) = R.b n + del R n
  big : ∀ n, 21 * R.N ≤ n → 0 < del R n → 36 ≤ 4 * R.b n ∧ (del R n = 2 → 72 ≤ 4 * R.b n)
  far : ∀ a b, R.g b = (R.g a).mul ⟨-1, 0⟩ → 22 * R.N ≤ b → 24 < R.W a + R.W b

theorem pds_speed : ∀ d ∈ pds, (d.p.speed = 1 ∧ d.p.sh false = -2 ∧ d.p.sh true = 6 ∨ d.p.speed = 0 ∧ d.p.corner = false ∧ d.dx = 0 ∧ d.p.sh false = -2 ∧ d.p.sh true = 2 ∨
    d.p.speed = -1 ∧ d.p.corner = false ∧ d.dx = 0 ∧ d.p.sh false = -2 ∧ d.p.sh true = -2) := by
  intro d hd
  simp only [pds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

variable {R : Rg}

/-- everything about the numbers of one part -/
theorem Wk.num (h : Wk R) (n : Nat) : -12 ≤ (R.d n).dx ∧ (R.d n).dx ≤ 0 ∧ 5 ≤ R.dy n ∧ R.dy n ≤ 18 ∧ (R.co n = true → (R.d n).dx ≤ -8 ∧ v R n = 1)
    ∧ (R.co n = false → -5 ≤ (R.d n).dx) ∧ -1 ≤ R.b n ∧ (v R n = 1 ∨ v R n = 0 ∧ R.co n = false ∧ (R.d n).dx = 0 ∨ v R n = -1 ∧ R.co n = false ∧ (R.d n).dx = 0) := by
  obtain ⟨_, h1, h2, h3, h4, _, _⟩ := pds_num _ (h.hd n)
  have h5 := pds_speed _ (h.hd n)
  have h6 := h.hb n
  have h7 := pds_dx _ (h.hd n)
  refine ⟨h1, h2, (h3 _).1, (h3 _).2, fun hc => ⟨h4 hc, ?_⟩, h7, h6, ?_⟩
  · unfold Rg.co at hc; unfold v
    rcases h5 with h5 | h5 | h5
    · exact h5.1
    · rw [hc] at h5; cases h5.2.1
    · rw [hc] at h5; cases h5.2.1
  · unfold v Rg.co
    rcases h5 with h5 | h5 | h5
    · exact .inl h5.1
    · exact .inr (.inl ⟨h5.1, h5.2.1, h5.2.2.1⟩)
    · exact .inr (.inr ⟨h5.1, h5.2.1, h5.2.2.1⟩)

theorem Wk.co_lap (h : Wk R) (n : Nat) : R.co (n + R.N) = R.co n := by unfold Rg.co; rw [h.per]
theorem Wk.v_lap (h : Wk R) (n : Nat) : v R (n + R.N) = v R n := by unfold v; rw [h.per]
theorem Wk.dx_lap (h : Wk R) (n : Nat) : (R.d (n + R.N)).dx = (R.d n).dx := by rw [h.per]

/-- the first shift and the shift of the end -/
theorem Wk.shift (h : Wk R) (n : Nat) :
    (v R n = 1 → (R.sh n = -2 ∧ R.sh (n + R.N) = 6 ∨ R.sh n = 6 ∧ R.sh (n + R.N) = -2) ∧ R.sh n + R.dy (n + R.N) - R.dy n = 2) ∧
    (v R n = 0 → (R.sh n = -2 ∧ R.sh (n + R.N) = 2 ∨ R.sh n = 2 ∧ R.sh (n + R.N) = -2) ∧ -2 ≤ R.sh n + R.dy (n + R.N) - R.dy n ∧ R.sh n + R.dy (n + R.N) - R.dy n ≤ 2) ∧
    (v R n = -1 → R.sh n = -2 ∧ R.sh (n + R.N) = -2 ∧ R.sh n + R.dy (n + R.N) - R.dy n = -2) ∧ R.dy (n + 2 * R.N) = R.dy n := by
  have h5 := pds_speed _ (h.hd n)
  obtain ⟨_, _, _, _, _, _, a7⟩ := pds_num _ (h.hd n)
  have a1 := a7 (R.f n); have a2 := a7 (!R.f n)
  rw [Bool.not_not] at a2
  have e1 : R.sh (n + R.N) = (R.d n).p.sh (!R.f n) := by unfold Rg.sh; rw [h.per, h.alt]
  have e2 : R.dy (n + R.N) = (R.d n).dy (!R.f n) := by unfold Rg.dy; rw [h.per, h.alt]
  have e3 : R.dy (n + 2 * R.N) = R.dy n := by unfold Rg.dy; rw [show n + 2 * R.N = n + R.N + R.N by omega, h.per, h.per, h.alt, h.alt, Bool.not_not]
  have e4 : R.sh n = (R.d n).p.sh (R.f n) := rfl
  have e5 : R.dy n = (R.d n).dy (R.f n) := rfl
  refine ⟨?_, ?_, ?_, e3⟩ <;> rw [e1, e2, e4, e5] <;> unfold v <;> intro hv <;> rw [hv] at h5 <;>
    clear e1 e2 e3 e4 e5 <;> revert a1 a2 <;> cases R.f n <;> intro a1 a2 <;> simp only [Bool.not_true, Bool.not_false] at a1 a2 ⊢ <;> omega

/-- `j` laps later -/
theorem Wk.lag (h : Wk R) (n : Nat) (j : Nat) : R.W (n + j * R.N) = R.W n + 2 * j ∧ R.g (n + j * R.N) = R.g n ∧ R.co (n + j * R.N) = R.co n ∧
    v R (n + j * R.N) = v R n ∧ (R.d (n + j * R.N)).dx = (R.d n).dx ∧
    (v R n = 1 → 2 * (j : Int) - 4 ≤ R.U (n + j * R.N) - R.U n ∧ R.U (n + j * R.N) - R.U n ≤ 2 * j + 4 ∧
      R.U (n + j * R.N) + R.dy (n + j * R.N) = R.U n + R.dy n + 2 * j) ∧
    (v R n = 0 → -2 ≤ R.U (n + j * R.N) - R.U n ∧ R.U (n + j * R.N) - R.U n ≤ 2 ∧
      -2 ≤ R.U (n + j * R.N) + R.dy (n + j * R.N) - (R.U n + R.dy n) ∧ R.U (n + j * R.N) + R.dy (n + j * R.N) - (R.U n + R.dy n) ≤ 2) ∧
    (v R n = -1 → R.U (n + j * R.N) = R.U n - 2 * j ∧ R.U (n + j * R.N) + R.dy (n + j * R.N) = R.U n + R.dy n - 2 * j) := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
    match j with
    | 0 => simp
    | 1 =>
      obtain ⟨l1, l2, l3⟩ := h.lap n
      obtain ⟨s1, s2, s3, _⟩ := h.shift n
      rw [Nat.one_mul]
      refine ⟨by omega, l1, h.co_lap n, h.v_lap n, h.dx_lap n, fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
      · have := s1 hv; omega
      · have := s2 hv; omega
      · have := s3 hv; omega
    | j + 2 =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih j (by omega)
      generalize hm : n + j * R.N = m at *
      have e : n + (j + 2) * R.N = m + R.N + R.N := by rw [Nat.add_mul]; omega
      obtain ⟨l1, l2, l3⟩ := h.lap m
      obtain ⟨k1, k2, k3⟩ := h.lap (m + R.N)
      obtain ⟨s1, s2, s3, s4⟩ := h.shift m
      have e2 : R.dy (m + R.N + R.N) = R.dy m := by rw [← s4]; congr 1; omega
      rw [e, e2]
      refine ⟨by omega, by rw [k1, l1, a2], by rw [h.co_lap, h.co_lap, a3], by rw [h.v_lap, h.v_lap, a4], by rw [h.dx_lap, h.dx_lap, a5], fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
      · have := s1 (by omega); have := a6 hv; omega
      · have := s2 (by omega); have := a7 hv; omega
      · have := s3 (by omega); have := a8 hv; omega

/-! ### One side -/

theorem Wk.side (h : Wk R) {n r : Nat} (hr : R.r0 n r) : R.g r = R.g n ∧ R.W r ≤ R.W n ∧ R.U n ≤ R.U r ∧
    (n < r → R.U n + R.dy n + 4 * R.b n ≤ R.U r ∧ ∃ q, r = q + 1 ∧ R.r0 n q ∧ R.co q = false) := by
  obtain ⟨hle, hc⟩ := hr
  induction r with
  | zero => obtain rfl : n = 0 := by omega
            exact ⟨rfl, Int.le_refl _, Int.le_refl _, fun h => by omega⟩
  | succ r ih =>
    by_cases hn : n = r + 1
    · subst hn; exact ⟨rfl, Int.le_refl _, Int.le_refl _, fun h => by omega⟩
    · have hcr := hc r (by omega) (by omega)
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega) fun i h1 h2 => hc i h1 (by omega)
      obtain ⟨e1, e2⟩ := h.s0 r hcr
      have := h.num r
      refine ⟨by rw [h.gs, hcr, if_neg (by decide)]; exact i1, by omega, by omega, fun _ => ⟨?_, r, rfl, ⟨by omega, fun i h1 h2 => hc i h1 (by omega)⟩, hcr⟩⟩
      by_cases hnr : n = r
      · subst hnr; omega
      · have := (i4 (by omega)).1; omega

/-- the line of the wall moves inwards only at parts of speed 1 -/
theorem Wk.line (h : Wk R) {n r : Nat} (hr : R.r0 n r) : R.W r = R.W n ∨ ∃ s, n ≤ s ∧ s < r ∧ v R s = 1 := by
  obtain ⟨hle, hc⟩ := hr
  induction r with
  | zero => obtain rfl : n = 0 := by omega
            exact .inl rfl
  | succ r ih =>
    by_cases hn : n = r + 1
    · subst hn; exact .inl rfl
    · rcases ih (by omega) fun i h1 h2 => hc i h1 (by omega) with h1 | ⟨s, h1, h2, h3⟩
      · have := (h.num r).2.2.2.2.2.2.2
        have := (h.s0 r (hc r (by omega) (by omega))).1
        rcases this2 : (v R r == 1) with _ | _
        · left; have : v R r ≠ 1 := by simpa using this2
          omega
        · right; exact ⟨r, by omega, by omega, by simpa using this2⟩
      · exact .inr ⟨s, h1, by omega, h3⟩

theorem Wk.sq0 (h : Wk R) {n r : Nat} (hr : R.r0 n r) {x y x' y' : Int} (e : R.sq n x y = R.sq r x' y') :
    R.W n + x = R.W r + x' ∧ R.U n + y = R.U r + y' := by
  unfold Rg.sq at e; rw [(h.side hr).1] at e
  have := mul_inj (h.gu n) e
  simpa using this

theorem Wk.sq1 (h : Wk R) {n r c : Nat} (hc : R.r0 n c ∧ R.co c = true ∧ R.r0 (c + 1) r) {x y x' y' : Int} (e : R.sq n x y = R.sq r x' y') :
    R.W n + x = -(R.U r + y') ∧ R.U n + y = R.W r + x' := by
  unfold Rg.sq at e
  rw [(h.side hc.2.2).1, h.gs, hc.2.1, if_pos rfl, (h.side hc.1).1, mul_assoc'] at e
  have := mul_inj (h.gu n) e
  simp only [Pt.mul, Pt.mk.injEq] at this; omega

theorem Wk.g_two (h : Wk R) {n k : Nat} (hc : R.cn n k = 2) : R.g (n + k) = (R.g n).mul ⟨-1, 0⟩ := by
  have key : ∀ k j, R.cn n k = j → j ≤ 2 → R.g (n + k) = (R.g n).mul (match j with | 0 => ⟨1, 0⟩ | 1 => ⟨0, 1⟩ | _ => ⟨-1, 0⟩) := by
    intro k
    induction k with
    | zero => rintro j rfl _; exact (mul_one' _).symm
    | succ k ih =>
      intro j hj h2
      simp only [Rg.cn] at hj
      rw [show n + (k + 1) = (n + k) + 1 from rfl, h.gs]
      cases hc : R.co (n + k)
      · rw [hc] at hj; simp only [Bool.false_eq_true, if_false, Nat.add_zero] at hj ⊢
        exact ih j hj h2
      · rw [hc] at hj; simp only [if_true] at hj ⊢
        rw [ih _ rfl (by omega), ← hj, mul_assoc']
        have : R.cn n k = 0 ∨ R.cn n k = 1 := by omega
        rcases this with e | e <;> rw [e] <;> rfl
  exact key k 2 hc (Nat.le_refl _)

theorem Wk.sq2 (h : Wk R) {a b : Nat} (hc : R.g b = (R.g a).mul ⟨-1, 0⟩) {x y x' y' : Int} (e : R.sq a x y = R.sq b x' y') :
    R.W a + x = -(R.W b + x') := by
  unfold Rg.sq at e
  rw [hc, mul_assoc'] at e
  have := mul_inj (h.gu a) e
  simp only [Pt.mul, Pt.mk.injEq] at this; omega

theorem Wk.sq_inj (h : Wk R) {n : Nat} {x y x' y' : Int} (e : R.sq n x y = R.sq n x' y') : x = x' ∧ y = y' := by
  have := mul_inj (h.gu n) e
  simp only [Pt.mk.injEq] at this; omega

/-- seen from the same part `j` laps later -/
theorem Wk.sq_lag (h : Wk R) (n j : Nat) (x y : Int) :
    R.sq n x y = R.sq (n + j * R.N) (x - 2 * j) (y - (R.U (n + j * R.N) - R.U n)) := by
  unfold Rg.sq
  rw [(h.lag n j).2.1, (h.lag n j).1]
  congr 1
  apply Pt.ext' <;> simp only [] <;> omega

/-! ### Where two parts of different laps stand to each other -/

theorem Wk.cn_lap (h : Wk R) (n k j : Nat) : R.cn (n + j * R.N) k = R.cn n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Rg.cn, Rg.cn, ih, show n + j * R.N + k = n + k + j * R.N by omega, (h.lag _ j).2.2.1]

theorem Wk.N_ge (h : Wk R) : 4 ≤ R.N := by
  have h1 := h.c4 0
  have h2 : ∀ k, R.cn 0 k ≤ k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => simp only [Rg.cn]; split <;> omega
  have := h2 R.N; omega

/-- Frame `a` moved forward by `j` laps (`a'`) stands on the same side as `q`, or on the next one, or on the opposite one. -/
inductive Rel (R : Rg) (a' q : Nat) : Prop where
  | behind : R.r0 a' q → Rel R a' q
  | ahead : R.r0 q a' → q < a' → Rel R a' q
  | before (c : Nat) : R.r0 a' c → R.co c = true → R.r0 (c + 1) q → Rel R a' q
  | after (c : Nat) : R.r0 q c → R.co c = true → R.r0 (c + 1) a' → Rel R a' q
  | opp : R.g q = (R.g a').mul ⟨-1, 0⟩ → Rel R a' q

theorem Wk.rel (h : Wk R) {a q : Nat} (haq : a ≤ q) : ∃ j, Rel R (a + j * R.N) q ∧ a + j * R.N ≤ q + R.N ∧ q ≤ a + j * R.N + R.N ∧ (q - a) / R.N ≤ j := by
  have hN := h.N_ge
  have e1 := Nat.div_add_mod (q - a) R.N
  have e2 := Nat.mod_lt (q - a) (show 0 < R.N by omega)
  generalize (q - a) / R.N = j at *
  generalize (q - a) % R.N = e at *
  have eq : q = a + j * R.N + e := by rw [Nat.mul_comm j]; omega
  have hs : R.cn (a + j * R.N) R.N = R.cn (a + j * R.N) e + R.cn q (R.N - e) := by
    rw [eq, ← Rg.cn_add]; congr 1; omega
  rw [h.c4] at hs
  have hc : R.cn (a + j * R.N) e = 0 ∨ R.cn (a + j * R.N) e = 1 ∨ R.cn (a + j * R.N) e = 2 ∨ R.cn q (R.N - e) = 1 ∨ R.cn q (R.N - e) = 0 := by omega
  have e3 : q + (R.N - e) = a + (j + 1) * R.N := by rw [Nat.add_mul]; omega
  rcases hc with hc | hc | hc | hc | hc
  · exact ⟨j, .behind (eq ▸ Rg.r0.cn hc), by omega, by omega, by omega⟩
  · obtain ⟨c, h1, h2, h3⟩ := Rg.r1.cn hc
    exact ⟨j, .before c h1 h2 (eq ▸ h3), by omega, by omega, by omega⟩
  · exact ⟨j, .opp (eq ▸ h.g_two hc), by omega, by omega, by omega⟩
  · obtain ⟨c, h1, h2, h3⟩ := Rg.r1.cn hc
    exact ⟨j + 1, .after c h1 h2 (e3 ▸ h3), by omega, by omega, by omega⟩
  · exact ⟨j + 1, .ahead (e3 ▸ Rg.r0.cn hc) (by omega), by omega, by omega, by omega⟩

/-- the same stretch `j` laps earlier -/
theorem Wk.r0_old (h : Wk R) {a s j : Nat} (hr : R.r0 (a + j * R.N) s) : ∃ s', s = s' + j * R.N ∧ R.r0 a s' := by
  obtain ⟨h1, h2⟩ := hr
  refine ⟨s - j * R.N, by omega, by omega, fun i h3 h4 => ?_⟩
  rw [← (h.lag i j).2.2.1]; exact h2 _ (by omega) (by omega)

/-! ### The squares of a part and of a wall -/

/-- a square met in the word of part `q` before the wall, or any square further outwards -/
def Core (R : Rg) (q : Nat) (x y : Int) : Prop :=
  -12 ≤ x ∧ -2 ≤ y ∧ y ≤ R.dy q + 4 ∧ (R.co q = false → -9 ≤ x ∧ -1 ≤ y ∧ y ≤ R.dy q ∧ (R.d q).dx - 8 ≤ x) ∧ (R.co q = true → (R.d q).dx ≤ x)
/-- a square met in the wall behind part `n`, in the frame of part `n + 1`, or any square further outwards -/
def Tail (R : Rg) (n : Nat) (x y : Int) : Prop := -4 ≤ x ∧ y ≤ 4 ∧ -4 * R.b n - 1 ≤ y

def Ray (R : Rg) (q : Nat) (x y : Int) : Prop := Core R q x y ∨ ∃ n, q = n + 1 ∧ Tail R n x y
def Met (R : Rg) (q : Nat) (x y : Int) : Prop :=
  (Core R q x y ∧ x ≤ 4 ∧ (v R q ≠ -1 → x ≤ 0)) ∨ ∃ n, q = n + 1 ∧ Tail R n x y ∧ x ≤ 0

theorem Met.low {q : Nat} {x y : Int} (hm : Met R q x y) : -12 ≤ x := by
  rcases hm with ⟨h1, _⟩ | ⟨n, _, h1, _⟩
  · exact h1.1
  · have := h1.1; omega
theorem Ray.low {q : Nat} {x y : Int} (hm : Ray R q x y) : -12 ≤ x := by
  rcases hm with h1 | ⟨n, _, h1⟩
  · exact h1.1
  · have := h1.1; omega

/-- squares met at `a` do not lie beyond the beginning of a later part `s` -/
theorem Wk.met_le (h : Wk R) {a s : Nat} (hr : R.r0 a s) (hs : a < s) {x y : Int} (hm : Met R a x y) : R.U a + y ≤ R.U s + 4 := by
  have h1 := (h.side hr).2.2
  have h2 := (h1.2 hs).1
  have n := h.num a
  have hc := hr.2 a (Nat.le_refl _) hs
  rcases hm with ⟨h3, _⟩ | ⟨n, _, h3, _⟩
  · have := h3.2.2.2.1 hc; omega
  · have := h3.2.1; omega

/-- squares of `q` do not lie before the end of an earlier part `s` -/
theorem Wk.ray_ge (h : Wk R) {s q : Nat} (hr : R.r0 s q) (hs : s < q) {x y : Int} (hm : Ray R q x y) : R.U s + R.dy s - 6 ≤ R.U q + y := by
  have h2 := ((h.side hr).2.2.2 hs).1
  have n := h.num s
  rcases hm with h3 | ⟨n, rfl, h3⟩
  · have := h3.2.1; omega
  · have hc := hr.2 n (by omega) (by omega)
    have h4 := h.s0 n hc
    have h5 := h3.2.2
    by_cases hsn : s = n
    · subst hsn; omega
    · have h6 := ((h.side (n := s) (r := n) ⟨by omega, fun i a b => hr.2 i a (by omega)⟩).2.2.2 (by omega)).1
      have := h.num n
      omega

theorem Met.ray {q : Nat} {x y : Int} (hm : Met R q x y) : Ray R q x y := by
  rcases hm with ⟨h1, _⟩ | ⟨n, h1, h2, _⟩
  · exact .inl h1
  · exact .inr ⟨n, h1, h2⟩

end Langton.PropA
