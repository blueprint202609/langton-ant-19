import LangtonAnt.Design.Local
/-! # A closed ring of parts: positions, and which squares are far from each other -/
set_option maxRecDepth 100000
namespace Langton.Design

/-- A ring that goes on for ever.  Parts are counted through all laps.  In the frame with axes `g n` (outwards) and
`g n * i` (along the wall) the word of part `n` begins at `(W n, U n)`; `b n` blocks of the wall follow. -/
structure Rg where
  N : Nat
  d : Nat → PD
  f : Nat → Bool
  b : Nat → Int
  W : Nat → Int
  U : Nat → Int
  g : Nat → Pt

def Rg.co (R : Rg) (n : Nat) : Bool := (R.d n).p.corner
def Rg.dy (R : Rg) (n : Nat) : Int := (R.d n).dy (R.f n)
def Rg.sh (R : Rg) (n : Nat) : Int := (R.d n).p.sh (R.f n)

/-- number of corners among `k` parts from `n` on -/
def Rg.cn (R : Rg) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => R.cn n k + if R.co (n + k) then 1 else 0

structure Rg.Ok (R : Rg) : Prop where
  hd : ∀ n, R.d n ∈ pds
  per : ∀ n, R.d (n + R.N) = R.d n
  alt : ∀ n, R.f (n + R.N) = !R.f n
  hb : ∀ n, 8 ≤ R.b n
  gu : ∀ n, Unit4 (R.g n)
  gs : ∀ n, R.g (n + 1) = if R.co n then (R.g n).mul ⟨0, 1⟩ else R.g n
  s0 : ∀ n, R.co n = false → R.W (n + 1) = R.W n + (R.d n).dx ∧ R.U (n + 1) = R.U n + R.dy n + 4 * R.b n
  s1 : ∀ n, R.co n = true → R.W (n + 1) = R.U n + R.dy n ∧ R.U (n + 1) = -(R.W n + (R.d n).dx) + 4 * R.b n
  lap : ∀ n, R.g (n + R.N) = R.g n ∧ R.W (n + R.N) = R.W n + 2 ∧ R.U (n + R.N) = R.U n + R.sh n
  c4 : ∀ n, R.cn n R.N = 4
  apart : ∀ n k, k ≤ R.N → R.cn n k = 2 → 24 < R.W n + R.W (n + k)

variable {R : Rg}

theorem Rg.Ok.num (h : R.Ok) (n : Nat) : -12 ≤ (R.d n).dx ∧ (R.d n).dx ≤ 0 ∧ 5 ≤ R.dy n ∧ R.dy n ≤ 18 ∧ (R.co n = true → (R.d n).dx ≤ -8)
    ∧ -2 ≤ R.sh n ∧ R.sh n ≤ 6 ∧ 8 ≤ R.b n := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := pds_num _ (h.hd n)
  exact ⟨h1, h2, (h3 _).1, (h3 _).2, h4, (h5 _).2.1, (h5 _).2.2, h.hb n⟩

theorem pds_dx : ∀ d ∈ pds, d.p.corner = false → -5 ≤ d.dx := by
  intro d hd
  simp only [pds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Rg.Ok.dx5 (h : R.Ok) (n : Nat) : R.co n = false → -5 ≤ (R.d n).dx := pds_dx _ (h.hd n)

/-- the shift of the wall behind a part from lap to lap -/
def Rg.sg (R : Rg) (n : Nat) : Int := R.sh n + R.dy (n + R.N) - R.dy n

theorem Rg.Ok.sg_num (h : R.Ok) (n : Nat) : -2 ≤ R.sg n ∧ R.sg n ≤ 2 ∧ R.sg n % 4 = 2 ∧ (R.co n = true → R.sg n = 2) := by
  obtain ⟨_, _, _, _, _, _, h6⟩ := pds_num _ (h.hd n)
  have := h6 (R.f n)
  unfold Rg.sg Rg.sh Rg.dy
  rw [h.per, h.alt]; exact this

/-! ### No corner, one corner, two corners -/

/-- no corner among the parts `n, …, r - 1` -/
def Rg.r0 (R : Rg) (n r : Nat) : Prop := n ≤ r ∧ ∀ i, n ≤ i → i < r → R.co i = false
def Rg.r1 (R : Rg) (n r : Nat) : Prop := ∃ c, R.r0 n c ∧ R.co c = true ∧ R.r0 (c + 1) r

theorem Rg.r0.cn {n k : Nat} : R.cn n k = 0 → R.r0 n (n + k) := by
  induction k with
  | zero => intro _; exact ⟨Nat.le_refl _, fun i h1 h2 => by omega⟩
  | succ k ih =>
    intro h
    simp only [Rg.cn] at h
    have h1 := ih (by omega)
    refine ⟨by omega, fun i h2 h3 => ?_⟩
    by_cases hi : i < n + k
    · exact h1.2 i h2 hi
    · obtain rfl : i = n + k := by omega
      cases hc : R.co (n + k)
      · rfl
      · rw [hc] at h; simp at h

theorem Rg.r1.cn {n k : Nat} : R.cn n k = 1 → R.r1 n (n + k) := by
  induction k with
  | zero => intro h; cases h
  | succ k ih =>
    intro h
    simp only [Rg.cn] at h
    cases hc : R.co (n + k)
    · rw [hc] at h
      obtain ⟨c, h1, h2, h3⟩ := ih (by simpa using h)
      refine ⟨c, h1, h2, by have := h3.1; omega, fun i h4 h5 => ?_⟩
      by_cases hi : i < n + k
      · exact h3.2 i h4 hi
      · obtain rfl : i = n + k := by omega
        exact hc
    · rw [hc] at h
      exact ⟨n + k, Rg.r0.cn (by simpa using h), hc, by omega, fun i h4 h5 => by omega⟩

theorem Rg.cn_add (n a : Nat) : ∀ k, R.cn n (a + k) = R.cn n a + R.cn (n + a) k
  | 0 => rfl
  | k + 1 => by rw [← Nat.add_assoc, Rg.cn, Rg.cn, Rg.cn_add n a k, Nat.add_assoc n a k, Nat.add_assoc]

theorem Rg.Ok.r0_facts (h : R.Ok) {n r : Nat} (hr : R.r0 n r) : R.g r = R.g n ∧ R.W r ≤ R.W n ∧ R.U n ≤ R.U r ∧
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

/-! ### Squares -/

/-- the square `(x, y)` of the frame of part `n` -/
def Rg.sq (R : Rg) (n : Nat) (x y : Int) : Pt := (R.g n).mul ⟨R.W n + x, R.U n + y⟩

theorem mul_inj {g v w : Pt} (hg : Unit4 g) (h : g.mul v = g.mul w) : v = w := by
  have h1 := congrArg Pt.x h
  have h2 := congrArg Pt.y h
  rcases hg with rfl | rfl | rfl | rfl <;> simp only [Pt.mul] at h1 h2 <;> apply Pt.ext' <;> omega

theorem Rg.Ok.sq0 (h : R.Ok) {n r : Nat} (hr : R.r0 n r) {x y x' y' : Int} (e : R.sq n x y = R.sq r x' y') :
    R.W n + x = R.W r + x' ∧ R.U n + y = R.U r + y' := by
  unfold Rg.sq at e; rw [(h.r0_facts hr).1] at e
  have := mul_inj (h.gu n) e
  simpa using this

theorem Rg.Ok.sq1 (h : R.Ok) {n r c : Nat} (hc : R.r0 n c ∧ R.co c = true ∧ R.r0 (c + 1) r) {x y x' y' : Int} (e : R.sq n x y = R.sq r x' y') :
    R.W n + x = -(R.U r + y') ∧ R.U n + y = R.W r + x' := by
  unfold Rg.sq at e
  rw [(h.r0_facts hc.2.2).1, h.gs, hc.2.1, if_pos rfl, (h.r0_facts hc.1).1, mul_assoc'] at e
  have := mul_inj (h.gu n) e
  simp only [Pt.mul, Pt.mk.injEq] at this; omega

theorem Rg.Ok.g2 (h : R.Ok) {n k : Nat} : ∀ {j}, R.cn n k = j → R.g (n + k) = (R.g n).mul (match j % 4 with | 0 => ⟨1, 0⟩ | 1 => ⟨0, 1⟩ | 2 => ⟨-1, 0⟩ | _ => ⟨0, -1⟩) := by
  induction k with
  | zero => rintro j rfl; exact (mul_one' _).symm
  | succ k ih =>
    intro j hj
    simp only [Rg.cn] at hj
    rw [show n + (k + 1) = (n + k) + 1 from rfl, h.gs, ih rfl]
    generalize R.cn n k = i at hj
    cases hc : R.co (n + k)
    · rw [hc] at hj; simp only [Bool.false_eq_true, if_false, Nat.add_zero] at hj ⊢; rw [hj]
    · rw [hc] at hj; simp only [if_true] at hj ⊢
      rw [← hj, mul_assoc']
      have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases this with e | e | e | e
      all_goals
        rw [e]
        first
        | rw [show (i + 1) % 4 = 1 by omega]
        | rw [show (i + 1) % 4 = 2 by omega]
        | rw [show (i + 1) % 4 = 3 by omega]
        | rw [show (i + 1) % 4 = 0 by omega]
        rfl

theorem Rg.Ok.sq2 (h : R.Ok) {n k : Nat} (hc : R.cn n k = 2) {x y x' y' : Int} (e : R.sq n x y = R.sq (n + k) x' y') :
    R.W n + x = -(R.W (n + k) + x') ∧ R.U n + y = -(R.U (n + k) + y') := by
  unfold Rg.sq at e
  rw [h.g2 hc, mul_assoc'] at e
  have := mul_inj (h.gu n) e
  simp only [Pt.mul, Pt.mk.injEq] at this; omega

/-- the exit of a corner seen from the next part -/
theorem Rg.Ok.sq_exit (h : R.Ok) {n : Nat} (hc : R.co n = true) (x y : Int) :
    R.sq n x y = R.sq (n + 1) (y - R.dy n) ((R.d n).dx - x - 4 * R.b n) := by
  unfold Rg.sq
  rw [h.gs, hc, if_pos rfl, (h.s1 n hc).1, (h.s1 n hc).2, mul_assoc']
  congr 1
  apply Pt.ext' <;> simp only [Pt.mul] <;> omega

theorem Rg.Ok.sq_exit0 (h : R.Ok) {n : Nat} (hc : R.co n = false) (x y : Int) :
    R.sq n x y = R.sq (n + 1) (x - (R.d n).dx) (y - R.dy n - 4 * R.b n) := by
  unfold Rg.sq
  rw [h.gs, hc, if_neg (by decide), (h.s0 n hc).1, (h.s0 n hc).2]
  congr 1
  apply Pt.ext' <;> simp only [] <;> omega

theorem Rg.Ok.sq_lap (h : R.Ok) (n : Nat) (x y : Int) : R.sq n x y = R.sq (n + R.N) (x - 2) (y - R.sh n) := by
  unfold Rg.sq
  rw [(h.lap n).1, (h.lap n).2.1, (h.lap n).2.2]
  congr 1
  apply Pt.ext' <;> simp only [] <;> omega

/-- A strip along the wall in front of part `p + 1` (what the ant touches there) and a strip of another part `q + 1` of the same
lap have no common square. -/
theorem Rg.Ok.strips (h : R.Ok) {p q : Nat} {x y x' y' : Int} (hpq : p < q) (hx : -12 ≤ x) (hx' : -12 ≤ x')
    (hT : (-4 * R.b p + 11 ≤ y ∧ y ≤ R.dy (p + 1) + 12 ∧ p + 2 ≤ q) ∨
      (R.co p = true ∧ -4 * R.b p + 1 ≤ y ∧ y ≤ -4 * R.b p + 12 ∧ q + 2 ≤ p + R.N))
    (hZ : (-4 * R.b q + 8 ≤ y' ∧ (R.co (q + 1) = false → y' ≤ R.dy (q + 1) + 4 * R.b (q + 1) - 12) ∧ q + 2 ≤ p + R.N) ∨
      (((R.co q = true → -4 * R.b q + (R.d q).dx + 13 ≤ y') ∧ (R.co q = false → -4 * R.b q - 4 ≤ y')) ∧ y' ≤ -12 ∧ q + 1 ≤ p + R.N)) :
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
    · have := ((h.r0_facts (n := p + 1) (r := q) ⟨by omega, fun i h1 h2 => hr.2 i h1 (by omega)⟩).2.2.2 (by omega)).1
      rcases hZ with hZ | hZ
      · rcases hT with hT | hT <;> omega
      · have := hZ.1.2 hq0; rcases hT with hT | hT <;> omega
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
      rcases hT with hT | hT
      · omega
      · by_cases hqc : q + 1 = c
        · omega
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
      rcases hT with hT | hT <;> omega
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
    by_cases hqp : q + 1 = p + R.N
    · rcases hZ with hZ | hZ
      · omega
      · rw [hqp] at f2; rcases hT with hT | hT <;> omega
    · have hq0 : R.co (q + 1) = false := hr.2 _ (Nat.le_refl _) (by omega)
      have hs' := h.s0 _ hq0
      have := (h.r0_facts (n := q + 1) (r := p + R.N) ⟨by omega, fun i h4 h5 => hr.2 i h4 (by omega)⟩).2.2.2 (by omega)
      rcases hZ with hZ | hZ
      · have := hZ.2.1 hq0; rcases hT with hT | hT <;> omega
      · rcases hT with hT | hT <;> omega

end Langton.Design
