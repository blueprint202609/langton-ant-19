import LangtonAnt.PropA.Old
/-! # Squares met in the last seven laps belong to parts that move together -/
set_option maxRecDepth 100000
namespace Langton.PropA
open Langton.Design
variable {R : Rg}

/-- how far part `n` moves in two laps -/
def tau (R : Rg) (n : Nat) : Pt := (R.g n).mul ⟨4, 4 * v R n⟩

theorem Wk.tau_lag (h : Wk R) (n j : Nat) : tau R (n + j * R.N) = tau R n := by
  unfold tau; rw [(h.lag n j).2.1, (h.lag n j).2.2.2.1]

theorem Wk.tau_next (h : Wk R) {n : Nat} (hd : del R n = 0) : tau R (n + 1) = tau R n := by
  unfold tau; rw [h.gs]
  unfold del at hd
  have := (h.num n).2.2.2.2.1
  cases hc : R.co n
  · rw [hc] at hd; simp only [Bool.false_eq_true, if_false] at hd ⊢
    rw [show v R (n + 1) = v R n by omega]
  · have := (this hc).2
    rw [hc] at hd; simp only [if_true] at hd ⊢
    rw [show v R (n + 1) = -1 by omega, this, mul_assoc']; congr 1

theorem Wk.tau_chain (h : Wk R) {p q : Nat} (hpq : p ≤ q) (h0 : ∀ r, p ≤ r → r < q → del R r = 0) : tau R p = tau R q := by
  induction q with
  | zero => obtain rfl : p = 0 := by omega
            rfl
  | succ q ih =>
    by_cases hp : p = q + 1
    · rw [hp]
    · rw [h.tau_next (h0 q (by omega) (by omega))]; exact ih (by omega) fun r a b => h0 r a (by omega)

/-- the first growing wall between `p` and `q` -/
theorem Wk.first (h : Wk R) (p q : Nat) : (∀ r, p ≤ r → r < q → del R r = 0) ∨
    ∃ r, p ≤ r ∧ r < q ∧ 0 < del R r ∧ ∀ i, p ≤ i → i < r → del R i = 0 := by
  induction q with
  | zero => left; intro r _ h; omega
  | succ q ih =>
    rcases ih with ih | ⟨r, h1, h2, h3, h4⟩
    · by_cases hq : p ≤ q ∧ 0 < del R q
      · exact .inr ⟨q, hq.1, by omega, hq.2, ih⟩
      · left; intro r h1 h2
        by_cases hr : r = q
        · subst hr; have := h.ord r; omega
        · exact ih r h1 (by omega)
    · exact .inr ⟨r, h1, by omega, h3, h4⟩

/-- behind a corner there are only parts of speed `-1` until the first growing wall -/
theorem Wk.slow (h : Wk R) {c q : Nat} (hc : R.co c = true) (hq : c + 1 ≤ q) (h0 : ∀ r, c ≤ r → r < q → del R r = 0) :
    v R q = -1 ∧ R.W q = R.W (c + 1) := by
  induction q with
  | zero => omega
  | succ q ih =>
    have hd := h0 q (by omega) (by omega)
    unfold del at hd
    by_cases hp : c = q
    · subst hp; rw [hc] at hd; simp only [if_true] at hd; exact ⟨by omega, rfl⟩
    · obtain ⟨i1, i2⟩ := ih (by omega) fun r a b => h0 r a (by omega)
      have := (h.num q).2.2.2.2.2.2.2
      have hcq : R.co q = false := by
        cases hx : R.co q
        · rfl
        · have := ((h.num q).2.2.2.2.1 hx).2; omega
      rw [hcq] at hd; simp only [Bool.false_eq_true, if_false] at hd
      have := (h.s0 q hcq).1
      exact ⟨by omega, by omega⟩

theorem Wk.slow' (h : Wk R) {c r : Nat} (hc : R.co c = true) (hq : c ≤ r) (h0 : ∀ i, c ≤ i → i < r → del R i = 0) :
    R.W (r + 1) = R.W (c + 1) := by
  by_cases hcr : c = r
  · rw [hcr]
  · obtain ⟨i1, i2⟩ := h.slow hc (by omega) h0
    have := (h.num r).2.2.2.2.2.2.2
    have hcq : R.co r = false := by
      cases hx : R.co r
      · rfl
      · have := ((h.num r).2.2.2.2.1 hx).2; omega
    have := (h.s0 r hcq).1; omega

/-- numbers of a growing wall -/
theorem Wk.grown (h : Wk R) {r : Nat} (hr : 0 < del R r) :
    (v R (r + 1) = 1 ∨ v R (r + 1) = 0) ∧ (R.co r = false → (v R r = 0 ∧ v R (r + 1) = 1 ∧ del R r = 1 ∨ v R r = -1 ∧ (v R (r + 1) = 0 ∧ del R r = 1 ∨ v R (r + 1) = 1 ∧ del R r = 2)) ∧ (R.d r).dx = 0)
    ∧ (R.co r = true → (v R (r + 1) = 0 ∧ del R r = 1 ∨ v R (r + 1) = 1 ∧ del R r = 2)) := by
  have n0 := h.num r
  have n1 := (h.num (r + 1)).2.2.2.2.2.2.2
  have hd : del R r = v R (r + 1) - (if R.co r then -1 else v R r) := rfl
  cases hc : R.co r
  · rw [hc] at hd; simp only [Bool.false_eq_true, if_false] at hd
    exact ⟨by omega, (fun _ => ⟨by omega, by omega⟩), (fun h => nomatch h)⟩
  · rw [hc] at hd; simp only [if_true] at hd
    exact ⟨by omega, (fun h => nomatch h), (fun _ => by omega)⟩

/-! ### Bounds in the older lap, at most seven laps ago -/

/-- squares met before or at a straight part `r` in front of a growing wall -/
theorem Wk.met_end (h : Wk R) {a r j : Nat} (hj : j ≤ 7) (hr : R.r0 (a + j * R.N) r) (hc : R.co r = false) {x y : Int} (hm : Met R a x y) :
    R.U a + y ≤ R.U r + R.dy r + 14 ∧ (v R r = 0 → R.U a + y ≤ R.U r + R.dy r + 2) := by
  obtain ⟨r', rfl, hr'⟩ := h.r0_old hr
  have l := h.lag r' j
  have n0 := h.num r'
  have hcr : R.co r' = false := by rw [← l.2.2.1]; exact hc
  have key : R.U a + y ≤ R.U r' + R.dy r' := by
    by_cases har : a < r'
    · have := h.met_le hr' har hm; omega
    · obtain rfl : a = r' := by have := hr'.1; omega
      rcases hm with ⟨h1, _⟩ | ⟨n, _, h1, _⟩
      · exact Int.add_le_add_left (h1.2.2.2.1 hcr).2.2.1 _
      · have := h1.2.1; omega
  rw [l.2.2.2.1]
  rcases n0.2.2.2.2.2.2.2 with hv | hv | hv
  · have := l.2.2.2.2.2.1 hv; omega
  · have := l.2.2.2.2.2.2.1 hv.1; omega
  · have := l.2.2.2.2.2.2.2 hv.1; omega

/-- squares met at or behind part `s`, but not in the wall in front of it -/
theorem Wk.met_start (h : Wk R) {a s j : Nat} (hj : j ≤ 7) (hr : R.r0 s (a + j * R.N)) (hs0 : R.N ≤ a) (hb : a + j * R.N ≤ s + R.N) {x y : Int} (hm : Met R a x y)
    (hc : s < a + j * R.N ∨ Core R a x y) : R.U s - 20 ≤ R.U a + y ∧ (v R s = 0 → R.U s - 4 ≤ R.U a + y) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + j * R.N := ⟨s - j * R.N, by omega⟩
  obtain ⟨a', ha', hr'⟩ := h.r0_old hr
  obtain rfl : a = a' := by omega
  have l := h.lag s' j
  have n0 := h.num s'
  have key : R.U s' - 2 ≤ R.U a + y := by
    by_cases hsa : s' < a
    · have := h.ray_ge hr' hsa hm.ray; omega
    · obtain rfl : s' = a := by have := hr'.1; omega
      rcases hc with hc | hc
      · omega
      · have := hc.2.1; omega
  rw [l.2.2.2.1]
  rcases n0.2.2.2.2.2.2.2 with hv | hv | hv
  · have := l.2.2.2.2.2.1 hv; omega
  · have := l.2.2.2.2.2.2.1 hv.1; omega
  · have := l.2.2.2.2.2.2.2 hv.1; omega

/-! ### The present square -/

/-- the square belongs to the end of part `n`: copy it with part `n` (`S`: with some room to spare) -/
def Own (R : Rg) (S : Prop) (n : Nat) (y : Int) : Prop := 0 < del R n ∧ y ≤ -5 - 16 * v R (n + 1) ∧ (S → y ≤ -5 - 16 * v R (n + 1) - 4 * del R n)
/-- copy it with the next part -/
def Nxt (R : Rg) (S : Prop) (n : Nat) (y : Int) : Prop :=
  del R n = 0 ∨ ((R.co n = true ∨ v R n = -1) → 15 ≤ y + 4 * R.b n ∧ (S → 15 + 4 * del R n ≤ y + 4 * R.b n)) ∧
    (R.co n = false → v R n = 0 → 3 ≤ y + 4 * R.b n ∧ (S → 3 + 4 * del R n ≤ y + 4 * R.b n))

/-- a square met now in frame `q`, to be copied with part `t` -/
def Now (R : Rg) (S : Prop) (q t : Nat) (x y : Int) : Prop :=
  Core R q x y ∧ t = q ∨ ∃ n, q = n + 1 ∧ Tail R n x y ∧ (t = q ∧ Nxt R S n y ∨ t = n ∧ Own R S n y)

theorem Now.ray {S : Prop} {q t : Nat} {x y : Int} (hn : Now R S q t x y) : Ray R q x y := by
  rcases hn with ⟨h1, _⟩ | ⟨n, h1, h2, _⟩
  · exact .inl h1
  · exact .inr ⟨n, h1, h2⟩

/-- beyond a growing wall -/
theorem Wk.now_ge (h : Wk R) {S : Prop} {q r : Nat} (hr : R.r0 r q) (hrq : r < q) (hd : 0 < del R r) (hr21 : 21 * R.N ≤ r) {x y : Int} (hn : Now R S q q x y) :
    (v R r = -1 → R.U r + R.dy r + 15 ≤ R.U q + y) ∧ R.U r + R.dy r + 3 ≤ R.U q + y := by
  have hc := hr.2 r (Nat.le_refl _) hrq
  have g := (h.grown hd).2.1 hc
  have b := (h.big r hr21 hd).1
  have s0 := (h.s0 r hc).2
  by_cases hq : q = r + 1
  · subst hq
    rcases hn with ⟨h1, _⟩ | ⟨n, h1, h2, h3⟩
    · have := h1.2.1; omega
    · obtain rfl : n = r := by omega
      rcases h3 with h3 | h3
      · rcases h3.2 with h4 | h4
        · omega
        · constructor
          · intro hv; have := (h4.1 (.inr hv)).1; omega
          · rcases g.1 with g | g
            · have := (h4.2 hc g.1).1; omega
            · have := (h4.1 (.inr g.1)).1; omega
      · omega
  · have := h.ray_ge (r0_sub' hr (by omega : r ≤ r + 1) (by omega)) (by omega) hn.ray
    have := h.num (r + 1)
    omega

/-- before a growing wall -/
theorem Wk.ray_le (h : Wk R) {q r : Nat} (hr : R.r0 q r) (hc : R.co r = false) {x y : Int} (hn : Ray R q x y) : R.U q + y ≤ R.U r + R.dy r := by
  have n1 := h.num q
  have n2 := h.num r
  have s1 := (h.side hr).2.2
  rcases hn with h1 | ⟨n, _, h1⟩
  · by_cases hqr : q < r
    · have := s1.2 hqr
      have := h1.2.2.2.1 (hr.2 q (Nat.le_refl _) hqr); omega
    · obtain rfl : q = r := by have := hr.1; omega
      exact Int.add_le_add_left (h1.2.2.2.1 hc).2.2.1 _
  · have := h1.2.1; omega

/-- squares met on the side in front of the corner `c` do not reach further inwards than the corner -/
theorem Wk.ray_in (h : Wk R) {q c : Nat} (hr : R.r0 q c) (hc : R.co c = true) {x y : Int} (hn : Ray R q x y) : R.W c + (R.d c).dx ≤ R.W q + x := by
  have nc := h.num c
  have := nc.2.2.2.2.1 hc
  have s1 := (h.side hr).2.1
  rcases hn with h1 | ⟨n, _, h1⟩
  · by_cases hqc : q < c
    · have hcq := hr.2 q (Nat.le_refl _) hqc
      have := (h.side (r0_sub' hr (by omega : q ≤ q + 1) (by omega))).2.1
      have := (h.s0 q hcq).1
      have := (h1.2.2.2.1 hcq).2.2.2
      omega
    · obtain rfl : q = c := by have := hr.1; omega
      exact Int.add_le_add_left (h1.2.2.2.2 hc) _
  · have := h1.1; omega

/-- the end of a growing wall behind a corner -/
theorem Wk.corner_end (h : Wk R) {c r : Nat} (hc : R.co c = true) (hcr : c ≤ r) (hr : R.r0 (c + 1) (r + 1)) (hd : 0 < del R r) (hr21 : 21 * R.N ≤ r) :
    -(R.W c + (R.d c).dx) + 36 ≤ R.U (r + 1) ∧ (v R (r + 1) = 1 → R.co r = true ∨ v R r = -1 → -(R.W c + (R.d c).dx) + 72 ≤ R.U (r + 1)) := by
  have b := h.big r hr21 hd
  have g := h.grown hd
  have s1 := h.s1 c hc
  by_cases hr' : c = r
  · subst hr'
    refine ⟨by omega, fun hv _ => ?_⟩
    have := g.2.2 hc; have := b.2 (by omega); omega
  · have hcr' : R.co r = false := hr.2 r (by omega) (by omega)
    have s0 := (h.s0 r hcr').2
    have := (h.side (r0_sub hr (by omega : c + 1 ≤ r) (by omega))).2.2.1
    have := h.num r; have := h.num c
    refine ⟨by omega, fun hv hv' => ?_⟩
    have := (g.2.1 hcr').1
    rcases hv' with hv' | hv'
    · rw [hcr'] at hv'; cases hv'
    · have := b.2 (by omega); omega

/-- without a growing wall the speed stays the same up to the corner -/
theorem Wk.same_speed (h : Wk R) {q c : Nat} (hr : R.r0 q c) (h0 : ∀ r, q ≤ r → r < c → del R r = 0) : v R c = v R q := by
  obtain ⟨h1, h2⟩ := hr
  induction c with
  | zero => obtain rfl : q = 0 := by omega
            rfl
  | succ c ih =>
    by_cases hp : q = c + 1
    · rw [hp]
    · rw [← ih (fun r a b => h0 r a (by omega)) (by omega) fun i a b => h2 i a (by omega)]
      have := h0 c (by omega) (by omega)
      unfold del at this
      rw [h2 c (by omega) (by omega)] at this; simp only [Bool.false_eq_true, if_false] at this; omega

theorem Wk.del_lag (h : Wk R) (m j : Nat) : del R (m + j * R.N) = del R m := by
  unfold del
  rw [show m + j * R.N + 1 = m + 1 + j * R.N by omega, (h.lag (m + 1) j).2.2.2.1, (h.lag m j).2.2.2.1, (h.lag m j).2.2.1]

/-- The older square (frame `a`; `C`: it belongs to the word of part `a`) can be copied with part `t`: it moves with `t`, and it is not at the wrong end of a growing wall. -/
def Good (R : Rg) (S C : Prop) (a t : Nat) (x y : Int) : Prop :=
  (tau R a = tau R t ∧ ∀ m, a = m + 1 → S → 0 < del R m → 4 * del R m + 1 ≤ y + 4 * R.b m) ∨
    ∃ m, a = m + 1 ∧ (Tail R m x y ∧ ¬C) ∧ tau R m = tau R t ∧ (S → 0 < del R m → y ≤ -4 * del R m - 2)

/-- not at the beginning of the wall in front of `a` -/
theorem Wk.far_left (h : Wk R) {m j : Nat} (hj : j ≤ 7) (hr : 21 * R.N ≤ m + j * R.N) (hd : 0 < del R m) {y : Int}
    (hy : R.U (m + 1 + j * R.N) - 8 ≤ R.U (m + 1) + y ∨
      ((R.co m = true ∨ v R m = -1) → R.U (m + 1 + j * R.N) - 4 * R.b (m + j * R.N) + 15 + 4 * del R m ≤ R.U (m + 1) + y) ∧
      (R.co m = false → v R m = 0 → R.U (m + 1 + j * R.N) - 4 * R.b (m + j * R.N) + 3 + 4 * del R m ≤ R.U (m + 1) + y)) :
    4 * del R m + 1 ≤ y + 4 * R.b m := by
  have l := h.lag m j
  have dl := h.del_lag m j
  have g := h.grown hd
  have b := h.big _ hr (by rw [dl]; exact hd)
  rw [dl] at b
  rw [show m + 1 + j * R.N = m + j * R.N + 1 by omega] at hy
  have n0 := h.num m
  cases hc : R.co m
  · have s1 := (h.s0 m hc).2
    have s2 := (h.s0 (m + j * R.N) (by rw [l.2.2.1]; exact hc)).2
    have g := (g.2.1 hc).1
    rcases g with g | g
    · have := l.2.2.2.2.2.2.1 g.1
      rcases hy with hy | hy
      · omega
      · have := hy.2 hc g.1; omega
    · have := l.2.2.2.2.2.2.2 g.1
      rcases hy with hy | hy
      · rcases g.2 with g | g
        · omega
        · have := b.2 g.2; omega
      · have := hy.1 (.inr g.1); omega
  · have s1 := (h.s1 m hc).2
    have s2 := (h.s1 (m + j * R.N) (by rw [l.2.2.1]; exact hc)).2
    have g := g.2.2 hc
    rcases hy with hy | hy
    · rcases g with g | g
      · omega
      · have := b.2 g.2; omega
    · have := hy.1 (.inl hc); omega

/-- not at the end of the wall in front of `a` -/
theorem Wk.far_right (h : Wk R) {m j : Nat} (hj : j ≤ 7) (hd : 0 < del R m) {y : Int}
    (hy : R.U (m + 1) + y ≤ R.U (m + 1 + j * R.N) - 5 - 16 * v R (m + 1) - 4 * del R m) : y ≤ -4 * del R m - 2 := by
  have l := (h.lag (m + 1) j).2.2.2.2.2
  rcases (h.grown hd).1 with g | g
  · have := l.1 g; omega
  · have := l.2.1 g; omega

theorem Wk.near (h : Wk R) {S : Prop} {a q t j : Nat} (hj : j ≤ 7) (hrel : Rel R (a + j * R.N) q) (hb1 : a + j * R.N ≤ q + R.N) (hb2 : q ≤ a + j * R.N + R.N)
    (hq : 22 * R.N ≤ q) {x2 y2 x1 y1 : Int} (hm : Met R a x2 y2) {C : Prop}
    (kd : Core R a x2 y2 ∧ C ∨ ∃ m, a = m + 1 ∧ Tail R m x2 y2 ∧ ¬C) (hn : Now R S q t x1 y1) (hS : S → 24 * R.N ≤ q)
    (e : R.sq a x2 y2 = R.sq q x1 y1) : Good R S C a t x2 y2 := by
  have hjN : j * R.N ≤ 7 * R.N := Nat.mul_le_mul_right _ hj
  have haN : R.N ≤ a := by omega
  rw [h.sq_lag a j] at e
  have la := h.lag a j
  have lt := h.tau_lag a j
  have lt' := fun m => h.tau_lag m j
  have hray := hn.ray
  have nq := h.num q
  have left : ∀ m, a = m + 1 → 0 < del R m → S → R.U (a + j * R.N) - 8 ≤ R.U a + y2 → 4 * del R m + 1 ≤ y2 + 4 * R.b m := by
    rintro m rfl hd s0 hy
    exact h.far_left hj (by have := hS s0; omega) hd (.inl hy)
  have dl := fun m => h.del_lag m j
  generalize ha' : a + j * R.N = a' at *
  -- the kind of the older square
  have kind : Core R a x2 y2 ∨ ∃ m, a = m + 1 ∧ Tail R m x2 y2 ∧ ¬C := by
    rcases kd with h1 | h1
    · exact .inl h1.1
    · exact .inr h1
  have tnow : t = q ∧ Now R S q q x1 y1 ∨ ∃ n, q = n + 1 ∧ t = n ∧ Tail R n x1 y1 ∧ Own R S n y1 := by
    rcases hn with ⟨h1, h2⟩ | ⟨n, h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
    · exact .inl ⟨h2, .inl ⟨h1, rfl⟩⟩
    · exact .inl ⟨h3, .inr ⟨n, h1, h2, .inl ⟨rfl, h4⟩⟩⟩
    · exact .inr ⟨n, h1, h3, h2, h4⟩
  cases hrel with
  | behind hr =>
    obtain ⟨e1, e2⟩ := h.sq0 hr e
    have hle := hr.1
    rcases h.first a' q with h0 | ⟨r, r1, r2, r3, r4⟩
    · rcases tnow with ⟨rfl, hnow⟩ | ⟨n, rfl, rfl, ht, ho⟩
      · left; refine ⟨by rw [← lt]; exact h.tau_chain hle h0, fun m hm1 s0 hd => ?_⟩
        by_cases hlt : a' < t
        · have := h.ray_ge hr hlt hray
          have := h.num a'
          exact left m hm1 hd s0 (by omega)
        · obtain rfl : a' = t := by omega
          rcases hnow with ⟨h5, _⟩ | ⟨n, h5, h6, h7⟩
          · have := h5.2.1; exact left m hm1 hd s0 (by omega)
          · have hnm : n = m + j * R.N := by omega
            have hdn : del R n = del R m := by rw [hnm]; exact dl m
            rcases h7 with ⟨_, h8 | h8⟩ | ⟨h7, _⟩
            · omega
            · subst hm1
              have l := h.lag m j
              refine h.far_left hj (by have := hS s0; omega) hd (.inr ?_)
              rw [show m + 1 + j * R.N = a' by omega, ← hnm]
              rw [hnm, l.2.2.1, l.2.2.2.1, ← hnm, hdn] at h8
              exact ⟨fun hx => by have := (h8.1 hx).2 s0; omega, fun hx hy => by have := (h8.2 hx hy).2 s0; omega⟩
            · omega
      · have : a' = t + 1 := by
          apply Nat.le_antisymm hle; apply Nat.le_of_not_lt; intro hl
          have := h0 t (by omega) (by omega); have := ho.1; omega
        subst this
        rcases kind with hk | ⟨m, rfl, hk⟩
        · have := h.met_start hj (s := t + 1) (a := a) ⟨by omega, fun i _ _ => by omega⟩ haN (by omega) hm (.inr hk)
          have := h.grown ho.1; have := ho.2.1; omega
        · right; refine ⟨m, rfl, hk, by rw [← lt' m, show m + j * R.N = t by omega], fun s0 hd => ?_⟩
          have hdn : del R t = del R m := by rw [← dl m]; congr 1; omega
          have hv : v R (t + 1) = v R (m + 1) := la.2.2.2.1
          have := ho.2.2 s0
          exact h.far_right hj hd (by rw [show m + 1 + j * R.N = t + 1 by omega]; omega)
    · have hcr := hr.2 r r1 r2
      have me := h.met_end hj (a := a) (ha' ▸ r0_sub hr r1 (by omega)) hcr hm
      have g := (h.grown r3).2.1 hcr
      rcases tnow with ⟨rfl, hnow⟩ | ⟨n, rfl, rfl, ht, ho⟩
      · have := h.now_ge (r0_sub' hr r1 (by omega)) r2 r3 (by omega) hnow
        omega
      · by_cases hrn : r = t
        · subst hrn; left; refine ⟨by rw [← lt]; exact h.tau_chain r1 r4, fun m hm1 s0 hd => ?_⟩
          have := h.ray_ge hr (by omega) hray
          have := h.num a'
          exact left m hm1 hd s0 (by omega)
        · have hct := hr.2 t (by omega) (by omega)
          have := (h.s0 t hct).2
          have := ht.2.2
          have s2 := (h.s0 r hcr).2
          have := (h.side (r0_sub (r0_sub' hr (by omega : a' ≤ r + 1) (by omega)) (by omega : r + 1 ≤ t) (by omega))).2.2.1
          have := h.big r (by omega) r3
          have := h.num t
          omega
  | ahead hr hlt =>
    obtain ⟨e1, e2⟩ := h.sq0 hr e.symm
    have ms := fun s h1 h2 h3 => h.met_start hj (s := s) (a := a) (ha' ▸ r0_sub' hr h1 h2) haN (by omega) hm h3
    rcases tnow with ⟨rfl, hnow⟩ | ⟨n, rfl, rfl, ht, ho⟩
    · rcases h.first t a' with h0 | ⟨r, r1, r2, r3, r4⟩
      · left; refine ⟨by rw [← lt]; exact (h.tau_chain hr.1 h0).symm, fun m hm1 s0 hd => ?_⟩
        have := h0 (m + j * R.N) (by omega) (by omega)
        rw [dl] at this; omega
      · have hcr := hr.2 r r1 r2
        have s2 := (h.s0 r hcr).2
        have := h.ray_le (r0_sub hr r1 (by omega)) hcr hray
        have hbig := h.big r (by omega) r3
        have g := h.grown r3
        have fin : (r + 1 < a' ∨ Core R a x2 y2) → False := by
          intro hx
          have := ms (r + 1) (by omega) (by omega) (by rw [ha']; exact hx)
          omega
        rcases kind with hk | ⟨m, rfl, hk⟩
        · exact (fin (.inr hk)).elim
        · by_cases hra : r + 1 < a'
          · exact (fin (.inl hra)).elim
          · have hdn : del R r = del R m := by rw [← dl m]; congr 1; omega
            have hv : v R (r + 1) = v R (m + 1) := by rw [← la.2.2.2.1]; congr 1; omega
            right; refine ⟨m, rfl, hk, by rw [← lt' m, show m + j * R.N = r by omega]; exact (h.tau_chain r1 r4).symm, fun s0 hd => ?_⟩
            refine h.far_right hj hd ?_
            rw [show m + 1 + j * R.N = r + 1 by omega]
            rcases g.2.1 hcr with ⟨g | g, _⟩
            · omega
            · rcases g.2 with g | g
              · omega
              · have := hbig.2 g.2; omega
    · have := ms (t + 1) (Nat.le_refl _) (by omega) (by rw [ha']; exact .inl hlt)
      have := h.grown ho.1; have := ho.2.1; omega
  | before c h1 h2 h3 =>
    obtain ⟨e1, e2⟩ := h.sq1 ⟨h1, h2, h3⟩ e
    have hc1 := h.s1 c h2
    have nc := h.num c
    have k1 := h1.1
    have k3 := h3.1
    have hin : -(R.W a' + (x2 - 2 * j)) ≤ -(R.W c + (R.d c).dx) + 14 := by
      obtain ⟨c', rfl, hc'⟩ := h.r0_old (a := a) (j := j) (ha' ▸ h1)
      have lc := h.lag c' j
      have := h.ray_in hc' (by rw [← lc.2.2.1]; exact h2) hm.ray
      omega
    -- a growing wall on the first side
    have sideA : R.W q = R.W (c + 1) → ∀ r, a' ≤ r → r < c → 0 < del R r → False := by
      intro hW r r1 r2 r3
      have hcr := h1.2 r r1 r2
      have me := h.met_end hj (a := a) (ha' ▸ r0_sub h1 r1 (by omega)) hcr hm
      have := (h.s0 r hcr).2
      have := (h.side (r0_sub' h1 (by omega : a' ≤ r + 1) (by omega))).2.2.1
      have := h.big r (by omega) r3
      have := hray.low
      omega
    rcases h.first c q with h0 | ⟨r, r1, r2, r3, r4⟩
    · have hs := h.slow h2 k3 h0
      rcases tnow with ⟨rfl, hnow⟩ | ⟨n, rfl, rfl, ht, ho⟩
      · rcases h.first a' c with h0' | ⟨r, r1, r2, r3, _⟩
        · left; refine ⟨by rw [← lt, h.tau_chain k1 h0']; exact h.tau_chain (by omega) h0, fun m hm1 s0 hd => ?_⟩
          have := (h.side h1).2.2.1
          have := hray.low
          exact left m hm1 hd s0 (by omega)
        · exact (sideA hs.2 r r1 r2 r3).elim
      · have := h0 t (by omega) (by omega); have := ho.1; omega
    · have ce := h.corner_end h2 r1 (r0_sub h3 (by omega) (by omega)) r3 (by omega)
      rcases tnow with ⟨rfl, hnow⟩ | ⟨n, rfl, rfl, ht, ho⟩
      · exfalso
        by_cases hrc : r = c
        · subst hrc
          by_cases hq1 : t = r + 1
          · subst hq1
            rcases hnow with ⟨h5, _⟩ | ⟨n, h5, h6, h7⟩
            · have := h5.2.1; omega
            · obtain rfl : n = r := by omega
              rcases h7 with ⟨_, h8 | h8⟩ | ⟨h7, _⟩
              · omega
              · have := (h8.1 (.inl h2)).1; omega
              · omega
          · have := h.ray_ge h3 (by omega) hray
            have := h.num (r + 1); omega
        · have hs := h.slow h2 (q := r) (by omega) r4
          have hcr : R.co r = false := h3.2 r (by omega) (by omega)
          have := (h.now_ge (r0_sub' h3 (by omega) (by omega)) r2 r3 (by omega) hnow).1 hs.1
          have := (h.side (r0_sub h3 (by omega : c + 1 ≤ r) (by omega))).2.2.1
          have := h.num r
          omega
      · by_cases hrn : r = t
        · subst hrn
          have hW := h.slow' h2 r1 r4
          rcases h.first a' c with h0' | ⟨r', q1, q2, q3, _⟩
          · left; refine ⟨by rw [← lt, h.tau_chain k1 h0']; exact h.tau_chain r1 r4, fun m hm1 s0 hd => ?_⟩
            have := (h.side h1).2.2.1
            have := hray.low
            exact left m hm1 hd s0 (by omega)
          · exact (sideA hW r' q1 q2 q3).elim
        · exfalso
          have hct := h3.2 t (by omega) (by omega)
          have := (h.s0 t hct).2
          have := ht.2.2
          have := (h.side (r0_sub (r0_sub' h3 (by omega : c + 1 ≤ r + 1) (by omega)) (by omega : r + 1 ≤ t) (by omega))).2.2.1
          have := h.num t
          omega
  | after c h1 h2 h3 =>
    obtain ⟨e1, e2⟩ := h.sq1 ⟨h1, h2, h3⟩ e.symm
    have hc1 := h.s1 c h2
    have nc := h.num c
    have k1 := h1.1
    have k3 := h3.1
    have hin := h.ray_in h1 h2 hray
    -- nothing grows on the first side, or a contradiction
    have sideA : R.W (c + 1) - 22 ≤ R.W a' + (x2 - 2 * j) → (∀ r, q ≤ r → r < c → del R r = 0) ∧ t = q := by
      intro hW
      rcases h.first q c with h0 | ⟨r, r1, r2, r3, _⟩
      · refine ⟨h0, ?_⟩
        rcases tnow with ⟨h5, _⟩ | ⟨n, rfl, rfl, ht, ho⟩
        · exact h5
        · exfalso
          have := h.same_speed h1 h0
          have := (nc.2.2.2.2.1 h2).2
          have := (h.side h1).2.2.1
          have := ho.2.1
          omega
      · exfalso
        have hcr := h1.2 r r1 r2
        have := h.ray_le (r0_sub h1 r1 (by omega)) hcr hray
        have := (h.s0 r hcr).2
        have := (h.side (r0_sub' h1 (by omega : q ≤ r + 1) (by omega))).2.2.1
        have := h.big r (by omega) r3
        omega
    rcases h.first c a' with h0 | ⟨r, r1, r2, r3, r4⟩
    · have hs := h.slow h2 k3 h0
      have hx : -8 ≤ x2 := by
        have hva : v R a = -1 := by rw [← la.2.2.2.1]; exact hs.1
        have na := (h.num a)
        have hca : R.co a = false := by
          cases hx : R.co a
          · rfl
          · have := (na.2.2.2.2.1 hx).2; omega
        rcases hm with ⟨m1, _⟩ | ⟨n, _, m1, _⟩
        · have := (m1.2.2.2.1 hca).2.2.2; omega
        · have := m1.1; omega
      obtain ⟨s1, s2⟩ := sideA (by omega)
      left; refine ⟨by rw [← lt, s2, h.tau_chain k1 s1]; exact (h.tau_chain (by omega) h0).symm, fun m hm1 s0 hd => ?_⟩
      have := h0 (m + j * R.N) (by omega) (by omega)
      rw [dl] at this; omega
    · have ce := h.corner_end h2 r1 (r0_sub h3 (by omega) (by omega)) r3 (by omega)
      have g := h.grown r3
      have fin : (r + 1 < a' ∨ Core R a x2 y2) → False := by
        intro hx
        have := h.met_start hj (s := r + 1) (a := a) (ha' ▸ r0_sub' h3 (by omega) (by omega)) haN (by omega) hm (by rw [ha']; exact hx)
        omega
      rcases kind with hk | ⟨m, rfl, hk⟩
      · exact (fin (.inr hk)).elim
      · by_cases hra : r + 1 < a'
        · exact (fin (.inl hra)).elim
        · have ear : a' = r + 1 := by omega
          have hW := h.slow' h2 r1 r4
          obtain ⟨s1, s2⟩ := sideA (by have := hk.1.1; rw [ear]; omega)
          have hdn : del R r = del R m := by rw [← dl m]; congr 1; omega
          have hv : v R (r + 1) = v R (m + 1) := by rw [← la.2.2.2.1]; congr 1; omega
          right; refine ⟨m, rfl, hk, by rw [← lt' m, show m + j * R.N = r by omega, s2, h.tau_chain k1 s1]; exact (h.tau_chain r1 r4).symm, fun s0 hd => ?_⟩
          refine h.far_right hj hd ?_
          rw [show m + 1 + j * R.N = r + 1 by omega]
          have ge : del R r = 2 → -(R.W c + (R.d c).dx) + 72 ≤ R.U (r + 1) := by
            intro h2'
            cases hcr : R.co r
            · rcases (g.2.1 hcr).1 with g | g
              · omega
              · exact ce.2 (by omega) (.inr g.1)
            · exact ce.2 (by have := g.2.2 hcr; omega) (.inl hcr)
          have : del R r = 1 ∨ del R r = 2 := by
            cases hcr : R.co r
            · have := (g.2.1 hcr).1; omega
            · have := g.2.2 hcr; omega
          rcases this with h5 | h5
          · omega
          · have := ge h5; omega
  | opp hg =>
    exfalso
    have := h.sq2 hg e
    have := h.far a q (by rw [hg, la.2.1]) hq
    have := hm.low; have := hray.low
    omega

end Langton.PropA
