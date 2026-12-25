import LangtonAnt.Highway
/-!
# A fast evaluator for the kernel

The board is one natural number: the square `(a, c)` is bit `(a + o) + W * (c + r)`, where `W` is the
width of the window and `(o, r)` its offset.  The heading is a pair of Booleans (`N = ff, E = ft,
S = tf, W = tt`).  `sim W n k` makes `n` steps and hands the result to `k`.  Every number that is
produced is used in the next step, so the kernel never builds long unevaluated terms.
The window is tested once every 32 steps (`loop`), not at every step.
-/
set_option maxRecDepth 100000
namespace Langton

def hx (d1 d0 : Bool) : Int := bif d0 then (bif d1 then -1 else 1) else 0
def hy (d1 d0 : Bool) : Int := bif d0 then 0 else (bif d1 then -1 else 1)

/-- colour of the square `(i, j)` (window coordinates) -/
def cell (W N : Nat) (i j : Int) : Bool :=
  decide (0 ≤ i ∧ i < W ∧ 0 ≤ j) && N.testBit (i.toNat + W * j.toNat)

/-- `N, p` and the heading describe the state `s`; the ant is at least `m` squares away from the
left, right and lower edge of the window. -/
structure Rel (W : Nat) (o r : Int) (m : Nat) (d1 d0 : Bool) (N p : Nat) (s : State) : Prop where
  b : ∀ a c, s.black a c = cell W N (a + o) (c + r)
  p : (p : Int) = (s.x + o) + W * (s.y + r)
  dx : s.dx = hx d1 d0
  dy : s.dy = hy d1 d0
  l : m ≤ s.x + o
  u : s.x + o + m < W
  d : m ≤ s.y + r

theorem Rel.mono {W o r m m' d1 d0 N p s} (h : Rel W o r m d1 d0 N p s) (hm : m' ≤ m) :
    Rel W o r m' d1 d0 N p s := by
  obtain ⟨b, p, dx, dy, l, u, d⟩ := h
  exact ⟨b, p, dx, dy, by omega, by omega, by omega⟩

abbrev K := Bool → Bool → Nat → Nat → Bool

theorem cell_inj {W : Nat} {i j i' j' : Int} (h : 0 ≤ i ∧ i < W ∧ 0 ≤ j) (h' : 0 ≤ i' ∧ i' < W ∧ 0 ≤ j')
    (e : i.toNat + W * j.toNat = i'.toNat + W * j'.toNat) : i = i' ∧ j = j' := by
  have h1 : (i.toNat + W * j.toNat) % W = i.toNat := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : (i'.toNat + W * j'.toNat) % W = i'.toNat := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : i.toNat = i'.toNat := by rw [← h1, ← h2, e]
  have h4 : W * j.toNat = W * j'.toNat := by omega
  have h5 := Nat.eq_of_mul_eq_mul_left (by omega) h4
  omega

theorem Rel.pos {W o r m d1 d0 N p s} (h : Rel W o r m d1 d0 N p s) :
    0 ≤ s.x + o ∧ s.x + o < W ∧ 0 ≤ s.y + r ∧ p = (s.x + o).toNat + W * (s.y + r).toNat := by
  obtain ⟨_, p, _, _, l, u, d⟩ := h
  refine ⟨by omega, by omega, by omega, ?_⟩
  have e : ((W * (s.y + r).toNat : Nat) : Int) = W * (s.y + r) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]
  omega

theorem land_one (N p : Nat) : Nat.land 1 (Nat.shiftRight N p) = (N.testBit p).toNat := by
  show 1 &&& (N >>> p) = _
  rw [Nat.one_and_eq_mod_two, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ p) with h | h <;> simp [h]

theorem Rel.read {W o r m d1 d0 N p s} (h : Rel W o r m d1 d0 N p s) : s.black s.x s.y = N.testBit p := by
  obtain ⟨h1, h2, h3, hp⟩ := h.pos
  rw [h.b, cell, hp]; simp [h1, h2, h3]

/-- one step, in terms of the packed data -/
theorem Rel.step {W o r m d1 d0 N p s} (h : Rel W o r (m + 1) d1 d0 N p s) {e1 e0 : Bool} {p' : Nat}
    (hd : hx e1 e0 = (if N.testBit p then -hy d1 d0 else hy d1 d0) ∧ hy e1 e0 = (if N.testBit p then hx d1 d0 else -hx d1 d0))
    (hp' : (p' : Int) = p + hx e1 e0 + W * hy e1 e0) (hb : -1 ≤ hx e1 e0 ∧ hx e1 e0 ≤ 1 ∧ -1 ≤ hy e1 e0 ∧ hy e1 e0 ≤ 1) :
    Rel W o r m e1 e0 (Nat.xor N (Nat.shiftLeft 1 p)) p' (step s) := by
  obtain ⟨h1, h2, h3, hp⟩ := h.pos
  have hr := h.read
  have sx : (Langton.step s).x = s.x + hx e1 e0 := by simp only [Langton.step, hr, h.dx, h.dy, hd.1]
  have sy : (Langton.step s).y = s.y + hy e1 e0 := by simp only [Langton.step, hr, h.dx, h.dy, hd.2]
  have hl := h.l; have hu := h.u; have hdn := h.d; have hpp := h.p
  refine ⟨fun a c => ?_, ?_, ?_, ?_, by omega, by omega, by omega⟩
  · rw [step_black, h.b, cell, cell]
    show _ = (_ && (N ^^^ (1 <<< p)).testBit _)
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hw : 0 ≤ a + o ∧ a + o < W ∧ 0 ≤ c + r
    · by_cases hz : a = s.x ∧ c = s.y
      · obtain ⟨rfl, rfl⟩ := hz
        simp [hp, h1, h2, h3]
      · have : ¬ p = (a + o).toNat + W * (c + r).toNat := by
          intro he; rw [hp] at he
          have := cell_inj ⟨h1, h2, h3⟩ hw he
          exact hz (by omega)
        simp [hz, this]
    · have hz : ¬ (a = s.x ∧ c = s.y) := by omega
      simp [hz, hw]
  · have e : (W : Int) * ((s.y + r) + hy e1 e0) = W * (s.y + r) + W * hy e1 e0 := Int.mul_add ..
    rw [sx, sy, hp', hpp, show s.y + hy e1 e0 + r = (s.y + r) + hy e1 e0 by omega, e]; omega
  · simp only [Langton.step, hr, h.dx, h.dy, hd.1]
  · simp only [Langton.step, hr, h.dx, h.dy, hd.2]

noncomputable def sN (_ : Nat) (ih : K) (N p : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (ih false true (Nat.xor N (Nat.shiftLeft 1 p)) (Nat.add p 1))
    (fun _ _ => ih true true (Nat.xor N (Nat.shiftLeft 1 p)) (Nat.sub p 1)) (Nat.land 1 (Nat.shiftRight N p))
noncomputable def sE (W : Nat) (ih : K) (N p : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (ih true false (Nat.xor N (Nat.shiftLeft 1 p)) (Nat.sub p W))
    (fun _ _ => ih false false (Nat.xor N (Nat.shiftLeft 1 p)) (Nat.add p W)) (Nat.land 1 (Nat.shiftRight N p))
noncomputable def sS (_ : Nat) (ih : K) (N p : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (ih true true (Nat.xor N (Nat.shiftLeft 1 p)) (Nat.sub p 1))
    (fun _ _ => ih false true (Nat.xor N (Nat.shiftLeft 1 p)) (Nat.add p 1)) (Nat.land 1 (Nat.shiftRight N p))
noncomputable def sW (W : Nat) (ih : K) (N p : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (ih false false (Nat.xor N (Nat.shiftLeft 1 p)) (Nat.add p W))
    (fun _ _ => ih true false (Nat.xor N (Nat.shiftLeft 1 p)) (Nat.sub p W)) (Nat.land 1 (Nat.shiftRight N p))

abbrev Stp := Nat → K → Nat → Nat → Bool
noncomputable def sel (d1 d0 : Bool) : Stp :=
  Bool.rec (motive := fun _ => Stp) (Bool.rec (motive := fun _ => Stp) sN sE d0)
    (Bool.rec (motive := fun _ => Stp) sS sW d0) d1

noncomputable def sim (W n : Nat) (k : K) : K :=
  Nat.rec (motive := fun _ => K) k (fun _ ih d1 d0 => sel d1 d0 W ih) n

theorem sim_succ (W n k d1 d0 N p) : sim W (n + 1) k d1 d0 N p = sel d1 d0 W (sim W n k) N p := rfl

theorem sel_spec {W o r m d1 d0 N p s ih} (h : Rel W o r (m + 1) d1 d0 N p s) (hk : sel d1 d0 W ih N p = true) :
    ∃ e1 e0 N' p', Rel W o r m e1 e0 N' p' (step s) ∧ ih e1 e0 N' p' = true := by
  obtain ⟨h1, h2, h3, hp⟩ := h.pos
  have hl := h.l; have hd := h.d
  have hW : 0 < W := by omega
  have hrow : W ≤ W * (s.y + r).toNat := Nat.le_mul_of_pos_right _ (by omega)
  have hpW : W ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  cases d1 <;> cases d0 <;> simp only [sel, sN, sE, sS, sW, land_one] at hk <;> cases hb : N.testBit p <;>
    simp only [hb, Bool.toNat_false, Bool.toNat_true] at hk <;>
    refine ⟨_, _, _, _, Rel.step h ?_ ?_ ?_, hk⟩ <;>
    simp [hb, hx, hy] <;> first | omega | (rw [show ∀ a b, Nat.sub a b = a - b from fun _ _ => rfl]; omega) | skip

theorem sim_spec {W o r k} (n : Nat) : ∀ {m d1 d0 N p s}, Rel W o r (m + n) d1 d0 N p s → sim W n k d1 d0 N p = true →
    ∃ e1 e0 N' p', Rel W o r m e1 e0 N' p' (run n s) ∧ k e1 e0 N' p' = true := by
  induction n with
  | zero => intro m d1 d0 N p s h hk; exact ⟨_, _, _, _, h, hk⟩
  | succ n ih =>
    intro m d1 d0 N p s h hk
    rw [sim_succ] at hk
    obtain ⟨_, _, _, _, h', hk'⟩ := sel_spec (m := m + n) h hk
    exact ih h' hk'

/-- is the ant at least 32 squares away from the left, right and lower edge? -/
def safe (W p : Nat) : Bool :=
  Nat.ble (Nat.mul W 32) p && (Nat.ble 32 (Nat.mod p W) && Nat.ble (Nat.add (Nat.mod p W) 33) W)

theorem Rel.safe {W o r m d1 d0 N p s} (h : Rel W o r m d1 d0 N p s) (hs : safe W p = true) :
    Rel W o r 32 d1 d0 N p s := by
  obtain ⟨h1, h2, h3, hp⟩ := h.pos
  simp only [Langton.safe, Bool.and_eq_true, Nat.ble_eq] at hs
  have hm : Nat.mod p W = (s.x + o).toNat := by
    show p % W = _
    rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hm] at hs
  obtain ⟨s1, s2, s3⟩ := hs
  have s1 : W * 32 ≤ p := s1
  have s3 : (s.x + o).toNat + 33 ≤ W := s3
  have : 32 ≤ (s.y + r).toNat := by
    apply Nat.le_of_not_lt; intro hlt
    have : W * ((s.y + r).toNat + 1) ≤ W * 32 := Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_add] at this; omega
  exact ⟨h.b, h.p, h.dx, h.dy, by omega, by omega, by omega⟩

/-- `32 * n` steps, with a test of the window before every 32 -/
noncomputable def loop (W n : Nat) (k : K) : K :=
  Nat.rec (motive := fun _ => K) k (fun _ ih d1 d0 N p => cond (safe W p) (sim W 32 ih d1 d0 N p) false) n

theorem loop_spec {W o r k} (n : Nat) : ∀ {d1 d0 N p s}, Rel W o r 0 d1 d0 N p s → loop W n k d1 d0 N p = true →
    ∃ e1 e0 N' p', Rel W o r 0 e1 e0 N' p' (run (32 * n) s) ∧ k e1 e0 N' p' = true := by
  induction n with
  | zero => intro d1 d0 N p s h hk; exact ⟨_, _, _, _, h, hk⟩
  | succ n ih =>
    intro d1 d0 N p s h hk
    have hk : cond (Langton.safe W p) (sim W 32 (loop W n k) d1 d0 N p) false = true := hk
    cases hs : Langton.safe W p
    · rw [hs] at hk; cases hk
    · rw [hs] at hk
      obtain ⟨_, _, _, _, h', hk'⟩ := sim_spec 32 (m := 0) (h.safe hs) hk
      have := ih h' hk'
      rwa [← run_add, show 32 + 32 * n = 32 * (n + 1) by omega] at this

/-! ## The final test: is the pose `Ready`? -/

def HW.small (h : HW) : Bool :=
  decide (((h.sy = 1 ∨ h.sy = -1) ∧ (h.tau = 1 ∨ h.tau = -1)) ∧ h.a ≤ h.b ∧ 0 ≤ h.y1 ∧ -31 ≤ h.a ∧ h.b ≤ 31)
    && ((h.low.all fun q => decide (-31 ≤ q.1 ∧ q.1 ≤ 31 ∧ -31 ≤ q.2 ∧ q.2 ≤ 31))
    && (h.low.map fun q => ((q.1 + 32).toNat, (q.2 + 32).toNat, (h.Q.contains q).toNat)) == h.lowN)

/-- row `j` of the band is white -/
def rowok (h : HW) (W N p j : Nat) : Bool :=
  (fun y : Int => (fun r lo : Int =>
      decide (r < 0) || Nat.beq (Nat.mod (Nat.shiftRight N (Nat.add (Nat.mul W r.toNat) lo.toNat))
        (Nat.pow 2 (Nat.sub (lo + (h.b - h.a + 1)).toNat lo.toNat))) 0)
    ((Nat.div p W : Nat) + y) ((Nat.mod p W : Nat) + h.tau * y + h.a)) (h.sy * (h.y1 + j))

/-- the same test with natural numbers only; `up` is `sy = 1`, `rgt` is `tau * sy = 1`, `base = px + W + a` -/
def rowF (up rgt : Bool) (W N py base len t : Nat) : Bool :=
  cond (up || Nat.ble t py)
    ((fun lo => Nat.beq (Nat.mod (Nat.shiftRight N (Nat.add (Nat.mul W (cond up (Nat.add py t) (Nat.sub py t))) (Nat.sub lo W)))
      (Nat.pow 2 (Nat.sub (Nat.add lo len) (Nat.add lo (Nat.sub W lo))))) 0) (cond rgt (Nat.add base t) (Nat.sub base t)))
    true

theorem rowok_of_rowF {h : HW} {W N p j : Nat} (ht : (h.sy = 1 ∨ h.sy = -1) ∧ (h.tau = 1 ∨ h.tau = -1)) (hab : h.a ≤ h.b)
    (hy : 0 ≤ h.y1) (hb : 0 ≤ (Nat.mod p W : Nat) + (W : Int) + h.a) (hw : h.b - h.a + 1 ≤ W)
    (hr : rowF (decide (h.sy = 1)) (decide (h.tau * h.sy = 1)) W N (Nat.div p W) ((Nat.mod p W : Nat) + (W : Int) + h.a).toNat
      (h.b - h.a + 1).toNat (Nat.add h.y1.toNat j) = true) : rowok h W N p j = true := by
  generalize ht' : Nat.add h.y1.toNat j = t at hr
  have ht' : h.y1.toNat + j = t := ht'
  have htI : (h.y1 + j : Int) = t := by omega
  simp only [rowok, htI]
  generalize Nat.div p W = py at *
  generalize Nat.mod p W = px at *
  have hr' : ∀ (r lo : Int), r = py + h.sy * t → lo = px + h.tau * (h.sy * t) + h.a → ¬ r < 0 →
      Nat.beq (Nat.mod (Nat.shiftRight N (Nat.add (Nat.mul W r.toNat) lo.toNat))
        (Nat.pow 2 (Nat.sub (lo + (h.b - h.a + 1)).toNat lo.toNat))) 0 = true := by
    intro r lo hr0 hlo hneg
    simp only [rowF] at hr
    have h1 : (decide (h.sy = 1) || Nat.ble t py) = true := by
      rcases ht.1 with e | e <;> rw [e] at hr0 ⊢ <;> simp; omega
    rw [h1, cond_true] at hr
    generalize hlo' : (bif decide (h.tau * h.sy = 1) then (((px : Int) + W + h.a).toNat).add t else (((px : Int) + W + h.a).toNat).sub t) = lo' at hr
    have e1 : (bif decide (h.sy = 1) then py.add t else py.sub t) = r.toNat := by
      have a1 : py.add t = py + t := rfl
      have a2 : py.sub t = py - t := rfl
      rw [a1, a2]
      rcases ht.1 with e | e <;> rw [e] at hr0 ⊢ <;> simp <;> omega
    have a1 : ∀ x : Nat, x.add t = x + t := fun _ => rfl
    have a2 : ∀ x : Nat, x.sub t = x - t := fun _ => rfl
    rw [a1, a2] at hlo'
    have e2 : lo'.sub W = lo.toNat ∧ (lo'.add (h.b - h.a + 1).toNat).sub (lo'.add (W.sub lo'))
        = (lo + (h.b - h.a + 1)).toNat - lo.toNat := by
      have b1 : lo'.sub W = lo' - W := rfl
      have b2 : (lo'.add (h.b - h.a + 1).toNat).sub (lo'.add (W.sub lo')) = (lo' + (h.b - h.a + 1).toNat) - (lo' + (W - lo')) := rfl
      rw [b1, b2]
      rcases ht.1 with e | e <;> rcases ht.2 with f | f <;> rw [e, f] at hlo hlo' <;> simp at hlo' <;> omega
    rw [e1, e2.1, e2.2] at hr
    exact hr
  by_cases hneg : (py : Int) + h.sy * t < 0
  · simp [hneg]
  · rw [hr' _ _ rfl rfl hneg]; simp

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

theorem allBelow_spec {f : Nat → Bool} : ∀ {n}, allBelow n f = true → ∀ i, i < n → f i = true
  | n + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases e : i = n
    · subst e; exact h.1
    · exact allBelow_spec h.2 i (by omega)

def readyChk (h : HW) (W : Nat) : K := fun d1 d0 N p =>
  !d1 && (!d0 && (safe W p
    && (h.lowN.all (fun q => Nat.beq (Nat.land 1 (Nat.shiftRight N (Nat.sub (Nat.add (Nat.add p q.1) (Nat.mul W q.2.1)) (Nat.add 32 (Nat.mul W 32))))) q.2.2)
    && (Nat.beq (Nat.shiftRight N (Nat.mul W W)) 0 && (Nat.ble (Nat.div p W) W && allBelow (Nat.succ W)
        (fun j => rowF (decide (h.sy = 1)) (decide (h.tau * h.sy = 1)) W N (Nat.div p W) ((Nat.mod p W : Nat) + (W : Int) + h.a).toNat
          (h.b - h.a + 1).toNat (Nat.add h.y1.toNat j)))))))

theorem readyChk_spec {h : HW} (hk : h.check = true) (hs : h.small = true) {W o r d1 d0 N p s}
    (hr : Rel W o r 0 d1 d0 N p s) (hc : readyChk h W d1 d0 N p = true) : Ready h s := by
  simp only [readyChk, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨rfl, rfl, hsafe, hlow, hzero, hpW, hrow⟩ := hc
  have hr := hr.safe hsafe
  obtain ⟨p1, p2, p3, hp⟩ := hr.pos
  have hl := hr.l; have hu := hr.u; have hd := hr.d; have hpI := hr.p
  have hW : 0 < W := by omega
  simp only [HW.small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨hsy, htau⟩, hab, hy1, ha31, hb31⟩, hsm, hlN⟩ := hs
  refine ⟨by simp [HW.base, startOf], by simp [HW.base, startOf], hr.dx, hr.dy, fun a c hU => ?_⟩
  show _ = h.Q.contains (a, c)
  have hdiv : Nat.div p W = (s.y + r).toNat := by
    show p / W = _
    rw [hp, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega)]; omega
  have hmod : Nat.mod p W = (s.x + o).toNat := by
    show p % W = _
    rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hr.b]
  rcases (inferInstance : Decidable ((a, c) ∈ h.low)) with hn | hm
  · rcases hU with hU | hU
    · -- the band
      have hq : ¬ (a, c) ∈ h.Q := by
        intro hq
        have hk2 := hk
        simp only [HW.check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hk2
        obtain ⟨⟨⟨⟨⟨_, h3⟩, _⟩, _⟩, h6⟩, _⟩ := hk2.1
        exact hn (h3 _ (h6 _ hq).1)
      have : h.Q.contains (a, c) = false := by
        rw [Bool.eq_false_iff]; simpa [List.contains_iff_mem] using hq
      rw [this, cell]
      by_cases hw : 0 ≤ a + s.x + o ∧ a + s.x + o < W ∧ 0 ≤ c + s.y + r
      · rw [Bool.and_eq_false_iff]; right
        generalize hj : (h.sy * c - h.y1).toNat = j
        have hc : h.sy * (h.y1 + j) = c := by
          have : h.y1 + (j : Int) = h.sy * c := by omega
          rw [this]; rcases hsy with e | e <;> rw [e] <;> omega
        by_cases hJ : j < Nat.succ W
        · have h1 := rowok_of_rowF ⟨hsy, htau⟩ hab hy1 (by omega) (by omega) (allBelow_spec hrow j hJ)
          simp only [rowok, hc, hdiv, hmod, Bool.or_eq_true, decide_eq_true_eq] at h1
          have e1 : (((s.y + r).toNat : Nat) : Int) = s.y + r := by omega
          have e2 : (((s.x + o).toNat : Nat) : Int) = s.x + o := by omega
          rw [e1, e2] at h1
          rcases h1 with h1 | h1
          · omega
          · have h1 := Nat.eq_of_beq_eq_true h1
            generalize hlo : s.x + o + h.tau * c + h.a = lo at h1
            have h1 : (N >>> (W * (s.y + r + c).toNat + lo.toNat)) % 2 ^ ((lo + (h.b - h.a + 1)).toNat - lo.toNat) = 0 := h1
            have hi : (a + s.x + o).toNat - lo.toNat < (lo + (h.b - h.a + 1)).toNat - lo.toNat := by omega
            have h2 := congrArg (fun M => M.testBit ((a + s.x + o).toNat - lo.toNat)) h1
            simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit, hi, decide_true, Bool.true_and] at h2
            rw [← h2]; congr 1
            have : (c + s.y + r).toNat = (s.y + r + c).toNat := by omega
            rw [this]; omega
        · -- above the highest or below the lowest row
          rw [hdiv] at hpW
          have hpW := Nat.le_of_ble_eq_true hpW
          have hcc : W ≤ (c + s.y + r).toNat := by
            have hc2 : c = h.y1 + j ∨ c = -(h.y1 + j) := by
              rcases hsy with e | e <;> rw [e] at hc <;> omega
            omega
          have h3 : W * W ≤ W * (c + s.y + r).toNat := Nat.mul_le_mul_left _ hcc
          have hz : N >>> (W * W) = 0 := Nat.eq_of_beq_eq_true hzero
          have h4 := congrArg (fun M => M.testBit ((a + s.x + o).toNat + W * (c + s.y + r).toNat - W * W)) hz
          simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at h4
          rwa [show W * W + ((a + s.x + o).toNat + W * (c + s.y + r).toNat - W * W)
            = (a + s.x + o).toNat + W * (c + s.y + r).toNat by omega] at h4
      · simp [hw]
    · exact (hn hU).elim
  · -- the finite part
    have hm' : ((a + 32).toNat, (c + 32).toNat, (h.Q.contains (a, c)).toNat) ∈ h.lowN := by
      rw [← hlN]; exact List.mem_map.2 ⟨_, hm, rfl⟩
    have h1 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 hlow _ hm')
    have h2 := hsm _ hm
    simp only at h1 h2
    have e : Nat.sub (Nat.add (Nat.add p (a + 32).toNat) (Nat.mul W (c + 32).toNat)) (Nat.add 32 (Nat.mul W 32)) = (a + s.x + o).toNat + W * (c + s.y + r).toNat := by
      have e1 : (W : Int) * (c + (s.y + r)) = W * c + W * (s.y + r) := Int.mul_add ..
      have e2 : ((W * (c + s.y + r).toNat : Nat) : Int) = W * (c + (s.y + r)) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]; congr 1; omega
      have e3 : ((W * (c + 32).toNat : Nat) : Int) = W * c + W * 32 := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.mul_add]
      show p + (a + 32).toNat + W * (c + 32).toNat - (32 + W * 32) = _
      omega
    rw [land_one, e] at h1
    have hw : 0 ≤ a + s.x + o ∧ a + s.x + o < W ∧ 0 ≤ c + s.y + r := by omega
    rw [cell, decide_eq_true hw, Bool.true_and]
    revert h1
    cases N.testBit _ <;> cases h.Q.contains (a, c) <;> simp

theorem hw0_small : hw0.small = true := by decide +kernel
theorem hw1_small : hw1.small = true := by decide +kernel
theorem hw2_small : hw2.small = true := by decide +kernel
theorem hw3_small : hw3.small = true := by decide +kernel

/-- the four descriptions -/
def hws : Nat → HW
  | 0 => hw0
  | 1 => hw1
  | 2 => hw2
  | _ + 3 => hw3

/-- `32 n + e` steps (`e ≤ 32`) and then the test for the highway of direction `i` -/
noncomputable def goes (i W n e : Nat) : K :=
  loop W n (fun d1 d0 N p => cond (safe W p) (sim W e (readyChk (hws i) W) d1 d0 N p) false)

theorem goes_ready {i W n e : Nat} (he : e ≤ 32) {o r d1 d0 N p s} (hr : Rel W o r 0 d1 d0 N p s)
    (h : goes i W n e d1 d0 N p = true) : (hws i).check = true ∧ Ready (hws i) (run (32 * n + e) s) := by
  obtain ⟨_, _, _, p1, h1, h2⟩ := loop_spec n hr h
  cases hs : safe W p1
  · rw [hs] at h2; cases h2
  · rw [hs] at h2
    obtain ⟨_, _, _, _, h3, h4⟩ := sim_spec e (m := 0) (by rw [Nat.zero_add]; exact (h1.safe hs).mono he) h2
    rw [← run_add] at h3
    have hok : (hws i).check = true ∧ (hws i).small = true :=
      match i with
      | 0 => ⟨hw0_ok, hw0_small⟩
      | 1 => ⟨hw1_ok, hw1_small⟩
      | 2 => ⟨hw2_ok, hw2_small⟩
      | _ + 3 => ⟨hw3_ok, hw3_small⟩
    exact ⟨hok.1, readyChk_spec hok.1 hok.2 h3 h4⟩

theorem goes_highway {i W n e : Nat} (he : e ≤ 32) {o r d1 d0 N p s} (hr : Rel W o r 0 d1 d0 N p s)
    (h : goes i W n e d1 d0 N p = true) : Highway s :=
  have h := goes_ready he hr h
  highway_run (h.2.highway h.1)

/-! ## Initial data -/

/-- the packed board of a list of squares -/
def packL (W : Nat) (o r : Int) : List (Int × Int) → Nat
  | [] => 0
  | z :: l => Nat.lor (packL W o r l) (Nat.shiftLeft 1 ((z.1 + o).toNat + W * (z.2 + r).toNat))

theorem packL_spec {W : Nat} {o r : Int} (l : List (Int × Int))
    (h : l.all (fun z => decide (0 ≤ z.1 + o ∧ z.1 + o < W ∧ 0 ≤ z.2 + r)) = true) (a c : Int) :
    l.contains (a, c) = cell W (packL W o r l) (a + o) (c + r) := by
  induction l with
  | nil => simp [packL, cell]
  | cons z l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.contains_cons, ih h.2, packL, cell, cell]
    show _ = (_ && ((packL W o r l) ||| (1 <<< _)).testBit _)
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hw : 0 ≤ a + o ∧ a + o < W ∧ 0 ≤ c + r
    · by_cases he : (a, c) = z
      · subst he; simp [hw]
      · have : ¬ (z.1 + o).toNat + W * (z.2 + r).toNat = (a + o).toNat + W * (c + r).toNat := by
          intro h'
          have := cell_inj h.1 hw h'
          apply he; ext <;> simp only <;> omega
        have he' : ((a, c) == z) = false := by simpa using he
        rw [he']; simp [this]
    · have he' : ((a, c) == z) = false := by
        rw [beq_eq_false_iff_ne]; intro he; subst he; exact hw h.1
      rw [he']; simp [hw]

/-- everything one has to compute to relate `startOf l` to packed data -/
def startChk (W : Nat) (o r : Int) (l : List (Int × Int)) (N p : Nat) : Bool :=
  Nat.beq (packL W o r l) N && (l.all (fun z => decide (0 ≤ z.1 + o ∧ z.1 + o < W ∧ 0 ≤ z.2 + r))
    && decide ((p : Int) = o + W * r ∧ 0 ≤ o ∧ o < W ∧ 0 ≤ r))

theorem startChk_spec {W o r l N p} (h : startChk W o r l N p = true) :
    Rel W o r 0 false false N p (startOf l) := by
  simp only [startChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  refine ⟨fun a c => ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · rw [← h1]; exact packL_spec l h2 a c
  all_goals simp only [startOf]
  · rw [Int.zero_add, Int.zero_add]; exact h3.1
  all_goals omega

/-- the empty board: `hwy` is the word of the highway that everybody knows -/
theorem empty_highway : Highway (startOf []) :=
  goes_highway (W := 256) (o := 128) (r := 64) (N := 0) (p := 16512) (i := 0) (n := 312) (e := 28) (by decide)
    (startChk_spec (by decide +kernel)) (by decide +kernel)

end Langton
