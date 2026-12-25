import LangtonAnt.Design.Run
/-! # Designs: from one lap to all laps -/
set_option maxRecDepth 100000
namespace Langton.Design

/-! ### The spiral of a ring that goes on for ever -/

theorem Rg.Ok.origin_eq {R : Rg} (h : R.Ok) {s : State} (h0 : R.Inv 0 (R.b 0 - 3) s) (p : Nat) :
    let e := (R.d (p + 1)).p.ent (R.f (p + 1))
    origin s (R.tm p + (32 * (R.B p - 3) + e)) e = R.sq (p + 1) 0 0 ∧ dirAt s (R.tm p + (32 * (R.B p - 3) + e)) e = R.g (p + 1) := by
  intro e
  have hI := h.all h0 p
  have hb := h.hb p
  have hB : (R.B p : Int) = R.b p := by unfold Rg.B; omega
  obtain ⟨w1, w2, _⟩ := table_facts _ ((pds_num _ (h.hd (p + 1))).1) (R.f (p + 1))
  have ht := h.all_turns h0 p
  have hs : R.stage p = [] ++ ((wall 0 (32 * (R.B p - 3)) ++ V.take e) ++
      ((R.d (p + 1)).p.core (R.f (p + 1)) ++ V.drop ((R.d (p + 1)).p.ext (R.f (p + 1))) ++ vs 3)) := by
    unfold Rg.stage; rw [w1, vs_wall]; simp only [List.append_assoc, List.nil_append]; rfl
  rw [hs] at ht
  have h1 := turns_mid ht
  rw [List.length_append, wall_length, List.length_nil, Nat.add_zero] at h1
  have hte : (V.take e).length = e := by rw [List.length_take]; have : V.length = 32 := rfl; omega
  rw [hte] at h1
  have h2 := pose_run s (R.tm p) (32 * (R.B p - 3) + e)
  rw [h1, walk_wall, hI.ps, hI.hd, sq_add, show -4 * (R.b p - 3) + 4 * ((R.B p - 3 : Nat) : Int) = 0 by omega] at h2
  have h3 := walk_before (V.take e) (pos (run (R.tm p + (32 * (R.B p - 3) + e)) s)) (hdg (run (R.tm p + (32 * (R.B p - 3) + e)) s))
  exact walk_inj (h3.trans h2)

theorem Rg.Ok.spiral {R : Rg} (h : R.Ok) {s : State} (h0 : R.Inv 0 (R.b 0 - 3) s) {P : List Part} (hN : P.length = R.N)
    (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (c : Nat) (hd : ∀ n, nth P n = (R.d (n + c + 1)).p) : Spiral s P := by
  refine ⟨hP, h4, fun n => R.tm (n + c) + (32 * (R.B (n + c) - 3) + (R.d (n + c + 1)).p.ent (R.f (n + c + 1))),
    fun n => 32 * (R.B (n + c + 1) + 1) + (R.d (n + c + 2)).p.ent (R.f (n + c + 2)) - (R.d (n + c + 1)).p.ext (R.f (n + c + 1)),
    fun n => R.f (n + c + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have := (h.all_word h0 (n + c)).2.1
    rw [hd n, show n + 1 + c = n + c + 1 by omega]; exact this
  · intro n
    have := (h.all_word h0 (n + c)).1
    rw [hd n]; exact this
  · intro n
    have := (h.all_word h0 (n + c)).2.2
    have h2 := (table_facts _ ((pds_num _ (h.hd (n + c + 2))).1) (R.f (n + c + 2))).2.1
    show _ % 32 = _
    rw [hd n, hd (n + 1), show n + 1 + c + 1 = n + c + 2 by omega, this]
    omega
  · intro n
    show R.f (n + P.length + c + 1) = _
    rw [hN, show n + R.N + c + 1 = n + c + 1 + R.N by omega, h.alt]
  · intro n
    rw [hN]
    have h1 := h.origin_eq h0 (n + c)
    have h2 := h.origin_eq h0 (n + R.N + c)
    have e : n + R.N + c + 1 = n + c + 1 + R.N := by omega
    simp only [e, h.per, h.alt] at h2 ⊢
    rw [hd n, h1.1, h1.2, h2.1, sq_add, Int.zero_add, h.sq_lap (n + c + 1) 2]
    show R.sq _ 0 0 = R.sq _ (2 - 2) ((R.d (n + c + 1)).p.sh (R.f (n + c + 1)) - (R.d (n + c + 1)).p.sh (R.f (n + c + 1)))
    rw [Int.sub_self, Int.sub_self]

/-! ### Places of the parts -/

/-- Start and heading of the word of part `n`, when the first word starts at `(0, 0)` with heading `(1, 0)`, part `n` uses
its word `f n`, and `b n` copies of the wall `V` stand between the words of the parts `n` and `n + 1`. -/
def place (P : List Part) (f : Nat → Bool) (b : Nat → Int) : Nat → Pt × Pt
  | 0 => (⟨0, 0⟩, ⟨1, 0⟩)
  | n + 1 =>
    let o := (place P f b n).1
    let h := (place P f b n).2
    let h' := h.mul (rotn ((nth P n).w (f n)))
    ((o.add (h.mul (disp ((nth P n).w (f n))))).add (h'.mul ⟨0, 4 * b n⟩), h')

theorem place_congr {P : List Part} {f f' : Nat → Bool} {b b' : Nat → Int} : ∀ n, (∀ i, i < n → f i = f' i ∧ b i = b' i) →
    place P f b n = place P f' b' n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := place_congr (P := P) n (fun i hi => h i (by omega))
    obtain ⟨h1, h2⟩ := h n (by omega)
    simp only [place, ih, h1, h2]

theorem unit_place (P f b) : ∀ n, Unit4 (place P f b n).2
  | 0 => .inl rfl
  | n + 1 => unit_mul (unit_place P f b n) (unit_rotn _)

/-- how far outwards the wall stands at the beginning of part `n` -/
def outw (P : List Part) (f : Nat → Bool) (b : Nat → Int) (n : Nat) : Int := ((place P f b n).2.conj.mul (place P f b n).1).x
def alongw (P : List Part) (f : Nat → Bool) (b : Nat → Int) (n : Nat) : Int := ((place P f b n).2.conj.mul (place P f b n).1).y

theorem place_eq (P f b n) : (place P f b n).1 = (place P f b n).2.mul ⟨outw P f b n, alongw P f b n⟩ := by
  have : (place P f b n).2.mul (place P f b n).2.conj = ⟨1, 0⟩ := by
    rcases unit_place P f b n with h | h | h | h <;> rw [h] <;> decide
  show _ = (place P f b n).2.mul ((place P f b n).2.conj.mul (place P f b n).1)
  rw [← mul_assoc', this]; apply Pt.ext' <;> simp [Pt.mul]

theorem outw_eq {P f b n} {v : Pt} (h : (place P f b n).1 = (place P f b n).2.mul v) : outw P f b n = v.x ∧ alongw P f b n = v.y := by
  rw [place_eq] at h
  have := mul_inj (unit_place P f b n) h
  exact ⟨congrArg Pt.x this, congrArg Pt.y this⟩

open Classical in
noncomputable def pdOf (p : Part) : PD := if h : ∃ d ∈ pds, d.p = p then h.choose else d_J

theorem pdOf_spec {p : Part} (hp : p ∈ table) : pdOf p ∈ pds ∧ (pdOf p).p = p := by
  have h := table_pds p hp
  unfold pdOf; rw [dif_pos h]; exact h.choose_spec

section
variable (P : List Part) (f0 : Nat → Bool) (b0 : Nat → Int)

noncomputable def dd (n : Nat) : PD := pdOf (nth P n)
/-- the words of all laps -/
def ff (n : Nat) : Bool := f0 (n % P.length) ^^ (n / P.length % 2 == 1)
/-- change of the wall behind part `n` in one lap, in squares -/
noncomputable def dl (n : Nat) : Int := (nth P (n + 1)).sh (ff P f0 (n + 1)) -
  (if (nth P n).corner then -2 else (nth P n).sh (ff P f0 n) + (dd P n).dy (!ff P f0 n) - (dd P n).dy (ff P f0 n))
noncomputable def bL : Nat → Nat → Int
  | 0, i => b0 i
  | l + 1, i => bL l i + dl P f0 (i + P.length * l) / 4
/-- the walls of all laps -/
noncomputable def bb (n : Nat) : Int := bL P f0 b0 (n / P.length) (n % P.length)

noncomputable def ring : Rg where
  N := P.length
  d := dd P
  f := ff P f0
  b := bb P f0 b0
  W := outw P (ff P f0) (bb P f0 b0)
  U := alongw P (ff P f0) (bb P f0 b0)
  g := fun n => (place P (ff P f0) (bb P f0 b0) n).2
end

/-! ### The ring is a good one -/

section
variable {P : List Part} {f0 : Nat → Bool} {b0 : Nat → Int}

theorem ff_lap (hN : 0 < P.length) (n : Nat) : ff P f0 (n + P.length) = !ff P f0 n := by
  unfold ff
  rw [Nat.add_mod_right, Nat.add_div_right _ hN]
  have : n / P.length % 2 = 0 ∨ n / P.length % 2 = 1 := by omega
  rcases this with h | h
  · rw [show (n / P.length).succ % 2 = 1 by omega, h]; cases f0 (n % P.length) <;> rfl
  · rw [show (n / P.length).succ % 2 = 0 by omega, h]; cases f0 (n % P.length) <;> rfl

theorem bb_lap (hN : 0 < P.length) (n : Nat) : bb P f0 b0 (n + P.length) = bb P f0 b0 n + dl P f0 n / 4 := by
  unfold bb
  rw [Nat.add_mod_right, Nat.add_div_right _ hN, bL, Nat.mod_add_div]

theorem ff_low {n : Nat} (h : n < P.length) : ff P f0 n = f0 n := by
  unfold ff; rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; simp
theorem bb_low {n : Nat} (h : n < P.length) : bb P f0 b0 n = b0 n := by
  unfold bb; rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; rfl

variable (hP : ∀ p ∈ P, p ∈ table)
include hP

theorem dd_spec (n : Nat) : dd P n ∈ pds ∧ (dd P n).p = nth P n := pdOf_spec (nth_mem hP n)

theorem dd_num (n : Nat) : -12 ≤ (dd P n).dx ∧ (dd P n).dx ≤ 0 ∧ (∀ f, 5 ≤ (dd P n).dy f ∧ (dd P n).dy f ≤ 18)
    ∧ (∀ f, (nth P n).sh f % 4 = 2 ∧ -2 ≤ (nth P n).sh f ∧ (nth P n).sh f ≤ 6)
    ∧ (∀ f, -2 ≤ (nth P n).sh f + (dd P n).dy (!f) - (dd P n).dy f ∧ (nth P n).sh f + (dd P n).dy (!f) - (dd P n).dy f ≤ 2
        ∧ ((nth P n).sh f + (dd P n).dy (!f) - (dd P n).dy f) % 4 = 2
        ∧ ((nth P n).corner = true → (nth P n).sh f + (dd P n).dy (!f) - (dd P n).dy f = 2))
    ∧ (∀ f, disp ((nth P n).w f) = ⟨(dd P n).dx, (dd P n).dy f⟩ ∧ rotn ((nth P n).w f) = if (nth P n).corner then ⟨0, 1⟩ else ⟨1, 0⟩) := by
  obtain ⟨h1, h2⟩ := dd_spec hP n
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := pds_num _ h1
  rw [h2] at a6 a7
  refine ⟨a2, a3, a4, a6, a7, fun f => ⟨?_, rotn_table (nth_mem hP n) f⟩⟩
  rw [← h2]; exact PD.disp_eq h1 f

theorem place_step (f b) (n : Nat) :
    (place P f b (n + 1)).2 = (if (nth P n).corner then (place P f b n).2.mul ⟨0, 1⟩ else (place P f b n).2) ∧
    ((nth P n).corner = false → outw P f b (n + 1) = outw P f b n + (dd P n).dx ∧ alongw P f b (n + 1) = alongw P f b n + (dd P n).dy (f n) + 4 * b n) ∧
    ((nth P n).corner = true → outw P f b (n + 1) = alongw P f b n + (dd P n).dy (f n) ∧ alongw P f b (n + 1) = -(outw P f b n + (dd P n).dx) + 4 * b n) := by
  obtain ⟨_, _, _, _, _, hw⟩ := dd_num hP n
  obtain ⟨hw1, hw2⟩ := hw (f n)
  have e1 : (place P f b (n + 1)).2 = (place P f b n).2.mul (rotn ((nth P n).w (f n))) := rfl
  have e2 : (place P f b (n + 1)).1 = ((place P f b n).1.add ((place P f b n).2.mul (disp ((nth P n).w (f n))))).add ((place P f b (n + 1)).2.mul ⟨0, 4 * b n⟩) := rfl
  rw [hw2] at e1
  have hg : (place P f b (n + 1)).2 = if (nth P n).corner then (place P f b n).2.mul ⟨0, 1⟩ else (place P f b n).2 := by
    rw [e1]; cases (nth P n).corner
    · simp [mul_one']
    · rfl
  refine ⟨hg, fun hc => ?_, fun hc => ?_⟩
  · rw [hc] at hg; simp only [Bool.false_eq_true, if_false] at hg
    have := outw_eq (P := P) (f := f) (b := b) (n := n + 1) (v := ⟨outw P f b n + (dd P n).dx, alongw P f b n + (dd P n).dy (f n) + 4 * b n⟩) (by
      rw [e2, hg, place_eq P f b n, hw1, ← mul_add', ← mul_add']; congr 1; apply Pt.ext' <;> simp only [Pt.add] <;> omega)
    exact this
  · rw [hc] at hg; simp only [if_true] at hg
    have := outw_eq (P := P) (f := f) (b := b) (n := n + 1) (v := ⟨alongw P f b n + (dd P n).dy (f n), -(outw P f b n + (dd P n).dx) + 4 * b n⟩) (by
      rw [e2, hg, place_eq P f b n, hw1, ← mul_add', mul_assoc', ← mul_add', mul_assoc']; congr 1
      apply Pt.ext' <;> simp only [Pt.add, Pt.mul] <;> omega)
    exact this

theorem ring_cn (n : Nat) : ∀ k, ((ring P f0 b0).cn n k : Int) = cc P n k
  | 0 => rfl
  | k + 1 => by
    have : (ring P f0 b0).co (n + k) = (nth P (n + k)).corner := by unfold Rg.co; rw [show (ring P f0 b0).d = dd P from rfl, (dd_spec hP _).2]
    rw [Rg.cn, this]
    have ih := ring_cn n k
    unfold cc at ih ⊢
    rw [sumN]
    cases (nth P (n + k)).corner <;> simp <;> omega

theorem place_turn (f b) (n : Nat) : ∀ k, ∃ c : Nat, (c : Int) = cc P n k ∧ (place P f b (n + k)).2 = (place P f b n).2.mul (ipow c)
  | 0 => ⟨0, rfl, (mul_one' _).symm⟩
  | k + 1 => by
    obtain ⟨c, h1, h2⟩ := place_turn f b n k
    have h3 := (place_step hP f b (n + k)).1
    unfold cc at h1 ⊢
    cases hc : (nth P (n + k)).corner
    · refine ⟨c, by simp [sumN, hc, h1], ?_⟩
      rw [← Nat.add_assoc, h3, hc]; simpa using h2
    · refine ⟨c + 1, by simp [sumN, hc, ← h1], ?_⟩
      rw [← Nat.add_assoc, h3, hc, if_pos rfl, h2, mul_assoc']; rfl

omit hP in
theorem cc_lap (h4 : nCorners P = 4) (n : Nat) : cc P n P.length = 4 := by
  unfold cc; rw [sumN_ring P (fun p => if p.corner then 1 else 0) n, lsum_corners, h4]; rfl

theorem dl_num (hN : 0 < P.length) (hO : Ordered P) (n : Nat) : dl P f0 n % 4 = 0 ∧ -4 ≤ dl P f0 n ∧ 0 ≤ dl P f0 n + dl P f0 (n + P.length) := by
  obtain ⟨_, _, _, a4, a5, _⟩ := dd_num hP n
  obtain ⟨_, _, _, b4, _, _⟩ := dd_num hP (n + 1)
  have e1 : ff P f0 (n + P.length) = !ff P f0 n := ff_lap hN n
  have e2 : ff P f0 (n + P.length + 1) = !ff P f0 (n + 1) := by rw [show n + P.length + 1 = n + 1 + P.length by omega]; exact ff_lap hN _
  have e3 : nth P (n + P.length + 1) = nth P (n + 1) := by rw [show n + P.length + 1 = n + 1 + P.length by omega]; exact nth_add_len _
  have e4 : dd P (n + P.length) = dd P n := by unfold dd; rw [nth_add_len]
  unfold dl
  rw [e1, e2, e3, e4, nth_add_len, Bool.not_not]
  have c1 := b4 (ff P f0 (n + 1)); have c2 := b4 (!ff P f0 (n + 1))
  have c3 := a4 (ff P f0 n); have c4 := a4 (!ff P f0 n)
  have c5 := a5 (ff P f0 n); have c6 := a5 (!ff P f0 n)
  rw [Bool.not_not] at c6
  have sp : ∀ (p : Part) (f : Bool), p.sh f % 4 = 2 → p.sh (!f) % 4 = 2 → 4 * p.speed = p.sh f + p.sh (!f) := by
    intro p f h1 h2
    unfold Part.speed
    cases f <;> simp only [Bool.not_true, Bool.not_false] at * <;> omega
  have d1 := sp _ _ c1.1 c2.1
  have d2 := sp _ _ c3.1 c4.1
  cases hc : (nth P n).corner
  · have := hO n hc
    simp only [Bool.false_eq_true, if_false]; omega
  · simp only [if_true]; omega

theorem bb_ge (hN : 0 < P.length) (hO : Ordered P) (hb : ∀ i, i < P.length → 9 ≤ b0 i) (n : Nat) : 8 ≤ bb P f0 b0 n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h1 : n < P.length
    · rw [bb_low h1]; have := hb n h1; omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + P.length := ⟨n - P.length, by omega⟩
      rw [bb_lap hN]
      by_cases h2 : m < P.length
      · rw [bb_low h2]; have := hb m h2; have := dl_num (f0 := f0) hP hN hO m; omega
      · obtain ⟨l, rfl⟩ : ∃ l, m = l + P.length := ⟨m - P.length, by omega⟩
        rw [bb_lap hN]
        have := ih l (by omega)
        have := dl_num (f0 := f0) hP hN hO l
        have := dl_num (f0 := f0) hP hN hO (l + P.length)
        omega

theorem ring_lap (hN : 0 < P.length) (hO : Ordered P) (h4 : nCorners P = 4) (hcl : (place P f0 b0 P.length).1 = ⟨2, (nth P 0).sh (f0 0)⟩) (n : Nat) :
    (place P (ff P f0) (bb P f0 b0) (n + P.length)).2 = (place P (ff P f0) (bb P f0 b0) n).2 ∧
    outw P (ff P f0) (bb P f0 b0) (n + P.length) = outw P (ff P f0) (bb P f0 b0) n + 2 ∧
    alongw P (ff P f0) (bb P f0 b0) (n + P.length) = alongw P (ff P f0) (bb P f0 b0) n + (nth P n).sh (ff P f0 n) := by
  have hh : ∀ n, (place P (ff P f0) (bb P f0 b0) (n + P.length)).2 = (place P (ff P f0) (bb P f0 b0) n).2 := by
    intro n
    obtain ⟨c, h1, h2⟩ := place_turn hP (ff P f0) (bb P f0 b0) n P.length
    rw [cc_lap h4] at h1
    obtain rfl : c = 4 := by omega
    rw [h2]; exact mul_one' _
  refine ⟨hh n, ?_⟩
  induction n with
  | zero =>
    have e : place P (ff P f0) (bb P f0 b0) P.length = place P f0 b0 P.length := place_congr _ fun i hi => ⟨ff_low hi, bb_low hi⟩
    have h1 := hh 0
    rw [Nat.zero_add] at h1 ⊢
    have h2 := outw_eq (P := P) (f := ff P f0) (b := bb P f0 b0) (n := P.length) (v := ⟨2, (nth P 0).sh (f0 0)⟩) (by
      rw [h1, e, hcl]; apply Pt.ext' <;> simp [Pt.mul, place])
    have h3 := outw_eq (P := P) (f := ff P f0) (b := bb P f0 b0) (n := 0) (v := ⟨0, 0⟩) (by rw [mul_zero']; rfl)
    rw [h2.1, h2.2, h3.1, h3.2, ff_low hN]; simp
  | succ n ih =>
    obtain ⟨_, a1, a2⟩ := place_step hP (ff P f0) (bb P f0 b0) n
    obtain ⟨_, b1, b2⟩ := place_step hP (ff P f0) (bb P f0 b0) (n + P.length)
    rw [show n + 1 + P.length = n + P.length + 1 by omega]
    have e4 : dd P (n + P.length) = dd P n := by unfold dd; rw [nth_add_len]
    rw [nth_add_len, e4, ff_lap hN, bb_lap hN] at b1 b2
    have hd := dl_num (f0 := f0) hP hN hO n
    have hd' : dl P f0 n = (nth P (n + 1)).sh (ff P f0 (n + 1)) -
      (if (nth P n).corner then -2 else (nth P n).sh (ff P f0 n) + (dd P n).dy (!ff P f0 n) - (dd P n).dy (ff P f0 n)) := rfl
    have a5 := (dd_num hP n).2.2.2.2.1 (ff P f0 n)
    cases hc : (nth P n).corner
    · have := a1 hc; have := b1 hc
      simp only [hc, Bool.false_eq_true, if_false] at hd'; omega
    · have := a2 hc; have := b2 hc
      simp only [hc, if_true] at hd'; have := a5.2.2.2 hc; omega

theorem ring_ok (hN : 0 < P.length) (h4 : nCorners P = 4) (hO : Ordered P) (hb : ∀ i, i < P.length → 9 ≤ b0 i)
    (hcl : (place P f0 b0 P.length).1 = ⟨2, (nth P 0).sh (f0 0)⟩)
    (hap : ∀ i j, i < P.length → j < P.length → (place P f0 b0 j).2 = (place P f0 b0 i).2.mul ⟨-1, 0⟩ → 24 < outw P f0 b0 i + outw P f0 b0 j) :
    (ring P f0 b0).Ok := by
  have hL := ring_lap (f0 := f0) (b0 := b0) hP hN hO h4 hcl
  have hco : ∀ n, (ring P f0 b0).co n = (nth P n).corner := fun n => by
    unfold Rg.co; rw [show (ring P f0 b0).d = dd P from rfl, (dd_spec hP _).2]
  have hlow : ∀ n, n < P.length → place P (ff P f0) (bb P f0 b0) n = place P f0 b0 n := fun n hn =>
    place_congr _ fun i hi => ⟨ff_low (by omega), bb_low (by omega)⟩
  refine ⟨fun n => (dd_spec hP n).1, fun n => ?_, ff_lap hN, bb_ge hP hN hO hb, unit_place _ _ _, fun n => ?_, fun n hc => ?_, fun n hc => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · show dd P (n + P.length) = dd P n
    unfold dd; rw [nth_add_len]
  · rw [hco]; exact (place_step hP _ _ n).1
  · rw [hco] at hc; exact (place_step hP _ _ n).2.1 hc
  · rw [hco] at hc; exact (place_step hP _ _ n).2.2 hc
  · have : (ring P f0 b0).sh n = (nth P n).sh (ff P f0 n) := by
      unfold Rg.sh; rw [show (ring P f0 b0).d = dd P from rfl, (dd_spec hP _).2]; rfl
    rw [this]; exact hL n
  · have := ring_cn (f0 := f0) (b0 := b0) hP n P.length
    rw [cc_lap h4] at this; exact Int.ofNat.inj this
  · intro n k _ hk
    have h1 := ring_cn (f0 := f0) (b0 := b0) hP n k
    rw [hk] at h1
    obtain ⟨c, h2, h3⟩ := place_turn hP (ff P f0) (bb P f0 b0) n k
    obtain rfl : c = 2 := by omega
    have key : ∀ l i, (place P (ff P f0) (bb P f0 b0) (i + P.length * l)).2 = (place P (ff P f0) (bb P f0 b0) i).2 ∧
        outw P (ff P f0) (bb P f0 b0) (i + P.length * l) = outw P (ff P f0) (bb P f0 b0) i + 2 * l := by
      intro l i
      induction l with
      | zero => simp
      | succ l ih =>
        have := hL (i + P.length * l)
        rw [show i + P.length * (l + 1) = i + P.length * l + P.length by rw [Nat.mul_succ]; omega]
        exact ⟨this.1.trans ih.1, by rw [this.2.1, ih.2]; omega⟩
    have k1 := key (n / P.length) (n % P.length)
    have k2 := key ((n + k) / P.length) ((n + k) % P.length)
    rw [Nat.mod_add_div] at k1 k2
    have l1 := Nat.mod_lt n hN
    have l2 := Nat.mod_lt (n + k) hN
    have := hap _ _ l1 l2 (by rw [← hlow _ l1, ← hlow _ l2, ← k1.1, ← k2.1, h3]; rfl)
    show 24 < outw P (ff P f0) (bb P f0 b0) n + outw P (ff P f0) (bb P f0 b0) (n + k)
    rw [k1.2, k2.2]
    generalize n / P.length = l at *
    generalize (n + k) / P.length = l' at *
    unfold outw at this ⊢
    rw [hlow _ l1, hlow _ l2]
    omega

end

end Langton.Design
