import LangtonAnt.PropA.Forever
/-!
# Proposition A: a correct ring that lasts for 24 laps lasts for ever
-/
set_option maxRecDepth 100000
namespace Langton
open Design

/-- As `Follows`, but only for the parts `0, …, M - 1` and the wall behind each of them. -/
structure FollowsTo (M : Nat) (s : State) (P : List Part) (t len : Nat → Nat) (f : Nat → Bool) : Prop where
  next : ∀ n, n < M → t (n + 1) = t n + (((nth P n).core (f n)).length + len n)
  word : ∀ n, n < M → turns s (t n) (((nth P n).core (f n)).length + len n) = (nth P n).core (f n) ++ wall ((nth P n).ext (f n)) (len n)
  phase : ∀ n, n < M → ((nth P n).ext (f n) + len n) % 32 = (nth P (n + 1)).ent (f (n + 1))
  alt : ∀ n, n + P.length ≤ M → f (n + P.length) = !f n
  move : ∀ n, n + P.length ≤ M → origin s (t (n + P.length)) ((nth P n).ent (!f n)) = (origin s (t n) ((nth P n).ent (f n))).add
    ((dirAt s (t n) ((nth P n).ent (f n))).mul ⟨2, (nth P n).sh (f n)⟩)

/-- the ant visits the square `z` between the times `T` and `T'` -/
def Visits (s : State) (T T' : Nat) (z : Pt) : Prop := ∃ u, T ≤ u ∧ u < T' ∧ pos (run u s) = z

/-- From `z` one cannot leave straight on, in any of the four directions, without meeting a square visited between `T` and `T'`.
(This holds in particular for all squares inside or on the closed line that the ant draws in one lap.) -/
def Within (s : State) (T T' : Nat) (z : Pt) : Prop :=
  ∀ e : Pt, (e = ⟨1, 0⟩ ∨ e = ⟨0, 1⟩ ∨ e = ⟨-1, 0⟩ ∨ e = ⟨0, -1⟩) → ∃ i : Nat, Visits s T T' (z.add (e.mul ⟨i, 0⟩))

namespace PropA

section
variable {M : Nat} {s : State} {P : List Part} {t len : Nat → Nat} {f : Nat → Bool}

theorem conj_unit {g : Pt} (hg : Unit4 g) : g.mul g.conj = ⟨1, 0⟩ := by rcases hg with rfl | rfl | rfl | rfl <;> decide

/-- the places of the parts, seen from part `0` -/
theorem FollowsTo.places (h : FollowsTo M s P t len f) (hP : ∀ p ∈ P, p ∈ table) : ∀ n, n ≤ M →
    dir s P t f n = (dir s P t f 0).mul (place P f (blocks P len f) n).2 ∧
    org s P t f n = (org s P t f 0).add ((dir s P t f 0).mul (place P f (blocks P len f) n).1) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨(mul_one' _).symm, by apply Pt.ext' <;> simp [place, Pt.add, Pt.mul]⟩
  | succ n ih =>
    intro hn
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨o1, o2⟩ := org_next_at hP n (h.next n (by omega)) (h.word n (by omega)) (h.phase n (by omega))
    have e1 : (place P f (blocks P len f) (n + 1)).2 = (place P f (blocks P len f) n).2.mul (rotn ((nth P n).w (f n))) := rfl
    have e2 : (place P f (blocks P len f) (n + 1)).1 = ((place P f (blocks P len f) n).1.add ((place P f (blocks P len f) n).2.mul (disp ((nth P n).w (f n))))).add
      ((place P f (blocks P len f) (n + 1)).2.mul ⟨0, 4 * blocks P len f n⟩) := rfl
    have hd : dir s P t f (n + 1) = (dir s P t f 0).mul (place P f (blocks P len f) (n + 1)).2 := by rw [o1, i1, e1, mul_assoc']
    refine ⟨hd, ?_⟩
    rw [o2, i2, hd, i1, e2, mul_assoc', mul_assoc', add_assoc', add_assoc', ← mul_add', ← mul_add']
    rw [add_assoc']

theorem FollowsTo.dir_unit (hs : Unit4 (hdg s)) (n : Nat) : Unit4 (dir s P t f n) := by
  have := unit_walk (turns s 0 (t n)) (pos s) (hdg s) hs
  have e := pose_run s 0 (t n)
  rw [Nat.zero_add] at e
  have e2 : walk (turns s 0 (t n)) (pos s) (hdg s) = (pos (run (t n) s), hdg (run (t n) s)) := e.symm
  rw [e2] at this
  exact unit_mul this (unit_conj (unit_rotn _))

/-- after one lap every part has moved as the table says -/
theorem FollowsTo.moved (h : FollowsTo M s P t len f) (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hs : Unit4 (hdg s)) (n : Nat) (hn : n + P.length ≤ M) :
    outw P f (blocks P len f) (n + P.length) = outw P f (blocks P len f) n + 2 ∧
    alongw P f (blocks P len f) (n + P.length) = alongw P f (blocks P len f) n + (nth P n).sh (f n) := by
  have hm := h.move n hn
  have a1 := h.alt n hn
  have p1 := FollowsTo.places h hP n (by omega)
  have p2 := FollowsTo.places h hP (n + P.length) hn
  have e1 : origin s (t (n + P.length)) ((nth P n).ent (!f n)) = org s P t f (n + P.length) := by
    unfold org; rw [nth_add_len, a1]
  have hm : org s P t f (n + P.length) = (org s P t f n).add ((dir s P t f n).mul ⟨2, (nth P n).sh (f n)⟩) := by rw [← e1]; exact hm
  obtain ⟨c, c1, c2⟩ := place_turn hP f (blocks P len f) n P.length
  rw [cc_lap h4] at c1
  obtain rfl : c = 4 := by omega
  have c2 : (place P f (blocks P len f) (n + P.length)).2 = (place P f (blocks P len f) n).2 := c2.trans (mul_one' _)
  have hu := FollowsTo.dir_unit (P := P) (t := t) (f := f) hs 0
  refine outw_eq (v := ⟨outw P f (blocks P len f) n + 2, alongw P f (blocks P len f) n + (nth P n).sh (f n)⟩) ?_
  rw [p2.2, p1.2, p1.1, add_assoc', mul_assoc', ← mul_add'] at hm
  have hx : (place P f (blocks P len f) (n + P.length)).1 = (place P f (blocks P len f) n).1.add ((place P f (blocks P len f) n).2.mul ⟨2, (nth P n).sh (f n)⟩) := by
    refine mul_inj hu ?_
    have h1 := congrArg Pt.x hm; have h2 := congrArg Pt.y hm
    simp only [Pt.add] at h1 h2
    apply Pt.ext' <;> simp only [Pt.add] <;> omega
  rw [hx, c2, place_eq P f (blocks P len f) n, ← mul_add']; rfl

variable (h : FollowsTo M s P t len f) (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hs : Unit4 (hdg s)) (hN : 0 < P.length) (hM : 2 * P.length ≤ M)
include h hP h4 hs hN hM

/-- the words and the walls of the laps that are given are those of the ring built from the first lap -/
theorem FollowsTo.same_f : ∀ n, n ≤ M → ff P f n = f n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hl : n < P.length
    · exact ff_low hl
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + P.length := ⟨n - P.length, by omega⟩
      rw [ff_lap hN, ih m (by omega) (by omega), h.alt m hn]

theorem FollowsTo.same_b : ∀ n, n < M → bb P f (blocks P len f) n = blocks P len f n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hl : n < P.length
    · exact bb_low hl
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + P.length := ⟨n - P.length, by omega⟩
      rw [bb_lap hN, ih m (by omega) (by omega)]
      have m0 := FollowsTo.moved h hP h4 hs m (by omega)
      have m1 := FollowsTo.moved h hP h4 hs (m + 1) (by omega)
      obtain ⟨_, s0, s1⟩ := place_step hP f (blocks P len f) m
      obtain ⟨_, q0, q1⟩ := place_step hP f (blocks P len f) (m + P.length)
      have e4 : dd P (m + P.length) = dd P m := by unfold dd; rw [nth_add_len]
      rw [nth_add_len, e4, h.alt m (by omega)] at q0 q1
      rw [show m + 1 + P.length = m + P.length + 1 by omega] at m1
      have f0 := FollowsTo.same_f h hP h4 hs hN hM m (by omega)
      have f1 := FollowsTo.same_f h hP h4 hs hN hM (m + 1) (by omega)
      have hd : Design.dl P f m = (nth P (m + 1)).sh (f (m + 1)) -
          (if (nth P m).corner then -2 else (nth P m).sh (f m) + (dd P m).dy (!f m) - (dd P m).dy (f m)) := by unfold Design.dl; rw [f0, f1]
      cases hc : (nth P m).corner
      · have := s0 hc; have := q0 hc
        rw [hc] at hd; simp only [Bool.false_eq_true, if_false] at hd; omega
      · have := s1 hc; have := q1 hc
        rw [hc] at hd; simp only [if_true] at hd; omega

/-- the ring built from the first lap -/
theorem FollowsTo.wk (hO : Ordered P)
    (hap : ∀ i j, i < P.length → j < P.length → dir s P t f j = (dir s P t f i).mul ⟨-1, 0⟩ →
      0 ≤ ((dir s P t f i).conj.mul ((org s P t f i).sub (org s P t f j))).x) :
    Wk (ring P f (blocks P len f)) ∧ ∀ n, pext (ring P f (blocks P len f)) n ≤ 32 * ((ring P f (blocks P len f)).b n + 1).toNat + pent (ring P f (blocks P len f)) (n + 1) := by
  have hcl : (place P f (blocks P len f) P.length).1 = ⟨2, (nth P 0).sh (f 0)⟩ := by
    have := FollowsTo.moved h hP h4 hs 0 (by omega)
    rw [Nat.zero_add] at this
    have z := outw_eq (P := P) (f := f) (b := blocks P len f) (n := 0) (v := ⟨0, 0⟩) (by rw [mul_zero']; rfl)
    obtain ⟨c, c1, c2⟩ := place_turn hP f (blocks P len f) 0 P.length
    rw [cc_lap h4] at c1
    obtain rfl : c = 4 := by omega
    have c2 : (place P f (blocks P len f) (0 + P.length)).2 = ⟨1, 0⟩ := c2.trans (mul_one' _)
    rw [Nat.zero_add] at c2
    rw [place_eq, c2, this.1, this.2, z.1, z.2]
    apply Pt.ext' <;> simp [Pt.mul]
  have hL := ring_lap (f0 := f) (b0 := blocks P len f) hP hN hO h4 hcl
  have sf := FollowsTo.same_f h hP h4 hs hN hM
  have sb := FollowsTo.same_b h hP h4 hs hN hM
  have hco : ∀ n, (ring P f (blocks P len f)).co n = (nth P n).corner := fun n => by
    unfold Rg.co; rw [show (ring P f (blocks P len f)).d = dd P from rfl, (dd_spec hP _).2]
  have hv : ∀ n, v (ring P f (blocks P len f)) n = (nth P n).speed := fun n => by
    unfold v; rw [show (ring P f (blocks P len f)).d = dd P from rfl, (dd_spec hP _).2]
  have hdel : ∀ n, del (ring P f (blocks P len f)) n = (nth P (n + 1)).speed - (if (nth P n).corner then -1 else (nth P n).speed) := fun n => by
    unfold del; rw [hv, hv, hco]
  have sp : ∀ m, m ∈ table → -1 ≤ m.speed ∧ m.speed ≤ 1 := by
    intro m hm; revert m; decide +kernel
  have hord : ∀ n, 0 ≤ del (ring P f (blocks P len f)) n := fun n => by
    rw [hdel]
    cases hc : (nth P n).corner
    · have := hO n hc; simp only [Bool.false_eq_true, if_false]; omega
    · have := sp _ (nth_mem hP (n + 1)); simp only [if_true]; omega
  have hgrow : ∀ n, bb P f (blocks P len f) (n + 2 * P.length) = bb P f (blocks P len f) n + del (ring P f (blocks P len f)) n := fun n => by
    rw [show n + 2 * P.length = n + P.length + P.length by omega, bb_lap hN, bb_lap hN, hdel]
    obtain ⟨_, _, _, a4, a5, _⟩ := dd_num hP n
    obtain ⟨_, _, _, b4, _, _⟩ := dd_num hP (n + 1)
    have e1 : ff P f (n + P.length) = !ff P f n := ff_lap hN n
    have e2 : ff P f (n + P.length + 1) = !ff P f (n + 1) := by rw [show n + P.length + 1 = n + 1 + P.length by omega]; exact ff_lap hN _
    have e3 : nth P (n + P.length + 1) = nth P (n + 1) := by rw [show n + P.length + 1 = n + 1 + P.length by omega]; exact nth_add_len _
    have e4 : dd P (n + P.length) = dd P n := by unfold dd; rw [nth_add_len]
    unfold Design.dl
    rw [e1, e2, e3, e4, nth_add_len, Bool.not_not]
    have c1 := b4 (ff P f (n + 1)); have c2 := b4 (!ff P f (n + 1))
    have c3 := a4 (ff P f n); have c4 := a4 (!ff P f n)
    have c5 := a5 (ff P f n); have c6 := a5 (!ff P f n)
    rw [Bool.not_not] at c6
    have sp : ∀ (p : Part) (f : Bool), p.sh f % 4 = 2 → p.sh (!f) % 4 = 2 → 4 * p.speed = p.sh f + p.sh (!f) := by
      intro p f h1 h2
      unfold Part.speed
      cases f <;> simp only [Bool.not_true, Bool.not_false] at * <;> omega
    have d1 := sp _ _ c1.1 c2.1
    have d2 := sp _ _ c3.1 c4.1
    cases hc : (nth P n).corner
    · simp only [Bool.false_eq_true, if_false]; omega
    · simp only [if_true]; omega
  have hbl : ∀ n, -1 ≤ blocks P len f n := fun n => by unfold blocks; omega
  have hdel2 : ∀ n, del (ring P f (blocks P len f)) (n + 2 * P.length) = del (ring P f (blocks P len f)) n := fun n => by
    have e3 : nth P (n + 2 * P.length + 1) = nth P (n + 1) := by
      rw [show n + 2 * P.length + 1 = n + 1 + P.length + P.length by omega, nth_add_len, nth_add_len]
    have e5 : nth P (n + 2 * P.length) = nth P n := by rw [show n + 2 * P.length = n + P.length + P.length by omega, nth_add_len, nth_add_len]
    rw [hdel, hdel, e3, e5]
  have hb : ∀ n, -1 ≤ bb P f (blocks P len f) n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      by_cases hl : n < 2 * P.length
      · rw [sb n (by omega)]; exact hbl n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * P.length := ⟨n - 2 * P.length, by omega⟩
        rw [hgrow]; have := ih m (by omega); have := hord m; omega
  have hmany : ∀ l n, bb P f (blocks P len f) (n + l * (2 * P.length)) = bb P f (blocks P len f) n + l * del (ring P f (blocks P len f)) n ∧
      del (ring P f (blocks P len f)) (n + l * (2 * P.length)) = del (ring P f (blocks P len f)) n := by
    intro l n
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show n + (l + 1) * (2 * P.length) = n + l * (2 * P.length) + 2 * P.length by rw [Nat.add_mul]; omega, hgrow, hdel2, ih.1, ih.2]
      refine ⟨?_, rfl⟩
      rw [Int.natCast_add, Int.add_mul]; omega
  have hlow : ∀ n, n < P.length → place P (ff P f) (bb P f (blocks P len f)) n = place P f (blocks P len f) n := fun n hn =>
    place_congr _ fun i hi => ⟨ff_low (by omega), bb_low (by omega)⟩
  refine ⟨⟨fun n => (dd_spec hP n).1, fun n => ?_, ff_lap hN, unit_place _ _ _, fun n => ?_, fun n hc => ?_, fun n hc => ?_, fun n => ?_, fun n => ?_, hb, hord, hgrow, ?_, ?_⟩, ?_⟩
  · show dd P (n + P.length) = dd P n
    unfold dd; rw [nth_add_len]
  · rw [hco]; exact (place_step hP _ _ n).1
  · rw [hco] at hc; exact (place_step hP _ _ n).2.1 hc
  · rw [hco] at hc; exact (place_step hP _ _ n).2.2 hc
  · have : (ring P f (blocks P len f)).sh n = (nth P n).sh (ff P f n) := by
      unfold Rg.sh; rw [show (ring P f (blocks P len f)).d = dd P from rfl, (dd_spec hP _).2]; rfl
    rw [this]; exact hL n
  · have := ring_cn (f0 := f) (b0 := blocks P len f) hP n P.length
    rw [cc_lap h4] at this; exact Int.ofNat.inj this
  · -- growing walls are long
    intro n hn hd
    have hn : 21 * P.length ≤ n := hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 * (2 * P.length) := ⟨n - 10 * (2 * P.length), by omega⟩
    obtain ⟨e1, e2⟩ := hmany 10 m
    rw [e2] at hd ⊢
    have := hb m
    show 36 ≤ 4 * bb P f (blocks P len f) (m + 10 * (2 * P.length)) ∧ (_ → 72 ≤ 4 * bb P f (blocks P len f) (m + 10 * (2 * P.length)))
    rw [e1]; constructor
    · omega
    · intro h2; omega
  · -- opposite sides
    have key : ∀ l i, (place P (ff P f) (bb P f (blocks P len f)) (i + P.length * l)).2 = (place P (ff P f) (bb P f (blocks P len f)) i).2 ∧
        outw P (ff P f) (bb P f (blocks P len f)) (i + P.length * l) = outw P (ff P f) (bb P f (blocks P len f)) i + 2 * l := by
      intro l i
      induction l with
      | zero => simp
      | succ l ih =>
        have := hL (i + P.length * l)
        rw [show i + P.length * (l + 1) = i + P.length * l + P.length by rw [Nat.mul_succ]; omega]
        exact ⟨this.1.trans ih.1, by rw [this.2.1, ih.2]; omega⟩
    intro a b hg hb22
    have hb22 : 22 * P.length ≤ b := hb22
    have k1 := key (a / P.length) (a % P.length)
    have k2 := key (b / P.length) (b % P.length)
    rw [Nat.mod_add_div] at k1 k2
    have l1 := Nat.mod_lt a hN
    have l2 := Nat.mod_lt b hN
    have hq : 22 ≤ b / P.length := (Nat.le_div_iff_mul_le hN).2 hb22
    have hg : (place P (ff P f) (bb P f (blocks P len f)) b).2 = (place P (ff P f) (bb P f (blocks P len f)) a).2.mul ⟨-1, 0⟩ := hg
    rw [k1.1, k2.1, hlow _ l1, hlow _ l2] at hg
    have pa := FollowsTo.places h hP (a % P.length) (by omega)
    have pb := FollowsTo.places h hP (b % P.length) (by omega)
    have gap := hap _ _ l1 l2 (by rw [pb.1, hg, pa.1, mul_assoc'])
    have hu := FollowsTo.dir_unit (P := P) (t := t) (f := f) hs 0
    have ua := unit_place P f (blocks P len f) (a % P.length)
    have gap2 : 0 ≤ outw P f (blocks P len f) (a % P.length) + outw P f (blocks P len f) (b % P.length) := by
      rw [pa.1, pa.2, pb.2] at gap
      have : outw P f (blocks P len f) (a % P.length) + outw P f (blocks P len f) (b % P.length) =
          ((((dir s P t f 0).mul (place P f (blocks P len f) (a % P.length)).2).conj).mul
            (((org s P t f 0).add ((dir s P t f 0).mul (place P f (blocks P len f) (a % P.length)).1)).sub
              ((org s P t f 0).add ((dir s P t f 0).mul (place P f (blocks P len f) (b % P.length)).1)))).x := by
        unfold outw; rw [hg]
        generalize (place P f (blocks P len f) (a % P.length)).2 = g at *
        generalize (place P f (blocks P len f) (a % P.length)).1 = u at *
        generalize (place P f (blocks P len f) (b % P.length)).1 = w at *
        generalize org s P t f 0 = o at *
        generalize dir s P t f 0 = d at *
        rcases hu with rfl | rfl | rfl | rfl <;> rcases ua with rfl | rfl | rfl | rfl <;>
          simp only [Pt.mul, Pt.conj, Pt.add, Pt.sub] <;> omega
      rw [this]; exact gap
    show 24 < outw P (ff P f) (bb P f (blocks P len f)) a + outw P (ff P f) (bb P f (blocks P len f)) b
    rw [k1.2, k2.2]
    unfold outw at gap2 ⊢
    rw [hlow _ l1, hlow _ l2]
    generalize a / P.length = z1 at *
    generalize b / P.length = z2 at *
    omega
  · -- the walls are long enough for their words
    intro n
    have pe : ∀ n, pext (ring P f (blocks P len f)) n = (nth P n).ext (ff P f n) ∧ pent (ring P f (blocks P len f)) n = (nth P n).ent (ff P f n) := fun n => by
      unfold pext pent; rw [show (ring P f (blocks P len f)).d = dd P from rfl, (dd_spec hP _).2]; exact ⟨rfl, rfl⟩
    show _ ≤ 32 * (bb P f (blocks P len f) n + 1).toNat + _
    rw [(pe n).1, (pe (n + 1)).2]
    induction n using Nat.strongRecOn with
    | _ n ih =>
      by_cases hl : n < 2 * P.length
      · rw [sf n (by omega), sf (n + 1) (by omega), sb n (by omega)]
        have := h.phase n (by omega)
        unfold blocks; omega
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * P.length := ⟨n - 2 * P.length, by omega⟩
        have i := ih m (by omega)
        have e1 : ∀ m, ff P f (m + 2 * P.length) = ff P f m ∧ nth P (m + 2 * P.length) = nth P m := fun m => by
          rw [show m + 2 * P.length = m + P.length + P.length by omega, ff_lap hN, ff_lap hN, Bool.not_not, nth_add_len, nth_add_len]; exact ⟨rfl, rfl⟩
        rw [(e1 m).1, (e1 m).2, show m + 2 * P.length + 1 = m + 1 + 2 * P.length by omega, (e1 (m + 1)).1, (e1 (m + 1)).2, hgrow]
        have := hord m
        omega
end

theorem Ray.further {R : Rg} {q : Nat} {x y : Int} (h : Ray R q x y) (i : Nat) : Ray R q (x + i) y := by
  rcases h with h | ⟨n, h1, h⟩
  · exact .inl ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun hc => by have := h.2.2.2.1 hc; exact ⟨by omega, this.2.1, this.2.2.1, by omega⟩,
      fun hc => by have := h.2.2.2.2 hc; omega⟩
  · exact .inr ⟨n, h1, by have := h.1; omega, h.2⟩

theorem sq_add' {R : Rg} (n : Nat) (x y i : Int) : (R.sq n x y).add ((R.g n).mul ⟨i, 0⟩) = R.sq n (x + i) y := by
  unfold Rg.sq; rw [← mul_add']; congr 1; apply Pt.ext' <;> simp only [Pt.add] <;> omega

theorem pose_view {o g : Pt} (hg : Unit4 g) (s : State) (T : Nat) :
    pos (run T s) = o.add (g.mul (pos (run T (view o g s)))) ∧ hdg (run T s) = g.mul (hdg (run T (view o g s))) := by
  rw [view_run o hg]
  exact (view_at hg).1 ⟨rfl, rfl, rfl, rfl⟩

theorem add_mul_inj {o g u w : Pt} (hg : Unit4 g) (h : o.add (g.mul u) = o.add (g.mul w)) : u = w := by
  refine mul_inj hg ?_
  have h1 := congrArg Pt.x h; have h2 := congrArg Pt.y h
  simp only [Pt.add] at h1 h2
  apply Pt.ext' <;> omega

end PropA
open PropA

/-- **Proposition A.**  Let `24 ≤ L`.  Suppose that from the time `t 0` on the ant goes round for `L` laps along a ring `P` of parts of the table
with four corners, whose joints stand in the order of their speeds, as the table says (every part uses its two words alternately and moves
by 2 squares outwards and `sh` squares along the wall in every lap); that the lines of opposite sides have not crossed in the first of
these laps; and that every square that is black at the time `t 0` lies inside the ring of lap `L - 10`
(lap 14 if 24 laps are known, lap 17 if 27 laps are known; the first lap is lap 1).
Then the ant follows this ring for ever, with the same times, walls and words in the first `L` laps. -/
theorem propositionA' {s : State} (hs : Unit4 (hdg s)) {P : List Part} (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hO : Ordered P)
    {t len : Nat → Nat} {f : Nat → Bool} {L : Nat} (hL : 24 ≤ L) (h : FollowsTo (L * P.length) s P t len f)
    (hap : ∀ i j, i < P.length → j < P.length → dir s P t f j = (dir s P t f i).mul ⟨-1, 0⟩ →
      0 ≤ ((dir s P t f i).conj.mul ((org s P t f i).sub (org s P t f j))).x)
    (hin : ∀ z, bl (run (t 0) s) z = true → Within s (t ((L - 11) * P.length)) (t ((L - 10) * P.length)) z) :
    ∃ t' len' f', Follows s P t' len' f' ∧ ∀ n, n < L * P.length → t' n = t n ∧ len' n = len n ∧ f' n = f n := by
  have hN : 0 < P.length := by
    apply Nat.pos_of_ne_zero; intro h
    have : P = [] := List.eq_nil_of_length_eq_zero h
    subst this; cases h4
  have hM : 24 * P.length ≤ L * P.length := Nat.mul_le_mul_right _ hL
  rw [Nat.sub_mul, Nat.sub_mul] at hin
  generalize L * P.length = M at *
  obtain ⟨hw, hx⟩ := FollowsTo.wk h hP h4 hs hN (by omega) hO hap
  have sf := FollowsTo.same_f h hP h4 hs hN (by omega)
  have sb := FollowsTo.same_b h hP h4 hs hN (by omega)
  have hu := FollowsTo.dir_unit (P := P) (t := t) (f := f) hs 0
  generalize ho : org s P t f 0 = o
  generalize hg : dir s P t f 0 = g at hu
  generalize hR : ring P f (blocks P len f) = R at *
  have RN : R.N = P.length := by rw [← hR]; rfl
  have Rp : ∀ n, (R.d n).p = nth P n := fun n => by rw [← hR]; exact (dd_spec hP n).2
  have Rf : ∀ n, R.f n = ff P f n := fun n => by rw [← hR]; rfl
  have Rb : ∀ n, R.b n = bb P f (blocks P len f) n := fun n => by rw [← hR]; rfl
  have pc : ∀ n, pcore R n = (nth P n).core (R.f n) := fun n => by unfold pcore; rw [Rp]
  have pe : ∀ n, pent R n = (nth P n).ent (R.f n) := fun n => by unfold pent; rw [Rp]
  have px : ∀ n, pext R n = (nth P n).ext (R.f n) := fun n => by unfold pext; rw [Rp]
  -- the lengths of the walls
  have hwl : ∀ n, n < M → wl R n = len n := by
    intro n hn
    unfold wl
    rw [Rb, sb n hn, pe, px, Rf, Rf, sf n (by omega), sf (n + 1) (by omega)]
    have := h.phase n hn
    unfold blocks; omega
  have hun : ∀ n, n < M → uword R n = (nth P n).core (f n) ++ wall ((nth P n).ext (f n)) (len n) := by
    intro n hn
    unfold uword; rw [pc, px, hwl n hn, Rf, sf n (by omega)]
  have htm : ∀ n, n ≤ M → t n = t 0 + tm (ul R) n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [h.next n (by omega), ih (by omega), tm]
      unfold ul; rw [hun n (by omega), List.length_append, wall_length]; omega
  -- the board seen from part 0
  generalize hs' : view o g (run (t 0) s) = s'
  have pv := fun T => pose_view (o := o) hu (run (t 0) s) T
  rw [hs'] at pv
  have tv : ∀ T, turnAt s' T = turnAt s (t 0 + T) := by
    intro T
    have := view_turns o hu (run (t 0) s) T 1
    rw [hs'] at this
    have h1 : turnAt s' T = turnAt (run (t 0) s) T := by
      have := congrArg (fun l => l.getD 0 false) this
      simpa [turns] using this
    rw [h1, turnAt_run]
  have sq0 : R.sq 0 0 0 = ⟨0, 0⟩ ∧ R.g 0 = ⟨1, 0⟩ := by
    rw [← hR]; constructor
    · simp [Rg.sq, ring, outw, alongw, place, Pt.mul, Pt.conj]
    · rfl
  have h0 : (pos s', hdg s') = walk (V.take (pent R 0)) (R.sq 0 0 0) (R.g 0) := by
    have e1 : walk (V.take ((nth P 0).ent (f 0))) (org s P t f 0) (dir s P t f 0) = (pos (run (t 0) s), hdg (run (t 0) s)) := walk_before _ _ _
    have e2 := walk_place (V.take ((nth P 0).ent (f 0))) o g ⟨0, 0⟩ ⟨1, 0⟩
    rw [mul_one', mul_zero', add_zero'] at e2
    rw [ho, hg, e2] at e1
    have p0 := pv 0
    have e3 := Prod.mk.inj e1
    have a1 := add_mul_inj hu (e3.1.trans p0.1)
    have a2 := mul_inj hu (e3.2.trans p0.2)
    rw [sq0.1, sq0.2, pe, Rf, sf 0 (by omega)]
    exact Prod.ext a1.symm a2.symm
  have known : ∀ n, n < M → ∀ m, m < ul R n → turnAt s' (tm (ul R) n + m) = lett R n (pent R n + m) := by
    intro n hn m hm
    have hm' : m < (uword R n).length := hm
    rw [tv, ← hw.letter hm', ← Nat.add_assoc, ← htm n (by omega)]
    have e := h.word n hn
    have hl : ((nth P n).core (f n)).length + len n = (uword R n).length := by rw [hun n hn, List.length_append, wall_length]
    rw [hl, ← hun n hn] at e
    have hm2 : m < (turns s (t n) (uword R n).length).length := by rw [turns_length]; exact hm'
    rw [← turns_get hm2]
    congr 1
  -- the old black squares lie inside
  have white : White R M s' := by
    intro n k hn hk
    apply Bool.eq_false_iff.2; intro hbl
    rw [← hs'] at hbl
    have hbl : bl (run (t 0) s) (o.add (g.mul (PropA.cell R n k))) = true := hbl
    obtain ⟨q, x, y, v1, v2, _, v4⟩ := hw.visit hx hk
    have hqn : n ≤ q ∧ q ≤ n + 1 := by rcases v4 with ⟨_, h1⟩ | ⟨_, h1, _⟩ <;> clear v2 <;> omega
    obtain ⟨i, u, u1, u2, u3⟩ := hin _ hbl (g.mul (R.g q)) (unit_mul hu (hw.gu q))
    rw [htm _ (by omega)] at u1 u2
    obtain ⟨n', m', d1, d2, d3⟩ := tm_decode (ul R) (M - 10 * P.length) (t := u - t 0) (by omega)
    have ps : pos (run (tm (ul R) n' + m') s') = PropA.cell R n' (pent R n' + m') := by
      refine congrArg Prod.fst (hw.pose hx h0 n' m' (by omega) fun T hT => ?_)
      obtain ⟨a, b, c1, c2, c3⟩ := tm_decode (ul R) (n' + 1) (t := T) (by rw [tm]; omega)
      exact ⟨a, b, c1, c2, by rw [c1]; exact known a (by omega) b c2⟩
    have pp := (pv (tm (ul R) n' + m')).1
    rw [← run_add, ps, show t 0 + (tm (ul R) n' + m') = u by omega, u3, v1, mul_assoc', add_assoc', ← mul_add', sq_add'] at pp
    have hcell := add_mul_inj hu pp
    have hk' : pent R n' + m' < (fword R n').length := by rw [(hw.fword_len _).1]; unfold ul at d2; omega
    obtain ⟨a, x', y', w1, w2, _, w4⟩ := hw.visit hx hk'
    have han : a ≤ n' + 1 := by rcases w4 with ⟨_, h1⟩ | ⟨_, h1, _⟩ <;> clear w2 <;> omega
    have haq : a + 8 * R.N ≤ q := by clear w4 v4 w2 v2; rw [RN]; omega
    have hq22 : 22 * R.N ≤ q := by clear w4 v4 w2 v2; rw [RN]; omega
    clear w4 v4
    obtain ⟨j, r1, r2, _, r4⟩ := hw.rel (a := a) (q := q) (by clear w2 v2; omega)
    have hj : 8 ≤ j := by
      clear w2 v2
      refine Nat.le_trans ((Nat.le_div_iff_mul_le (by omega)).2 ?_) r4
      omega
    exact hw.old_apart hj r1 r2 hq22 w2 (v2.ray.further i) (by rw [← w1]; exact hcell.symm)
  have all := hw.forever hx h0 (by rw [RN]; exact hM) known white
  have poses : ∀ n, (pos (run (tm (ul R) n) s'), hdg (run (tm (ul R) n) s')) = walk (V.take (pent R n)) (R.sq n 0 0) (R.g n) := by
    intro n
    have := hw.pose hx h0 n 0 (Nat.zero_le _) fun T hT => by
      obtain ⟨a, b, c1, c2, _⟩ := tm_decode (ul R) n (t := T) (by omega)
      exact ⟨a, b, c1, c2, by rw [c1]; exact all a b c2⟩
    rw [Nat.add_zero, Nat.add_zero] at this
    rw [this]; congr 1
    unfold fword
    rw [List.take_left' (hw.facts n).2.2.2.1]
  have origins : ∀ n, origin s (t 0 + tm (ul R) n) (pent R n) = o.add (g.mul (R.sq n 0 0)) ∧ dirAt s (t 0 + tm (ul R) n) (pent R n) = g.mul (R.g n) := by
    intro n
    have p1 := pv (tm (ul R) n)
    rw [← run_add] at p1
    have e := poses n
    have e2 := walk_place (V.take (pent R n)) o g (R.sq n 0 0) (R.g n)
    rw [← e] at e2
    rw [← p1.1, ← p1.2] at e2
    exact walk_inj ((walk_before _ _ _).trans e2.symm)
  refine ⟨fun n => t 0 + tm (ul R) n, wl R, R.f, ⟨?_, ?_, ?_, ?_, ?_⟩, fun n hn => ⟨(htm n (by omega)).symm, hwl n hn, by rw [Rf, sf n (by omega)]⟩⟩
  · intro n
    show _ = _
    rw [tm, ← pc]; unfold ul; rw [(hw.fword_len n).2]; omega
  · intro n
    show turns s (t 0 + tm (ul R) n) _ = _
    rw [← pc, ← px, ← (hw.fword_len n).2]
    show _ = uword R n
    have := turns_of (s := s) (T := t 0 + tm (ul R) n) (w := uword R n) (fun m hm => by
      rw [hw.letter hm, ← all n m hm, tv, Nat.add_assoc]) _ (Nat.le_refl _)
    rw [this, List.take_length]
  · intro n
    rw [← px, ← pe]
    have := hx n; have := (hw.facts (n + 1)).2.1
    unfold wl; omega
  · intro n; rw [← RN]; exact hw.alt n
  · intro n
    rw [← RN]
    have a1 := origins n
    have a2 := origins (n + R.N)
    have e : (nth P n).ent (!R.f n) = pent R (n + R.N) := by rw [pe, hw.alt, RN, nth_add_len]
    have e3 : (nth P n).sh (R.f n) = R.sh n := by unfold Rg.sh; rw [Rp]
    show origin s (t 0 + tm (ul R) (n + R.N)) _ = (origin s (t 0 + tm (ul R) n) _).add ((dirAt s (t 0 + tm (ul R) n) _).mul _)
    rw [e, a2.1, ← pe, a1.1, a1.2, e3, mul_assoc', add_assoc', ← mul_add', sq_add, Int.zero_add]
    congr 2
    obtain ⟨l1, l2, l3⟩ := hw.lap n
    unfold Rg.sq; rw [l1, l2, l3]; congr 1; apply Pt.ext' <;> simp only [] <;> omega

/-- **Proposition A**, in short: under these conditions the ant ends up in a spiral with the ring `P`. -/
theorem propositionA {s : State} (hs : Unit4 (hdg s)) {P : List Part} (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hO : Ordered P)
    {t len : Nat → Nat} {f : Nat → Bool} {L : Nat} (hL : 24 ≤ L) (h : FollowsTo (L * P.length) s P t len f)
    (hap : ∀ i j, i < P.length → j < P.length → dir s P t f j = (dir s P t f i).mul ⟨-1, 0⟩ →
      0 ≤ ((dir s P t f i).conj.mul ((org s P t f i).sub (org s P t f j))).x)
    (hin : ∀ z, bl (run (t 0) s) z = true → Within s (t ((L - 11) * P.length)) (t ((L - 10) * P.length)) z) : Spiral s P := by
  obtain ⟨t', len', f', h', _⟩ := propositionA' hs hP h4 hO hL h hap hin
  exact ⟨hP, h4, t', len', f', h'⟩

end Langton

#print axioms Langton.propositionA'
#print axioms Langton.propositionA
