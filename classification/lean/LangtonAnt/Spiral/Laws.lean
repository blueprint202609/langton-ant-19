import LangtonAnt.Spiral.Defs
/-! # Conditions 2 and 3 are necessary, and the growth of the spiral -/
set_option maxRecDepth 100000
namespace Langton

/-- facts about the table -/
theorem table_facts : ∀ p ∈ table, ∀ f, p.w f = V.take (p.ent f) ++ p.core f ++ V.drop (p.ext f)
    ∧ p.ent f < 32 ∧ p.ext f < 32 ∧ (p.core f).length ≤ 400
    ∧ rotn (p.w f) = (if p.corner then ⟨0, 1⟩ else ⟨1, 0⟩)
    ∧ (disp (p.w f)).x = (disp (p.w false)).x
    ∧ (disp (p.w f)).y % 4 = (disp (p.w false)).y % 4
    ∧ p.sh f % 4 = 2
    ∧ (if p.corner then p.sh f + (disp (p.w (!f))).y - (disp (p.w f)).y = 2 else (disp (p.w f)).x + (disp (p.w (!f))).x = 2 * (disp (p.w f)).x) := by
  decide +kernel

section
variable {s : State} {P : List Part} {t len : Nat → Nat} {f : Nat → Bool}

def org (s : State) (P : List Part) (t : Nat → Nat) (f : Nat → Bool) (n : Nat) : Pt := origin s (t n) ((nth P n).ent (f n))
def dir (s : State) (P : List Part) (t : Nat → Nat) (f : Nat → Bool) (n : Nat) : Pt := dirAt s (t n) ((nth P n).ent (f n))
/-- copies of `V` between the words of the parts `n` and `n + 1` (`-1`: the words overlap) -/
def blocks (P : List Part) (len : Nat → Nat) (f : Nat → Bool) (n : Nat) : Int := ((nth P n).ext (f n) + len n : Nat) / 32 - 1

theorem nth_mem (hP : ∀ p ∈ P, p ∈ table) (n : Nat) : nth P n ∈ table := by
  unfold nth
  by_cases h : n % P.length < P.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact hP _ (List.getElem_mem h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact List.mem_cons_self ..

/-- one part and the wall behind it -/
theorem org_next_at (hP : ∀ p ∈ P, p ∈ table) (n : Nat)
    (hnext : t (n + 1) = t n + (((nth P n).core (f n)).length + len n))
    (hword : turns s (t n) (((nth P n).core (f n)).length + len n) = (nth P n).core (f n) ++ wall ((nth P n).ext (f n)) (len n))
    (hph : ((nth P n).ext (f n) + len n) % 32 = (nth P (n + 1)).ent (f (n + 1))) :
    dir s P t f (n + 1) = (dir s P t f n).mul (rotn ((nth P n).w (f n)))
    ∧ org s P t f (n + 1) = ((org s P t f n).add ((dir s P t f n).mul (disp ((nth P n).w (f n))))).add
        ((dir s P t f (n + 1)).mul ⟨0, 4 * blocks P len f n⟩) := by
  have hT := table_facts _ (nth_mem hP n) (f n)
  have hT' := table_facts _ (nth_mem hP (n + 1)) (f (n + 1))
  obtain ⟨hw, _, hx, _⟩ := hT
  have he' := hT'.2.1
  rw [turns_add] at hword
  have hlen : (turns s (t n) ((nth P n).core (f n)).length).length = ((nth P n).core (f n)).length := turns_length ..
  obtain ⟨h1, h2⟩ := List.append_inj hword hlen
  -- the pose where the core ends
  have p1 := pose_run s (t n) ((nth P n).core (f n)).length
  have p2 := pose_run s (t n + ((nth P n).core (f n)).length) (len n)
  rw [h1] at p1; rw [h2] at p2
  have e0 : walk (V.take ((nth P n).ent (f n))) (org s P t f n) (dir s P t f n) = (pos (run (t n) s), hdg (run (t n) s)) :=
    walk_before _ _ _
  have e1 : walk (V.take ((nth P n).ent (f n)) ++ (nth P n).core (f n)) (org s P t f n) (dir s P t f n)
      = (pos (run (t n + ((nth P n).core (f n)).length) s), hdg (run (t n + ((nth P n).core (f n)).length) s)) := by
    rw [walk_append, e0, p1]
  generalize hq : (pos (run (t n + ((nth P n).core (f n)).length) s), hdg (run (t n + ((nth P n).core (f n)).length) s)) = q at e1 p2
  -- the end of the word
  generalize hE : (org s P t f n).add ((dir s P t f n).mul (disp ((nth P n).w (f n)))) = E
  generalize hH : (dir s P t f n).mul (rotn ((nth P n).w (f n))) = H
  have e2 : walk (V.drop ((nth P n).ext (f n))) q.1 q.2 = (E, H) := by
    have := walk_eq ((nth P n).w (f n)) (org s P t f n) (dir s P t f n)
    rw [hE, hH] at this
    rw [← this, hw, walk_append, e1]
  -- the beginning of the last copy of V
  have e3 : walk V (E.add (H.mul ⟨0, -4⟩)) H = (E, H) := by
    rw [walk_eq, V_disp.1, V_disp.2, mul_one']
    congr 1
    apply Pt.ext' <;> simp only [Pt.add, Pt.mul] <;> grind
  have e4 : walk (V.take ((nth P n).ext (f n))) (E.add (H.mul ⟨0, -4⟩)) H = q := by
    rw [← List.take_append_drop ((nth P n).ext (f n)) V, walk_append] at e3
    have := walk_inj (e3.trans e2.symm)
    exact Prod.ext this.1 this.2
  -- now follow the wall
  have e5 : walk (wall 0 ((nth P n).ext (f n) + len n)) (E.add (H.mul ⟨0, -4⟩)) H
      = (pos (run (t (n + 1)) s), hdg (run (t (n + 1)) s)) := by
    rw [wall_add, walk_append, wall_take _ (by omega), e4, Nat.zero_add]
    have : t (n + 1) = t n + ((nth P n).core (f n)).length + len n := by rw [hnext]; omega
    rw [this, p2, ← hq]
  have e6 : (nth P n).ext (f n) + len n
      = 32 * (((nth P n).ext (f n) + len n) / 32) + (nth P (n + 1)).ent (f (n + 1)) := by
    rw [← hph]; exact (Nat.div_add_mod _ _).symm
  have e7 : wall 0 ((nth P n).ext (f n) + len n)
      = wall 0 (32 * (((nth P n).ext (f n) + len n) / 32)) ++ V.take ((nth P (n + 1)).ent (f (n + 1))) := by
    conv => lhs; rw [e6, wall_add]
    congr 1
    rw [← wall_take _ (by omega)]
    generalize ((nth P n).ext (f n) + len n) / 32 = z
    induction z with
    | zero => rfl
    | succ z ih =>
      rw [← ih, show 0 + 32 * (z + 1) = (0 + 32 * z) + 32 by omega, wall_mod]
  rw [e7, walk_wall] at e5
  have e8 := walk_before (V.take ((nth P (n + 1)).ent (f (n + 1)))) (pos (run (t (n + 1)) s)) (hdg (run (t (n + 1)) s))
  have := walk_inj (e8.trans e5.symm)
  have hd : dir s P t f (n + 1) = H := this.2
  refine ⟨hd, ?_⟩
  rw [hd]
  show posBefore _ _ _ = _
  rw [this.1]
  apply Pt.ext' <;> simp only [Pt.add, Pt.mul, blocks] <;> grind

theorem Follows.org_next (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (n : Nat) :
    dir s P t f (n + 1) = (dir s P t f n).mul (rotn ((nth P n).w (f n)))
    ∧ org s P t f (n + 1) = ((org s P t f n).add ((dir s P t f n).mul (disp ((nth P n).w (f n))))).add
        ((dir s P t f (n + 1)).mul ⟨0, 4 * blocks P len f n⟩) :=
  org_next_at hP n (h.next n) (h.word n) (h.phase n)

theorem nth_add_len (n : Nat) : nth P (n + P.length) = nth P n := by simp [nth]

/-! ### Sums over consecutive parts -/

def sumN (g : Nat → Int) (n : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => sumN g n k + g (n + k)

theorem sumN_add (g : Nat → Int) (n a : Nat) : ∀ b, sumN g n (a + b) = sumN g n a + sumN g (n + a) b
  | 0 => by simp [sumN]
  | b + 1 => by rw [← Nat.add_assoc, sumN, sumN, sumN_add g n a b, Nat.add_assoc n a b]; omega

theorem sumN_congr {g g' : Nat → Int} (n k : Nat) (h : ∀ j, g (n + j) = g' (n + j)) : sumN g n k = sumN g' n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumN, sumN, ih, h]

theorem sumN_sub (g g' : Nat → Int) (n k : Nat) : sumN (fun j => g j - g' j) n k = sumN g n k - sumN g' n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumN, sumN, sumN, ih]; omega

theorem sumN_plus (g g' : Nat → Int) (n k : Nat) : sumN (fun j => g j + g' j) n k = sumN g n k + sumN g' n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumN, sumN, sumN, ih]; omega

theorem sumN_mul (c : Int) (g : Nat → Int) (n k : Nat) : sumN (fun j => c * g j) n k = c * sumN g n k := by
  induction k with
  | zero => simp [sumN]
  | succ k ih => rw [sumN, sumN, ih, Int.mul_add]

theorem sumN_tele (g : Nat → Int) (n k : Nat) : sumN (fun j => g (j + 1) - g j) n k = g (n + k) - g n := by
  induction k with
  | zero => simp [sumN]
  | succ k ih => rw [sumN, ih, ← Nat.add_assoc]; omega

def lsum : List Int → Int
  | [] => 0
  | a :: l => a + lsum l

theorem lsum_append (a b : List Int) : lsum (a ++ b) = lsum a + lsum b := by
  induction a with
  | nil => simp [lsum]
  | cons x a ih => rw [List.cons_append, lsum, lsum, ih]; omega

theorem sumN_ring0 (P : List Part) (g : Part → Int) : ∀ k, k ≤ P.length → sumN (fun n => g (nth P n)) 0 k = lsum ((P.take k).map g) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk' : k < P.length := by omega
    rw [sumN, ih (by omega), List.take_succ_eq_append_getElem hk', List.map_append, lsum_append]
    have : nth P (0 + k) = P[k] := by
      unfold nth
      rw [Nat.zero_add, Nat.mod_eq_of_lt hk', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
    rw [this]; simp [lsum]

/-- a sum over one lap does not depend on where the lap begins -/
theorem sumN_ring (P : List Part) (g : Part → Int) (n : Nat) : sumN (fun n => g (nth P n)) n P.length = lsum (P.map g) := by
  induction n with
  | zero => rw [sumN_ring0 P g _ (Nat.le_refl _), List.take_length]
  | succ n ih =>
    rw [← ih]
    have h1 := sumN_add (fun n => g (nth P n)) n 1 P.length
    have h2 := sumN_add (fun n => g (nth P n)) n P.length 1
    rw [Nat.add_comm P.length 1] at h2
    have e : nth P (n + P.length + 0) = nth P (n + 0) := by rw [Nat.add_zero, nth_add_len]; rfl
    simp only [sumN, e] at h1 h2
    omega

/-! ### Headings -/

theorem rotn_table {p : Part} (hp : p ∈ table) (b : Bool) : rotn (p.w b) = if p.corner then ⟨0, 1⟩ else ⟨1, 0⟩ :=
  (table_facts p hp b).2.2.2.2.1

/-- number of corners among the first `k` parts from `n` on -/
def cc (P : List Part) (n k : Nat) : Int := sumN (fun j => if (nth P j).corner then 1 else 0) n k

theorem lsum_corners (P : List Part) : lsum (P.map fun p => if p.corner then 1 else 0) = nCorners P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [List.map_cons, lsum, ih, nCorners, nCorners, List.filter_cons]
    cases p.corner <;> simp <;> omega

/-- powers of the quarter turn -/
def ipow : Nat → Pt
  | 0 => ⟨1, 0⟩
  | n + 1 => (ipow n).mul ⟨0, 1⟩

theorem Follows.dir_iter (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (n : Nat) : ∀ k, ∃ c : Nat,
    (c : Int) = cc P n k ∧ dir s P t f (n + k) = (dir s P t f n).mul (ipow c) := by
  intro k
  induction k with
  | zero => exact ⟨0, rfl, (mul_one' _).symm⟩
  | succ k ih =>
    obtain ⟨c, h1, h2⟩ := ih
    rw [← Nat.add_assoc, (h.org_next hP (n + k)).1, h2, rotn_table (nth_mem hP _)]
    cases hc : (nth P (n + k)).corner
    · refine ⟨c, ?_, by simp [mul_one']⟩
      rw [h1]; simp [cc, sumN, hc]
    · refine ⟨c + 1, ?_, ?_⟩
      · rw [Int.natCast_add, h1]; simp [cc, sumN, hc]
      · simp only [if_true]; rw [mul_assoc']; rfl

theorem Follows.dir_lap (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (n : Nat) :
    dir s P t f (n + P.length) = dir s P t f n := by
  obtain ⟨c, h1, h2⟩ := h.dir_iter hP n P.length
  have : (c : Int) = 4 := by
    rw [h1, cc, sumN_ring P (fun p => if p.corner then 1 else 0) n, lsum_corners, h4]; rfl
  obtain rfl : c = 4 := by omega
  rw [h2, show ipow 4 = ⟨1, 0⟩ from by decide, mul_one']

theorem Follows.org_lap (h : Follows s P t len f) (n : Nat) : org s P t f (n + P.length)
    = (org s P t f n).add ((dir s P t f n).mul ⟨2, (nth P n).sh (f n)⟩) := by
  have := h.move n
  unfold org dir
  rw [nth_add_len, h.alt]; exact this

/-! ### How the walls change -/

theorem unit_cancel {g v w : Pt} (hg : Unit4 g) (h : g.mul v = g.mul w) : v = w := by
  have h1 := congrArg Pt.x h; have h2 := congrArg Pt.y h
  simp only [Pt.mul] at h1 h2
  rcases hg with rfl | rfl | rfl | rfl <;> apply Pt.ext' <;> simp at h1 h2 <;> omega

/-- one lap later -/
theorem Follows.blocks_lap (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hu : Unit4 (hdg s)) (n : Nat) :
    4 * (blocks P len f (n + P.length) - blocks P len f n) = (nth P (n + 1)).sh (f (n + 1)) +
      (if (nth P n).corner then 2 else (disp ((nth P n).w (f n))).y - (disp ((nth P n).w (!f n))).y - (nth P n).sh (f n)) := by
  have hU : Unit4 (dir s P t f n) := by
    apply unit_mul _ (unit_conj (unit_rotn _))
    have := pose_run s 0 (t n)
    rw [Nat.zero_add] at this
    rw [show hdg (run (t n) s) = (walk (turns s 0 (t n)) (pos (run 0 s)) (hdg (run 0 s))).2 from congrArg Prod.snd this]
    exact unit_walk _ _ _ hu
  have a1 := h.org_next hP n
  have a2 := h.org_next hP (n + P.length)
  have e : n + P.length + 1 = n + 1 + P.length := by omega
  rw [e, h.dir_lap hP h4, h.dir_lap hP h4, h.org_lap, h.org_lap, nth_add_len, h.alt] at a2
  have hr := rotn_table (nth_mem hP n) (f n)
  have hT := table_facts _ (nth_mem hP n) (f n)
  have hT2 := table_facts _ (nth_mem hP n) (!f n)
  have hx : (disp ((nth P n).w (f n))).x = (disp ((nth P n).w (!f n))).x := by rw [hT.2.2.2.2.2.1, hT2.2.2.2.2.2.1]
  have a3 := a2.2
  rw [a1.2, a1.1, hr] at a3
  generalize hD : disp ((nth P n).w (f n)) = D at *
  generalize hD' : disp ((nth P n).w (!f n)) = D' at *
  generalize dir s P t f n = g at *
  generalize org s P t f n = o at *
  generalize blocks P len f n = b at *
  generalize blocks P len f (n + P.length) = b' at *
  generalize (nth P (n + 1)).sh (f (n + 1)) = z at *
  generalize (nth P n).sh (f n) = y at *
  have h1 := congrArg Pt.x a3; have h2 := congrArg Pt.y a3
  cases hc : (nth P n).corner
  · rw [hc] at h1 h2
    simp only [Bool.false_eq_true, if_false, Pt.add, Pt.mul] at h1 h2 ⊢
    rcases hU with rfl | rfl | rfl | rfl <;> simp at h1 h2 <;> omega
  · rw [hc] at h1 h2
    simp only [if_true, Pt.add, Pt.mul] at h1 h2 ⊢
    rcases hU with rfl | rfl | rfl | rfl <;> simp at h1 h2 <;> omega

/-- two laps later -/
theorem Follows.blocks_lap2 (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hu : Unit4 (hdg s)) (n : Nat) :
    blocks P len f (n + P.length + P.length) - blocks P len f n
      = (nth P (n + 1)).speed + (if (nth P n).corner then 1 else -(nth P n).speed) := by
  have h1 := h.blocks_lap hP h4 hu n
  have h2 := h.blocks_lap hP h4 hu (n + P.length)
  have e : n + P.length + 1 = n + 1 + P.length := by omega
  rw [e, nth_add_len, nth_add_len, h.alt, h.alt] at h2
  have hs : ∀ p ∈ table, p.sh false + p.sh true = 4 * p.speed := by decide +kernel
  have s1 := hs _ (nth_mem hP n)
  have s2 := hs _ (nth_mem hP (n + 1))
  cases hc : (nth P n).corner <;> rw [hc] at h1 h2 <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 h2 ⊢ <;>
    cases hf : f n <;> cases hf' : f (n + 1) <;> (try rw [hf] at h1 h2) <;> rw [hf'] at h1 h2 <;> simp at h1 h2 <;> omega

theorem blocks_ge (n : Nat) : -1 ≤ blocks P len f n := by unfold blocks; omega

/-- **Condition 3 is necessary.** -/
theorem ordered_of_spiral {s : State} {P : List Part} (hu : Unit4 (hdg s)) (h : Spiral s P) : Ordered P := by
  obtain ⟨hP, h4, t, len, f, h⟩ := h
  intro i hi
  have key : ∀ m : Nat, blocks P len f (i + m * (P.length + P.length)) = blocks P len f i
      + m * ((nth P (i + 1)).speed - (nth P i).speed) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := h.blocks_lap2 hP h4 hu (i + m * (P.length + P.length))
      have hnth : ∀ (j m : Nat), nth P (j + m * (P.length + P.length)) = nth P j := by
        intro j m; induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc, nth_add_len, nth_add_len, ih]
      have e : i + m * (P.length + P.length) + 1 = i + 1 + m * (P.length + P.length) := by omega
      rw [e, hnth, hnth, hi] at h1
      simp only [Bool.false_eq_true, if_false] at h1
      rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc, Int.natCast_add, Int.add_mul]
      omega
  apply Int.not_lt.1; intro hlt
  have h1 := key (blocks P len f i + 2).toNat
  have h2 := blocks_ge (P := P) (len := len) (f := f) (i + (blocks P len f i + 2).toNat * (P.length + P.length))
  have h3 := blocks_ge (P := P) (len := len) (f := f) i
  have h4 : ((blocks P len f i + 2).toNat : Int) * ((nth P (i + 1)).speed - (nth P i).speed)
      ≤ ((blocks P len f i + 2).toNat : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-! ### Condition 2 -/

def rotP (h : Pt) (P : List Part) : Pt := P.foldl (fun h p => h.mul (rotn (p.w false))) h

theorem charge_append (A B : List Part) : ∀ h, charge (A ++ B) h
    = (charge A h).add (charge B (rotP h A)) := by
  induction A with
  | nil => intro h; apply Pt.ext' <;> simp [charge, Pt.add, rotP]
  | cons p A ih => intro h; rw [List.cons_append, charge, ih, charge, add_assoc']; rfl

theorem Follows.closes (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (hu : Unit4 (hdg s)) (hN : 0 < P.length) : Closes P := by
  have hU : Unit4 (dir s P t f 0) := by
    apply unit_mul _ (unit_conj (unit_rotn _))
    have := pose_run s 0 (t 0)
    rw [Nat.zero_add] at this
    rw [show hdg (run (t 0) s) = (walk (turns s 0 (t 0)) (pos (run 0 s)) (hdg (run 0 s))).2 from congrArg Prod.snd this]
    exact unit_walk _ _ _ hu
  -- positions along the first lap, modulo 4
  have key : ∀ k, k ≤ P.length → ∃ v : Pt, Unit4 (rotP ⟨1, 0⟩ (P.take k)) ∧
      dir s P t f k = (dir s P t f 0).mul (rotP ⟨1, 0⟩ (P.take k)) ∧
      org s P t f k = (org s P t f 0).add ((dir s P t f 0).mul v) ∧
      v.x % 4 = (charge (P.take k) ⟨1, 0⟩).x % 4 ∧ v.y % 4 = (charge (P.take k) ⟨1, 0⟩).y % 4 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨⟨0, 0⟩, .inl rfl, (mul_one' _).symm, by rw [mul_zero', add_zero'], rfl, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, h1, h2, h3, h4, h5⟩ := ih (by omega)
      have hk' : k < P.length := by omega
      have hn : nth P k = P[k] := by
        unfold nth
        rw [Nat.mod_eq_of_lt hk', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
      have a := h.org_next hP k
      have hT := table_facts _ (nth_mem hP k) (f k)
      have hr : rotn ((nth P k).w (f k)) = rotn ((nth P k).w false) := by
        rw [rotn_table (nth_mem hP k), rotn_table (nth_mem hP k)]
      rw [List.take_succ_eq_append_getElem hk', charge_append, ← hn]
      rw [show rotP ⟨1, 0⟩ (P.take k ++ [nth P k]) = (rotP ⟨1, 0⟩ (P.take k)).mul (rotn ((nth P k).w false)) by simp [rotP]]
      generalize rotP ⟨1, 0⟩ (P.take k) = g at *
      generalize charge (P.take k) ⟨1, 0⟩ = c at *
      have hrU := unit_rotn ((nth P k).w false)
      have hdir : dir s P t f (k + 1) = (dir s P t f 0).mul (g.mul (rotn ((nth P k).w false))) := by
        rw [a.1, hr, h2, mul_assoc']
      refine ⟨(v.add (g.mul (disp ((nth P k).w (f k))))).add ((g.mul (rotn ((nth P k).w false))).mul ⟨0, 4 * blocks P len f k⟩),
        unit_mul h1 hrU, hdir, ?_, ?_, ?_⟩
      · rw [a.2, hdir, h3, h2, mul_add', mul_add', mul_assoc', add_assoc', add_assoc', add_assoc', mul_assoc', mul_assoc']
      all_goals
        generalize g.mul (rotn ((nth P k).w false)) = g' at *
        have hg' : Unit4 g' ∨ True := .inr trivial
        simp only [charge, Pt.add, Pt.mul, Int.mul_zero, Int.sub_zero, Int.zero_sub, Int.add_zero, Int.zero_add]
        have hx := hT.2.2.2.2.2.1
        have hy := hT.2.2.2.2.2.2.1
        have e1 : ∀ z b : Int, (z * (4 * b)) % 4 = 0 := by intro z b; rw [Int.mul_comm z, Int.mul_assoc]; omega
        have e2 := e1 g'.x (blocks P len f k)
        have e3 := e1 g'.y (blocks P len f k)
        generalize g'.x * (4 * blocks P len f k) = q1 at *
        generalize g'.y * (4 * blocks P len f k) = q2 at *
        rcases h1 with rfl | rfl | rfl | rfl <;> simp <;> omega
  obtain ⟨v, _, _, h3, h4, h5⟩ := key P.length (Nat.le_refl _)
  have h6 := h.org_lap 0
  rw [Nat.zero_add, h3] at h6
  have h7 : v = ⟨2, (nth P 0).sh (f 0)⟩ := by
    apply unit_cancel hU
    have h8 := congrArg Pt.x h6; have h9 := congrArg Pt.y h6
    simp only [Pt.add] at h8 h9
    apply Pt.ext' <;> omega
  rw [h7, List.take_length] at h4 h5
  have hs := (table_facts _ (nth_mem hP 0) (f 0)).2.2.2.2.2.2.2.1
  exact ⟨by rw [← h4]; rfl, by rw [← h5]; exact hs⟩

theorem length_pos_of_corners (h4 : nCorners P = 4) : 0 < P.length := by
  have : (P.filter (·.corner)).length ≤ P.length := List.length_filter_le _ _
  unfold nCorners at h4; omega

/-- **Condition 2 is necessary.** -/
theorem closes_of_spiral {s : State} {P : List Part} (hu : Unit4 (hdg s)) (h : Spiral s P) : Closes P := by
  obtain ⟨hP, h4, t, len, f, h⟩ := h
  exact h.closes hP hu (length_pos_of_corners h4)

/-! ### Growth -/

/-- net number of black squares after the first `e` letters of `V` -/
def zeta (e : Nat) : Int := net (V.take e)

theorem net_wall0 (n : Nat) : net (wall 0 n) = zeta (n % 32) := by
  have h : ∀ q r, r < 32 → net (wall 0 (32 * q + r)) = zeta r := by
    intro q r hr
    rw [wall_add]
    have h1 : net (wall 0 (32 * q)) = 0 := by
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 32 * (q + 1) = 32 * q + 32 by omega, wall_add, net_append, ih]
        have : wall (0 + 32 * q) 32 = wall 0 32 := by
          clear ih
          induction q with
          | zero => rfl
          | succ q ih => rw [← ih, show 0 + 32 * (q + 1) = (0 + 32 * q) + 32 by omega, wall_mod]
        rw [this]; decide +kernel
    have h2 : wall (0 + 32 * q) r = V.take r := by
      rw [← wall_take r (by omega)]
      clear h1
      induction q with
      | zero => rfl
      | succ q ih => rw [← ih, show 0 + 32 * (q + 1) = (0 + 32 * q) + 32 by omega, wall_mod]
    rw [net_append, h1, h2, Int.zero_add]; rfl
  have := h (n / 32) (n % 32) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at this

theorem net_wall (ph n : Nat) : net (wall ph n) = zeta ((ph + n) % 32) - zeta (ph % 32) := by
  have h1 := net_wall0 (ph + n)
  rw [wall_add, net_append, net_wall0, Nat.zero_add] at h1
  omega

theorem zeta_bound (e : Nat) (h : e < 32) : -8 ≤ zeta e ∧ zeta e ≤ 8 := by
  have : ∀ e, e < 32 → -8 ≤ zeta e ∧ zeta e ≤ 8 := by decide +kernel
  exact this e h

theorem net_core : ∀ p ∈ table, ∀ b, net (p.core b) = net (p.w b) - zeta (p.ent b) + zeta (p.ext b) := by
  decide +kernel

/-- the number of turns from part `n` to part `n + 1` -/
def seg (P : List Part) (len : Nat → Nat) (f : Nat → Bool) (n : Nat) : Nat := ((nth P n).core (f n)).length + len n

theorem Follows.net_seg (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (n : Nat) :
    net (turns s (t n) (seg P len f n)) = net ((nth P n).w (f n)) + (zeta ((nth P (n + 1)).ent (f (n + 1))) - zeta ((nth P n).ent (f n))) := by
  rw [seg, h.word, net_append, net_wall, h.phase, net_core _ (nth_mem hP n)]
  have := (table_facts _ (nth_mem hP n) (f n)).2.2.1
  rw [Nat.mod_eq_of_lt this]; omega

theorem Follows.net_part (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (n r : Nat) (hr : r ≤ seg P len f n) :
    (net (turns s (t n) r)).natAbs ≤ 450 := by
  have hT := table_facts _ (nth_mem hP n) (f n)
  have hc := hT.2.2.2.1
  by_cases h1 : r ≤ ((nth P n).core (f n)).length
  · have := net_le (turns s (t n) r)
    rw [turns_length] at this; omega
  · obtain ⟨q, hq⟩ : ∃ q, r = ((nth P n).core (f n)).length + q := ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
    subst hq
    have hw := h.word n
    have hq : q ≤ len n := by unfold seg at hr; omega
    obtain ⟨z, hz⟩ : ∃ z, len n = q + z := ⟨len n - q, by omega⟩
    rw [hz, ← Nat.add_assoc, turns_add, wall_add, ← List.append_assoc] at hw
    have hw := (List.append_inj hw (by simp [turns_length, wall_length])).1
    rw [hw, net_append, net_wall]
    have b1 := zeta_bound _ (Nat.mod_lt ((nth P n).ext (f n) + q) (by decide : 0 < 32))
    have b2 := zeta_bound _ (Nat.mod_lt ((nth P n).ext (f n)) (by decide : 0 < 32))
    have := net_le ((nth P n).core (f n)); omega

theorem Follows.t_add (h : Follows s P t len f) (n k : Nat) : (t (n + k) : Int) = t n + sumN (fun j => (seg P len f j : Int)) n k := by
  induction k with
  | zero => simp [sumN]
  | succ k ih =>
    have := h.next (n + k)
    rw [sumN, ← Int.add_assoc, ← ih, ← Nat.add_assoc, this, Int.natCast_add]; rfl

theorem Follows.net_add (h : Follows s P t len f) (n k : Nat) :
    net (turns s (t n) (t (n + k) - t n)) = sumN (fun j => net (turns s (t j) (seg P len f j))) n k ∧ t n ≤ t (n + k) := by
  induction k with
  | zero => simp [sumN, turns, net]
  | succ k ih =>
    have h1 : t (n + (k + 1)) = t (n + k) + seg P len f (n + k) := h.next (n + k)
    refine ⟨?_, by omega⟩
    have h2 : t (n + (k + 1)) - t n = (t (n + k) - t n) + seg P len f (n + k) := by omega
    rw [h2, turns_add, net_append, ih.1, sumN, show t n + (t (n + k) - t n) = t (n + k) by omega]

theorem Follows.net_partial (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (n k : Nat) :
    ∀ r, r ≤ t (n + k) - t n → (net (turns s (t n) r)).natAbs ≤ 450 * k := by
  induction k with
  | zero => intro r hr; have : r = 0 := by simpa using hr
            subst this; simp [turns, net]
  | succ k ih =>
    intro r hr
    have h1 : t (n + (k + 1)) = t (n + k) + seg P len f (n + k) := h.next (n + k)
    have h0 := (h.net_add n k).2
    by_cases h2 : r ≤ t (n + k) - t n
    · exact Nat.le_trans (ih r h2) (Nat.mul_le_mul_left _ (Nat.le_succ _))
    · obtain ⟨q, hq⟩ : ∃ q, r = (t (n + k) - t n) + q := ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
      subst hq
      rw [turns_add, net_append, show t n + (t (n + k) - t n) = t (n + k) by omega]
      have h3 := ih _ (Nat.le_refl _)
      have h4 := h.net_part hP (n + k) q (by omega)
      omega

/-- black squares gained by the parts of one lap in two laps -/
def ringGain (P : List Part) : Int := lsum (P.map Part.gain)

theorem alt2 (h : Follows s P t len f) (n : Nat) : f (n + P.length + P.length) = f n := by
  rw [h.alt, h.alt, Bool.not_not]

/-- **Growth.**  Two laps gain `ringGain P` black squares and `lim B(t)/√t = ringGain P / 16`. -/
theorem growth_of_spiral {s : State} {P : List Part} (hu : Unit4 (hdg s)) (h : Spiral s P) {k0 : Nat} (hk : HasBlack k0 s) :
    GrowsLike (ringGain P).toNat s := by
  obtain ⟨hP, h4, t, len, f, h⟩ := h
  have hN := length_pos_of_corners h4
  generalize hN2 : P.length + P.length = M
  have hM : ∀ n, n + M = n + P.length + P.length := fun n => by omega
  -- the length of a double lap grows by 512
  have hseg : ∀ n, (seg P len f (n + M) : Int) - seg P len f n
      = 32 * (((nth P (n + 1)).speed - (nth P n).speed) + (if (nth P n).corner then 1 + (nth P n).speed else 0)) := by
    intro n
    have h1 := h.blocks_lap2 hP h4 hu n
    have e1 := h.phase n
    have e2 := h.phase (n + M)
    have en : nth P (n + M) = nth P n := by rw [hM, nth_add_len, nth_add_len]
    have en1 : nth P (n + M + 1) = nth P (n + 1) := by
      rw [show n + M + 1 = n + 1 + P.length + P.length by omega, nth_add_len, nth_add_len]
    have ef : f (n + M) = f n := by rw [hM, alt2 h]
    have ef1 : f (n + M + 1) = f (n + 1) := by
      rw [show n + M + 1 = n + 1 + P.length + P.length by omega, alt2 h]
    rw [en, en1, ef, ef1] at e2
    rw [← hM] at h1
    unfold blocks at h1
    rw [en, ef] at h1
    unfold seg
    rw [en, ef]
    have d1 := Nat.div_add_mod ((nth P n).ext (f n) + len n) 32
    have d2 := Nat.div_add_mod ((nth P n).ext (f n) + len (n + M)) 32
    cases hc : (nth P n).corner <;> rw [hc] at h1 <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 ⊢ <;> omega
  have hsum : ∀ n, sumN (fun j => (seg P len f (j + M) : Int) - seg P len f j) n M = 512 := by
    intro n
    rw [sumN_congr n M (g' := fun j => 32 * (((nth P (j + 1)).speed - (nth P j).speed) + (if (nth P j).corner then 1 + (nth P j).speed else 0)))
      (fun j => hseg (n + j)), sumN_mul, sumN_plus]
    have a1 := sumN_tele (fun j => (nth P j).speed) n M
    have a2 : nth P (n + M) = nth P n := by rw [hM, nth_add_len, nth_add_len]
    rw [a1, a2]
    have hcs : ∀ p ∈ table, (if p.corner then 1 + p.speed else 0) = 2 * (if p.corner then 1 else 0) := by decide +kernel
    rw [sumN_congr n M (g' := fun j => 2 * (if (nth P j).corner then 1 else 0)) (fun j => hcs _ (nth_mem hP _)), sumN_mul, ← hN2, sumN_add,
      sumN_ring P (fun p => if p.corner then 1 else 0) n, sumN_ring P (fun p => if p.corner then 1 else 0) (n + P.length), lsum_corners, h4]
    omega
  have hL : ∀ n, (t (n + M + M) : Int) - t (n + M) = (t (n + M) - t n) + 512 := by
    intro n
    have h1 := h.t_add n M
    have h2 := h.t_add (n + M) M
    have h3 : sumN (fun j => (seg P len f j : Int)) (n + M) M = sumN (fun j => (seg P len f (j + M) : Int)) n M := by
      have : ∀ k, sumN (fun j => (seg P len f j : Int)) (n + M) k = sumN (fun j => (seg P len f (j + M) : Int)) n k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [sumN, sumN, ih, show n + M + k = n + k + M by omega]
      exact this M
    have h4 := hsum n
    rw [sumN_sub] at h4
    omega
  have hmono : ∀ n k, t n ≤ t (n + k) := fun n k => (h.net_add n k).2
  generalize hL0 : t (0 + M) - t 0 = L
  have htm : ∀ m, t ((m + 1) * M) = t (m * M) + L + 512 * m := by
    intro m
    induction m with
    | zero => have := hmono 0 M; rw [Nat.zero_mul, show (0 + 1) * M = 0 + M by omega]; omega
    | succ m ih =>
      have h1 := hL (m * M)
      have h2 : m * M + M = (m + 1) * M := (Nat.succ_mul _ _).symm
      have h3 : (m + 1) * M + M = (m + 1 + 1) * M := (Nat.succ_mul _ _).symm
      rw [h2, h3] at h1
      omega
  -- the gain
  have hgain : ∀ m, net (turns s (t (m * M)) (L + 512 * m)) = ringGain P := by
    intro m
    have h1 := (h.net_add (m * M) M).1
    have h2 : m * M + M = (m + 1) * M := (Nat.succ_mul _ _).symm
    rw [h2, htm m, show t (m * M) + L + 512 * m - t (m * M) = L + 512 * m by omega] at h1
    rw [h1, sumN_congr (m * M) M (g' := fun j => net ((nth P j).w (f j)) + (zeta ((nth P (j + 1)).ent (f (j + 1))) - zeta ((nth P j).ent (f j))))
      (fun j => h.net_seg hP _), sumN_plus]
    have a1 := sumN_tele (fun j => zeta ((nth P j).ent (f j))) (m * M) M
    have a2 : nth P (m * M + M) = nth P (m * M) := by rw [hM, nth_add_len, nth_add_len]
    have a3 : f (m * M + M) = f (m * M) := by rw [hM, alt2 h]
    rw [a2, a3] at a1
    rw [a1, ← hN2, sumN_add]
    have a4 : sumN (fun j => net ((nth P j).w (f j))) (m * (P.length + P.length) + P.length) P.length
        = sumN (fun j => net ((nth P j).w (!f j))) (m * (P.length + P.length)) P.length := by
      have : ∀ k, sumN (fun j => net ((nth P j).w (f j))) (m * (P.length + P.length) + P.length) k
          = sumN (fun j => net ((nth P j).w (!f j))) (m * (P.length + P.length)) k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [sumN, sumN, ih, show m * (P.length + P.length) + P.length + k = m * (P.length + P.length) + k + P.length by omega,
            nth_add_len, h.alt]
      exact this _
    rw [a4, ← sumN_plus, sumN_congr _ _ (g' := fun j => (nth P j).gain) (fun j => by
      unfold Part.gain; cases f (m * (P.length + P.length) + j) <;> simp <;> omega), sumN_ring P Part.gain]
    simp [ringGain]
  have hpos : 0 ≤ ringGain P := by
    have hg : ∀ p ∈ table, 0 ≤ p.gain := by decide +kernel
    have : ∀ Q : List Part, (∀ p ∈ Q, p ∈ table) → 0 ≤ lsum (Q.map Part.gain) := by
      intro Q
      induction Q with
      | nil => intro _; simp [lsum]
      | cons p Q ih =>
        intro hQ
        have h1 := hg p (hQ p (List.mem_cons_self ..))
        have h2 := ih fun q hq => hQ q (List.mem_cons_of_mem _ hq)
        rw [List.map_cons, lsum]; omega
    exact this P hP
  refine growsLike_of_laps hk (ringGain P).toNat L (450 * M) (fun m => t (m * M)) htm (fun m => ?_) (fun m r hr => ?_)
  · rw [hgain]; omega
  · have h2 : m * M + M = (m + 1) * M := (Nat.succ_mul _ _).symm
    apply h.net_partial hP (m * M) M r
    rw [h2, htm m]; omega

end
end Langton
