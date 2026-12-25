import LangtonAnt.Basic
/-! # The number of black squares and its growth -/
namespace Langton

/-- turns to the right minus turns to the left -/
def net : List Bool → Int
  | [] => 0
  | b :: w => (if b then -1 else 1) + net w

theorem net_append (u v : List Bool) : net (u ++ v) = net u + net v := by
  induction u with
  | nil => simp [net]
  | cons b u ih => rw [List.cons_append, net, net, ih]; omega

theorem net_le (w : List Bool) : -(w.length : Int) ≤ net w ∧ net w ≤ w.length := by
  induction w with
  | nil => simp [net]
  | cons b w ih =>
    rw [net, List.length_cons]; cases b <;> simp <;> omega

/-- the turns made at the times `t, …, t + n - 1` -/
def turns (s : State) (t n : Nat) : List Bool := (List.range n).map fun i => turnAt s (t + i)

theorem turns_length (s t n) : (turns s t n).length = n := by simp [turns]

theorem turns_add (s : State) (t m n : Nat) : turns s t (m + n) = turns s t m ++ turns s (t + m) n := by
  simp only [turns, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _; simp only [Function.comp, Nat.add_assoc]

theorem turns_succ (s : State) (t n : Nat) : turns s t (n + 1) = turns s t n ++ [turnAt s (t + n)] := by
  rw [turns_add]; rfl

theorem HasBlack.step {k : Nat} {s : State} (h : HasBlack k s) :
    ∃ k', HasBlack k' (step s) ∧ (k' : Int) = k + (if turnAt s 0 then -1 else 1) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  have ht : turnAt s 0 = s.black s.x s.y := rfl
  rw [ht]
  cases hb : s.black s.x s.y
  · refine ⟨k + 1, ⟨(s.x, s.y) :: l, ?_, by simp [h2], fun a c => ?_⟩, by simp⟩
    · rw [List.nodup_cons]; refine ⟨fun hm => ?_, h1⟩
      rw [← h3, hb] at hm; cases hm
    · rw [step_black, List.mem_cons, Prod.mk.injEq]
      by_cases hz : a = s.x ∧ c = s.y
      · obtain ⟨rfl, rfl⟩ := hz; simp [hb]
      · simp [hz, h3]
  · have hm : (s.x, s.y) ∈ l := (h3 _ _).1 hb
    refine ⟨k - 1, ⟨l.erase (s.x, s.y), h1.erase _, by rw [List.length_erase_of_mem hm, h2], fun a c => ?_⟩, ?_⟩
    · rw [step_black, h1.mem_erase_iff, ← h3]
      by_cases hz : a = s.x ∧ c = s.y
      · obtain ⟨rfl, rfl⟩ := hz; simp [hb]
      · simp [hz]
    · have := List.length_pos_of_mem hm
      simp only [if_true]; omega

theorem HasBlack.run {k : Nat} {s : State} (h : HasBlack k s) (t : Nat) :
    ∃ k', HasBlack k' (run t s) ∧ (k' : Int) = k + net (turns s 0 t) := by
  induction t with
  | zero => exact ⟨k, h, by simp [turns, net]⟩
  | succ t ih =>
    obtain ⟨k', h1, h2⟩ := ih
    obtain ⟨k'', h3, h4⟩ := h1.step
    refine ⟨k'', by rw [run_succ]; exact h3, ?_⟩
    rw [turns_succ, net_append, h4, h2, turnAt_run]
    simp only [net]
    have e : 0 + t = t + 0 := by omega
    rw [e]; cases turnAt s (t + 0) <;> simp <;> omega

/-- `B(t)²/t` tends to `(g/16)²`, where `B(t)` is the number of black squares at time `t`; that is,
`lim B(t)/√t = g/16`.  In integers: for every `q`, from some time on `|256 B(t)² - g² t| ≤ t/q`. -/
def GrowsLike (g : Nat) (s : State) : Prop :=
  ∀ q : Nat, ∃ T, ∀ t, T ≤ t → ∀ k, HasBlack k (run t s) → (256 * (k : Int) ^ 2 - (g : Int) ^ 2 * t).natAbs * q ≤ t

theorem hasBlack_unique {k k' : Nat} {s : State} (h : HasBlack k s) (h' : HasBlack k' s) : k = k' := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨l', h1', h2', h3'⟩ := h'
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup h1 h1').2 fun z => by
    rw [show z = (z.1, z.2) from rfl, ← h3, ← h3']
  rw [← h2, ← h2', hp.length_eq]

theorem natAbs_le {a : Int} {b : Nat} (h1 : a ≤ b) (h2 : -a ≤ b) : a.natAbs ≤ b := by omega

theorem natAbs_mul_le {a b : Int} {A B : Nat} (h1 : a.natAbs ≤ A) (h2 : b.natAbs ≤ B) : (a * b).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul h1 h2

/-- Laps whose length grows by 512 and whose gain is `g` give the constant `g/16`. -/
theorem growsLike_of_laps {s : State} {k0 : Nat} (h0 : HasBlack k0 s) (g L C : Nat) (tm : Nat → Nat)
    (htm : ∀ m, tm (m + 1) = tm m + L + 512 * m) (hg : ∀ m, net (turns s (tm m) (L + 512 * m)) = g)
    (hC : ∀ m n, n ≤ L + 512 * m → (net (turns s (tm m) n)).natAbs ≤ C) : GrowsLike g s := by
  -- closed forms
  have hB : ∀ m, net (turns s 0 (tm m)) = net (turns s 0 (tm 0)) + g * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [htm, Nat.add_assoc, turns_add, net_append, ih, Nat.zero_add, hg]
      simp only [Int.natCast_add, Int.mul_add]; omega
  have hT : ∀ m, tm m + 256 * m = tm 0 + L * m + 256 * (m * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add]; omega
      have e2 : L * (m + 1) = L * m + L := Nat.mul_succ ..
      rw [htm, e1, e2]; omega
  have hle : ∀ m, m ≤ tm (m + 1) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih => rw [htm]; omega
  -- in which lap are we?
  have hfind : ∀ t, tm 0 ≤ t → ∃ m, tm m ≤ t ∧ t < tm (m + 1) := by
    intro t ht
    have : ∀ M, t < tm M → ∃ m, tm m ≤ t ∧ t < tm (m + 1) := by
      intro M
      induction M with
      | zero => intro h; omega
      | succ M ih =>
        intro h
        by_cases h' : tm M ≤ t
        · exact ⟨M, h', h⟩
        · exact ih (by omega)
    exact this (t + 1 + 1) (by have := hle (t + 1); omega)
  generalize hb0 : (net (turns s 0 (tm 0))).natAbs + k0 + C = D
  intro q
  -- `|256 B² - g² t| ≤ E (m + 1)`
  generalize hE : 256 * (D * (D + 2 * g)) + g * g * (tm 0 + L + 512) = E
  refine ⟨tm (q * E + 3), fun t ht k hk => ?_⟩
  have hmono : ∀ a b, a ≤ b → tm a ≤ tm b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [htm]; omega
  obtain ⟨m, hm1, hm2⟩ := hfind t (Nat.le_trans (hmono _ _ (Nat.zero_le _)) ht)
  have hmq : q * E + 3 ≤ m := by
    apply Nat.le_of_not_lt; intro hlt
    have := hmono _ _ (show m + 1 ≤ q * E + 3 by omega); omega
  obtain ⟨k', hk', hk2⟩ := h0.run t
  obtain rfl := hasBlack_unique hk hk'
  obtain ⟨r, rfl⟩ : ∃ r, t = tm m + r := ⟨t - tm m, by omega⟩
  have hr : r ≤ L + 512 * m := by rw [htm] at hm2; omega
  rw [turns_add, net_append, hB, Nat.zero_add] at hk2
  have hc := hC m r hr
  -- u = B - g m
  generalize hu : (k : Int) - g * m = u at *
  have hu1 : u.natAbs ≤ D := by omega
  have hu2 : (k : Int) = g * m + u := by omega
  have e1 : 256 * (k : Int) ^ 2 - (g : Int) ^ 2 * ((tm m + r : Nat) : Int)
      = 256 * (u * (u + 2 * (g * m))) + (g * g) * (256 * m - tm 0 - L * m - r) := by
    have hT' : ((tm m : Nat) : Int) = tm 0 + L * m + 256 * (m * m) - 256 * m := by
      have := hT m
      have h2 : ((tm m + 256 * m : Nat) : Int) = ((tm 0 + L * m + 256 * (m * m) : Nat) : Int) := by rw [this]
      simp only [Int.natCast_add, Int.natCast_mul] at h2
      omega
    rw [hu2, Int.natCast_add, hT']
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  have b1 : (u * (u + 2 * (g * m))).natAbs ≤ D * ((D + 2 * g) * (m + 1)) := by
    apply natAbs_mul_le hu1
    have h1 : (u + 2 * ((g : Int) * m)).natAbs ≤ D + 2 * (g * m) := by
      have : ((g : Int) * m) = ((g * m : Nat) : Int) := by simp
      rw [this]; omega
    apply Nat.le_trans h1
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega
  have b2 : (((g : Int) * g) * (256 * m - tm 0 - L * m - r)).natAbs ≤ (g * g) * ((tm 0 + L + 512) * (m + 1)) := by
    apply natAbs_mul_le (Nat.le_of_eq (by rw [Int.natAbs_mul]; rfl))
    have e3 : ((L : Int) * m) = ((L * m : Nat) : Int) := by simp
    rw [e3]
    have e4 : (tm 0 + L + 512) * (m + 1) = tm 0 * m + L * m + 512 * m + (tm 0 + L + 512) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    rw [e4]; omega
  have b3 : (256 * (k : Int) ^ 2 - (g : Int) ^ 2 * ((tm m + r : Nat) : Int)).natAbs ≤ E * (m + 1) := by
    rw [e1]
    have e5 : E * (m + 1) = 256 * (D * ((D + 2 * g) * (m + 1))) + (g * g) * ((tm 0 + L + 512) * (m + 1)) := by
      rw [← hE, Nat.add_mul]; simp only [Nat.mul_assoc]
    rw [e5]; omega
  have b4 : E * (m + 1) * q ≤ tm m := by
    have h1 := hT m
    have h2 : E * (m + 1) * q = (q * E) * m + q * E := by
      rw [Nat.mul_comm, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    have h3 : (q * E + 3) * m ≤ m * m := Nat.mul_le_mul_right m hmq
    rw [Nat.add_mul] at h3
    have h4 : q * E ≤ m := by omega
    rw [h2]; omega
  exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right q b3) b4) (Nat.le_add_right _ _)

end Langton
