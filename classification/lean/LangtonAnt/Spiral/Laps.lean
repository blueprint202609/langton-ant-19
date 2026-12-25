import LangtonAnt.Spiral.Laws
import LangtonAnt.Sym
/-! # Growth of a spiral whose double laps are given by runs of `V` and fixed words -/
set_option maxRecDepth 100000
namespace Langton

def rep : Nat → List Bool
  | 0 => []
  | n + 1 => V ++ rep n

def lapS (S : List (Nat × List Bool)) (m : Nat) : List Bool := S.flatMap fun g => rep (g.1 + m) ++ g.2

theorem net_V : net V = 0 := by decide

theorem rep_facts (n : Nat) : (rep n).length = 32 * n ∧ net (rep n) = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hV : V.length = 32 := by decide
    rw [rep, List.length_append, net_append, ih.1, ih.2, net_V, hV]
    exact ⟨by omega, rfl⟩

def pbound (w : List Bool) (C : Nat) : Prop := ∀ r, (net (w.take r)).natAbs ≤ C

theorem pbound_append {u v : List Bool} {C D : Nat} (hu : pbound u C) (hv : pbound v D) :
    pbound (u ++ v) (C + D) := by
  intro r
  rw [List.take_append, net_append]
  have h1 := hu r; have h2 := hv (r - u.length)
  omega

theorem pbound_len (w : List Bool) : pbound w w.length := by
  intro r
  have := net_le (w.take r)
  have h2 := List.length_take_le' r w
  omega

theorem pbound_rep (n : Nat) : pbound (rep n) 32 := by
  induction n with
  | zero => intro r; simp [rep, net]
  | succ n ih =>
    intro r
    rw [rep, List.take_append, net_append]
    have hV : V.length = 32 := by decide
    by_cases h : r ≤ 32
    · have h1 := pbound_len V r
      rw [hV] at h1 ⊢
      rw [show r - 32 = 0 by omega]; simp [net]; omega
    · rw [List.take_of_length_le (by omega), net_V, Int.zero_add]; exact ih _

theorem lapS_facts (S : List (Nat × List Bool)) (m : Nat) :
    (lapS S m).length = (lapS S 0).length + 32 * S.length * m ∧ net (lapS S m) = lsum (S.map fun g => net g.2)
    ∧ pbound (lapS S m) ((S.map fun g => g.2.length + 32).sum) := by
  induction S with
  | nil => exact ⟨by simp [lapS], rfl, fun r => by simp [lapS, net]⟩
  | cons g S ih =>
    have e : ∀ m, lapS (g :: S) m = (rep (g.1 + m) ++ g.2) ++ lapS S m := fun m => rfl
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [e, e, List.length_append, List.length_append, List.length_append, List.length_append, (rep_facts _).1, (rep_facts _).1, h1,
        List.length_cons, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_mul]
      omega
    · rw [e, net_append, net_append, (rep_facts _).2, h2, List.map_cons, lsum]; omega
    · rw [e, List.map_cons, List.sum_cons]
      have b := pbound_append (pbound_rep (g.1 + m)) (pbound_len g.2)
      rw [Nat.add_comm 32] at b
      exact pbound_append b h3

theorem growsLike_of_segs {s : State} {k0 : Nat} (h0 : HasBlack k0 s) (S : List (Nat × List Bool)) (hS : S.length = 16)
    (tm : Nat → Nat) (htm : ∀ m, tm (m + 1) = tm m + (lapS S m).length)
    (ht : ∀ m i (h : i < (lapS S m).length), turnAt s (tm m + i) = (lapS S m)[i]) (g : Nat)
    (hg : lsum (S.map fun g => net g.2) = g) : GrowsLike g s := by
  have hw : ∀ m, turns s (tm m) (lapS S m).length = lapS S m := by
    intro m
    apply List.ext_getElem (by simp [turns])
    intro i h1 h2
    simp only [turns, List.getElem_map, List.getElem_range]
    exact ht m i h2
  have hl : ∀ m, (lapS S m).length = (lapS S 0).length + 512 * m := by
    intro m; rw [(lapS_facts S m).1, hS]
  refine growsLike_of_laps h0 g (lapS S 0).length ((S.map fun g => g.2.length + 32).sum) tm (fun m => ?_) (fun m => ?_) (fun m n hn => ?_)
  · rw [htm, hl]; omega
  · rw [← hl, hw, (lapS_facts S m).2.1, hg]
  · have h1 := (lapS_facts S m).2.2 n
    rw [← hl] at hn
    obtain ⟨z, hz⟩ : ∃ z, (lapS S m).length = n + z := ⟨_, (Nat.add_sub_of_le hn).symm⟩
    have h2 := hw m
    rw [hz, turns_add] at h2
    have h3 : (lapS S m).take n = turns s (tm m) n := by
      conv => lhs; rw [← h2]
      rw [List.take_append_of_le_length (by simp [turns]), List.take_of_length_le (by simp [turns])]
    rwa [h3] at h1

/-- the constant does not depend on where the picture stands -/
theorem hasBlack_moveS {k : Nat} {s : State} (u v : Int) (h : HasBlack k (moveS u v s)) : HasBlack k s := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l.map fun p => (p.1 - u, p.2 - v), ?_, by simp [h2], fun a c => ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact h1.imp fun hne he => hne (by simp only [Prod.mk.injEq] at he; ext <;> omega)
  · have := h3 (a + u) (c + v)
    simp only [moveS, Int.add_sub_cancel] at this
    rw [this, List.mem_map]
    constructor
    · intro h; exact ⟨_, h, by simp [Int.add_sub_cancel]⟩
    · rintro ⟨p, hp, he⟩
      simp only [Prod.mk.injEq] at he
      have : p = (a + u, c + v) := by ext <;> simp only <;> omega
      rwa [← this]

theorem hasBlack_moveS' {k : Nat} {s : State} (u v : Int) (h : HasBlack k s) : HasBlack k (moveS u v s) := by
  apply hasBlack_moveS (-u) (-v)
  have : moveS (-u) (-v) (moveS u v s) = s := by
    apply State.ext'
    · intro a c; simp only [moveS]; congr 1 <;> omega
    all_goals simp only [moveS]; try omega
  rw [this]; exact h

theorem GrowsLike.move {g : Nat} {s : State} (u v : Int) (h : GrowsLike g (moveS u v s)) : GrowsLike g s := by
  intro q
  obtain ⟨T, h⟩ := h q
  refine ⟨T, fun t ht k hk => h t ht k ?_⟩
  rw [run_moveS]; exact hasBlack_moveS' u v hk

theorem hasBlack_rotS {k : Nat} {s : State} (h : HasBlack k s) : HasBlack k (rotS s) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l.map fun p => (p.2, -p.1), ?_, by simp [h2], fun a c => ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact h1.imp fun hne he => hne (by simp only [Prod.mk.injEq] at he; ext <;> omega)
  · have := h3 (-c) a
    simp only [rotS]
    rw [this, List.mem_map]
    constructor
    · intro h; exact ⟨_, h, by simp⟩
    · rintro ⟨p, hp, he⟩
      simp only [Prod.mk.injEq] at he
      have : p = (-c, a) := by ext <;> simp only <;> omega
      rwa [← this]

theorem GrowsLike.rot {g : Nat} {s : State} (h : GrowsLike g (rotS s)) : GrowsLike g s := by
  intro q
  obtain ⟨T, h⟩ := h q
  refine ⟨T, fun t ht k hk => h t ht k ?_⟩
  rw [run_rotS]; exact hasBlack_rotS hk

theorem hasBlack_startOf {l : List (Int × Int)} (h : l.Nodup) : HasBlack l.length (startOf l) :=
  ⟨l, h, rfl, fun a c => by show l.contains (a, c) = true ↔ _; rw [List.contains_iff_mem]⟩

theorem growsLike_lt_false {g g' : Nat} (hlt : g < g') {s s' : State} (h : GrowsLike g s) (h' : GrowsLike g' s') {k k' : Nat}
    (hk : HasBlack k s) (hk' : HasBlack k' s') {p p' : Nat} (ht : ∀ t, turnAt s (p + t) = turnAt s' (p' + t)) : False := by
  obtain ⟨T, h⟩ := h 8
  obtain ⟨T', h'⟩ := h' 8
  obtain ⟨k1, hk1, _⟩ := hk.run p
  obtain ⟨k1', hk1', _⟩ := hk'.run p'
  generalize hD : ((k1 : Int) - k1').natAbs = D
  generalize hG : g * g = G at *
  -- a late time
  obtain ⟨t, ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩ : ∃ t, T ≤ t ∧ T' ≤ t ∧ p ≤ t ∧ p' ≤ t ∧
      (2 * G + 1) * ((4096 * (D + 1)) * (4096 * (D + 1))) ≤ t ∧ 2048 * (D * D) ≤ t ∧ 8 * (G * p) + 1 ≤ t :=
    ⟨T + T' + p + p' + (2 * G + 1) * ((4096 * (D + 1)) * (4096 * (D + 1))) + 2048 * (D * D) + 8 * (G * p) + 1,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨b, hb, eb⟩ := hk1.run t
  obtain ⟨b', hb', eb'⟩ := hk1'.run t
  have e : turns (run p s) 0 t = turns (run p' s') 0 t := by
    apply List.map_congr_left; intro i _
    rw [turnAt_run, turnAt_run, Nat.zero_add]; exact ht i
  rw [e] at eb
  rw [← run_add] at hb hb'
  have a1 := h (p + t) (by omega) b hb
  have a2 := h' (p' + t) (by omega) b' hb'
  have hd : ((b : Int) - b').natAbs = D := by omega
  have eG : (g : Int) ^ 2 = (G : Int) := by rw [← hG, Int.natCast_mul]; grind
  have eG' : ((G : Int) + 1) ≤ (g' : Int) ^ 2 := by
    have : (g + 1) * (g + 1) ≤ g' * g' := Nat.mul_le_mul hlt hlt
    have h2 : (g + 1) * (g + 1) = g * g + 2 * g + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have h3 : (g' : Int) ^ 2 = ((g' * g' : Nat) : Int) := by rw [Int.natCast_mul]; grind
    rw [h3]; omega
  rw [eG] at a1
  generalize (g' : Int) ^ 2 = Q at *
  have eb2 : (b : Int) ^ 2 = ((b * b : Nat) : Int) := by rw [Int.natCast_mul]; grind
  have eb2' : (b' : Int) ^ 2 = ((b' * b' : Nat) : Int) := by rw [Int.natCast_mul]; grind
  rw [eb2] at a1; rw [eb2'] at a2
  -- products
  have m1 : (G : Int) * ((p + t : Nat) : Int) = ((G * p : Nat) : Int) + ((G * t : Nat) : Int) := by
    rw [← Int.natCast_mul, Nat.mul_add, Int.natCast_add]
  have m1' : G * p ≤ G * t := Nat.mul_le_mul_left _ ht3
  have m2 : ((G : Int) + 1) * ((p' + t : Nat) : Int) ≤ Q * ((p' + t : Nat) : Int) := Int.mul_le_mul_of_nonneg_right eG' (by omega)
  have m3 : ((G : Int) + 1) * ((p' + t : Nat) : Int) = ((G * p' : Nat) : Int) + ((G * t : Nat) : Int) + p' + t := by
    rw [Int.add_mul, ← Int.natCast_mul, Nat.mul_add, Int.natCast_add]; omega
  rw [m1] at a1
  -- `b` is small compared with `t`
  have c1 : b * b ≤ (2 * G + 1) * t := by
    have : (2 * G + 1) * t = 2 * (G * t) + t := by rw [Nat.add_mul, Nat.mul_assoc]; omega
    omega
  have c2 : b * (4096 * (D + 1)) ≤ t := by
    apply Nat.le_of_not_lt; intro hlt'
    generalize 4096 * (D + 1) = M at *
    have h1 : t * t < (b * M) * (b * M) := Nat.mul_self_lt_mul_self hlt'
    have h2 : (b * M) * (b * M) = (b * b) * (M * M) := by grind
    have h3 : (b * b) * (M * M) ≤ ((2 * G + 1) * t) * (M * M) := Nat.mul_le_mul_right _ c1
    have h4 : ((2 * G + 1) * t) * (M * M) = ((2 * G + 1) * (M * M)) * t := by grind
    have h5 : ((2 * G + 1) * (M * M)) * t ≤ t * t := Nat.mul_le_mul_right _ ht5
    omega
  have c3 : b * (4096 * (D + 1)) = 4096 * (D * b) + 4096 * b := by grind
  have c4 : (((b * b : Nat) : Int) - ((b' * b' : Nat) : Int)).natAbs ≤ 2 * (D * b) + D * D := by
    have h1 : ((b * b : Nat) : Int) - ((b' * b' : Nat) : Int) = ((b : Int) - b') * ((b : Int) + b') := by
      rw [Int.natCast_mul, Int.natCast_mul]; grind
    rw [h1, Int.natAbs_mul, hd]
    have h2 : ((b : Int) + b').natAbs ≤ 2 * b + D := by omega
    have h3 := Nat.mul_le_mul_left D h2
    rw [Nat.mul_add] at h3
    have h4 : D * (2 * b) = 2 * (D * b) := by grind
    omega
  generalize Q * ((p' + t : Nat) : Int) = QQ at *
  omega

/-- spirals that make the same turns from some time on have the same constant -/
theorem GrowsLike.unique_tail {g g' : Nat} {s s' : State} (h : GrowsLike g s) (h' : GrowsLike g' s') {k k' : Nat}
    (hk : HasBlack k s) (hk' : HasBlack k' s') {p p' : Nat} (ht : ∀ t, turnAt s (p + t) = turnAt s' (p' + t)) : g = g' := by
  rcases Nat.lt_trichotomy g g' with h1 | h1 | h1
  · exact (growsLike_lt_false h1 h h' hk hk' ht).elim
  · exact h1
  · exact (growsLike_lt_false h1 h' h hk' hk fun t => (ht t).symm).elim

end Langton
