import LangtonAnt.Design.Ring
/-! # Every ring of parts that satisfies the conditions 2 and 3 has a design -/
set_option maxRecDepth 100000
namespace Langton.Design

/-! ### Theorem 4, for a given design -/

/-- the first lap of a design as a word: the walls and the words of the parts `1, …, m` -/
def lapWord (P : List Part) (f : Nat → Bool) (b : Nat → Int) : Nat → List Bool
  | 0 => []
  | m + 1 => lapWord P f b m ++ (vs (b m).toNat ++ (nth P (m + 1)).w (f (m + 1)))

/-- A design that closes up, whose walls all have at least 9 blocks and whose opposite sides are more than 24 squares apart
is a spiral that goes on for ever, and there is a finite board on which the ant follows it from the start on
(beginning three blocks behind part `0`). -/
theorem design_spiral {P : List Part} {f : Nat → Bool} {b : Nat → Int} (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hO : Ordered P)
    (hb : ∀ i, i < P.length → 9 ≤ b i) (hcl : (place P f b P.length).1 = ⟨2, (nth P 0).sh (f 0)⟩)
    (hap : ∀ i j, i < P.length → j < P.length → (place P f b j).2 = (place P f b i).2.mul ⟨-1, 0⟩ → 24 < outw P f b i + outw P f b j) :
    ∃ s, Unit4 (hdg s) ∧ (∃ k, HasBlack k s) ∧ Spiral s P ∧
      vs 3 ++ turns s 0 (lapWord P f b (P.length - 1)).length = lapWord P f b (P.length - 1) ++ vs 3 := by
  have hN : 0 < P.length := by
    apply Nat.pos_of_ne_zero; intro h
    have : P = [] := List.eq_nil_of_length_eq_zero h
    subst this; cases h4
  have h := ring_ok hP hN h4 hO hb hcl hap
  refine ⟨(ring P f b).start 0, h.gu 1, h.start_fin 0, ?_, ?_⟩
  · refine h.spiral (h.start_inv 0) (P := P) rfl hP h4 (P.length - 1) fun n => ?_
    show nth P n = (dd P (n + (P.length - 1) + 1)).p
    rw [(dd_spec hP _).2, show n + (P.length - 1) + 1 = n + P.length by omega, nth_add_len]
  · have key : ∀ m, m < P.length → vs 3 ++ turns ((ring P f b).start 0) 0 ((ring P f b).tm m) = lapWord P f b m ++ vs 3 ∧
        (ring P f b).tm m = (lapWord P f b m).length := by
      intro m
      induction m with
      | zero => intro _; exact ⟨rfl, rfl⟩
      | succ m ih =>
        intro hm
        obtain ⟨i1, i2⟩ := ih (by omega)
        have hBm : (ring P f b).B m = (b m).toNat := by
          show (bb P f b m).toNat = _; rw [bb_low (by omega)]
        have hw : ((ring P f b).d (m + 1)).p.w ((ring P f b).f (m + 1)) = (nth P (m + 1)).w (f (m + 1)) := by
          show (dd P (m + 1)).p.w (ff P f (m + 1)) = _
          rw [(dd_spec hP _).2, ff_low hm]
        have h9 := hb m (by omega)
        have hst : (ring P f b).stage m = vs ((b m).toNat - 3) ++ (nth P (m + 1)).w (f (m + 1)) ++ vs 3 := by
          unfold Rg.stage; rw [hBm, hw]
        constructor
        · rw [Rg.tm, turns_add, Nat.zero_add, h.all_turns (h.start_inv 0) m, ← List.append_assoc, i1, hst, lapWord,
            show (b m).toNat = 3 + ((b m).toNat - 3) by omega, vs_add, show 3 + ((b m).toNat - 3) - 3 = (b m).toNat - 3 by omega]
          simp only [List.append_assoc]
        · rw [Rg.tm, i2, hst, lapWord]
          simp only [List.length_append, vs_len]; omega
    have := key (P.length - 1) (by omega)
    rw [← this.2]; exact this.1

/-! ### Walls that close a given ring -/

section
variable {P : List Part} (hP : ∀ p ∈ P, p ∈ table)
include hP

theorem place_dir (f b b') : ∀ n, (place P f b n).2 = (place P f b' n).2
  | 0 => rfl
  | n + 1 => by rw [(place_step hP f b n).1, (place_step hP f b' n).1, place_dir f b b' n]

/-- one wall made longer -/
theorem place_longer (f : Nat → Bool) (b : Nat → Int) (i : Nat) (a : Int) (n : Nat) (hi : i < n) :
    (place P f (fun j => if j = i then b j + a else b j) n).1 = (place P f b n).1.add ((place P f b (i + 1)).2.mul ⟨0, 4 * a⟩) := by
  generalize hb' : (fun j => if j = i then b j + a else b j) = b'
  have h1 : (place P f b' (i + 1)).1 = (place P f b (i + 1)).1.add ((place P f b (i + 1)).2.mul ⟨0, 4 * a⟩) := by
    have e : place P f b' i = place P f b i := place_congr _ fun j hj => ⟨rfl, by rw [← hb']; exact if_neg (by omega)⟩
    have e2 : b' i = b i + a := by rw [← hb']; exact if_pos rfl
    simp only [place, e, e2]
    apply Pt.ext' <;> simp only [Pt.add, Pt.mul] <;> grind
  obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - (i + 1), by omega⟩
  clear hi
  induction k with
  | zero => exact h1
  | succ k ih =>
    have e2 : b' (i + 1 + k) = b (i + 1 + k) := by rw [← hb']; exact if_neg (by omega)
    have e3 := place_dir hP f b' b (i + 1 + k)
    rw [← Nat.add_assoc]
    have r : ∀ c m, (place P f c (m + 1)).1 = ((place P f c m).1.add ((place P f c m).2.mul (disp ((nth P m).w (f m))))).add
      (((place P f c m).2.mul (rotn ((nth P m).w (f m)))).mul ⟨0, 4 * c m⟩) := fun _ _ => rfl
    rw [r b', r b, ih, e2, e3]
    apply Pt.ext' <;> simp only [Pt.add] <;> omega

/-- modulo 4 the walls do not matter -/
theorem place_charge (b : Nat → Int) : ∀ n, n ≤ P.length → ∃ u v : Int, charge P ⟨1, 0⟩ =
    ((place P (fun _ => false) b n).1.add (charge (P.drop n) (place P (fun _ => false) b n).2)).add ⟨4 * u, 4 * v⟩
  | 0, _ => ⟨0, 0, by rw [List.drop_zero]; apply Pt.ext' <;> simp [Pt.add, place]⟩
  | n + 1, hn => by
    obtain ⟨u, v, h⟩ := place_charge b n (by omega)
    have hn' : n < P.length := by omega
    have e1 : nth P n = P[n] := by
      unfold nth; rw [Nat.mod_eq_of_lt hn', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn']; rfl
    rw [List.drop_eq_getElem_cons hn', charge, ← e1] at h
    have hu := unit_place P (fun _ => false) b (n + 1)
    have r : (place P (fun _ => false) b (n + 1)).1 = ((place P (fun _ => false) b n).1.add ((place P (fun _ => false) b n).2.mul (disp ((nth P n).w false)))).add
      ((place P (fun _ => false) b (n + 1)).2.mul ⟨0, 4 * b n⟩) := rfl
    have r2 : (place P (fun _ => false) b n).2.mul (rotn ((nth P n).w false)) = (place P (fun _ => false) b (n + 1)).2 := rfl
    rw [r2] at h
    rw [h, r]
    generalize (place P (fun _ => false) b (n + 1)).2 = g at *
    refine ⟨u + g.y * b n, v - g.x * b n, ?_⟩
    apply Pt.ext' <;> simp only [Pt.add, Pt.mul] <;> grind

theorem cc_bound (h4 : nCorners P = 4) (n k : Nat) (hk : k ≤ P.length) : 0 ≤ cc P n k ∧ cc P n k ≤ 4 := by
  have h0 : ∀ n k, 0 ≤ cc P n k := by
    intro n k
    unfold cc
    induction k with
    | zero => exact Int.le_refl _
    | succ k ih => rw [sumN]; cases (nth P (n + k)).corner <;> simp <;> omega
  have h1 := cc_lap h4 n
  obtain ⟨l, hl⟩ : ∃ l, P.length = k + l := ⟨P.length - k, by omega⟩
  have h2 := h0 (n + k) l
  have h3 := h0 n k
  rw [hl] at h1
  unfold cc at h1 h2 h3 ⊢
  rw [sumN_add] at h1; omega

/-- opposite sides are far apart when the walls are long -/
theorem outw_apart (f : Nat → Bool) (b : Nat → Int) (M : Int) (hM : ∀ i, M ≤ b i) (hM0 : 0 ≤ M) (n : Nat) : ∀ k,
    (cc P n k = 0 → outw P f b (n + k) ≤ outw P f b n) ∧
    (cc P n k = 1 → -outw P f b n + 4 * M ≤ alongw P f b (n + k)) ∧
    (cc P n k = 2 → -outw P f b n + 4 * M - 12 * k ≤ outw P f b (n + k)) ∧ 0 ≤ cc P n k
  | 0 => ⟨(fun _ => Int.le_refl _), (fun h => absurd (show (0 : Int) = 1 from h) (by decide)), (fun h => absurd (show (0 : Int) = 2 from h) (by decide)), Int.le_refl _⟩
  | k + 1 => by
    obtain ⟨i0, i1, i2, i3⟩ := outw_apart f b M hM hM0 n k
    obtain ⟨_, s0, s1⟩ := place_step hP f b (n + k)
    obtain ⟨d1, d2, d3, _⟩ := dd_num hP (n + k)
    have d3 := d3 (f (n + k))
    have hb := hM (n + k)
    have e : cc P n (k + 1) = cc P n k + if (nth P (n + k)).corner then 1 else 0 := rfl
    rw [e, ← Nat.add_assoc]
    generalize cc P n k = c at *
    cases hc : (nth P (n + k)).corner
    · have := s0 hc
      simp only [Bool.false_eq_true, if_false]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, by omega⟩
      · have := i0 (by omega); omega
      · have := i1 (by omega); omega
      · have := i2 (by omega); omega
    · have := s1 hc
      simp only [if_true]
      refine ⟨fun h => by omega, fun h => ?_, fun h => ?_, by omega⟩
      · have := i0 (by omega); omega
      · have := i1 (by omega); omega

/-- the wall behind a corner with a given heading -/
theorem corner_dir (h4 : nCorners P = 4) (f : Nat → Bool) (b : Nat → Int) (c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ 4) :
    ∃ i, i < P.length ∧ (place P f b (i + 1)).2 = ipow c := by
  have h3 := cc_lap h4 0
  -- the first index at which `c` corners have been passed
  have key : ∀ m, (c : Int) ≤ cc P 0 m → ∃ i, i < m ∧ cc P 0 (i + 1) = c := by
    intro m
    induction m with
    | zero => intro h; have : cc P 0 0 = 0 := rfl; omega
    | succ m ih =>
      intro h
      by_cases h' : (c : Int) ≤ cc P 0 m
      · obtain ⟨i, a, b⟩ := ih h'; exact ⟨i, by omega, b⟩
      · refine ⟨m, by omega, ?_⟩
        have e : cc P 0 (m + 1) = cc P 0 m + if (nth P (0 + m)).corner then 1 else 0 := rfl
        cases hc : (nth P (0 + m)).corner <;> rw [hc] at e <;> simp only [Bool.false_eq_true, if_false, if_true] at e <;> omega
  obtain ⟨i, a1, a2⟩ := key P.length (by omega)
  obtain ⟨c', e1, e2⟩ := place_turn hP f b 0 (i + 1)
  obtain rfl : c' = c := by omega
  rw [Nat.zero_add] at e2
  refine ⟨i, a1, ?_⟩
  rw [e2]; show (⟨1, 0⟩ : Pt).mul _ = _
  apply Pt.ext'
  · show 1 * (ipow c').x - 0 * (ipow c').y = _; omega
  · show 1 * (ipow c').y + 0 * (ipow c').x = _; omega

/-- walls that close the ring -/
theorem closing_walls (h4 : nCorners P = 4) (hC : Closes P) (M : Int) :
    ∃ b : Nat → Int, (∀ i, M ≤ b i) ∧ (place P (fun _ => false) b P.length).1 = ⟨2, (nth P 0).sh false⟩ := by
  -- lengthen one of two opposite walls
  have step : ∀ (b : Nat → Int) (g : Pt) (hu : ∃ c, 1 ≤ c ∧ c ≤ 4 ∧ g = ipow c), (∀ i, M ≤ b i) → ∀ a : Int, 0 ≤ a → ∃ b' : Nat → Int, (∀ i, M ≤ b' i) ∧
      (place P (fun _ => false) b' P.length).1 = (place P (fun _ => false) b P.length).1.add (g.mul ⟨0, 4 * a⟩) := by
    rintro b g ⟨c, h1, h2, rfl⟩ hb a ha
    obtain ⟨i, e1, e2⟩ := corner_dir hP h4 (fun _ => false) b c h1 h2
    refine ⟨fun j => if j = i then b j + a else b j, fun j => ?_, ?_⟩
    · have := hb j; dsimp only; split <;> omega
    · rw [place_longer hP _ b i a _ e1, e2]
  have step2 : ∀ (b : Nat → Int), (∀ i, M ≤ b i) → ∀ u v : Int, ∃ b' : Nat → Int, (∀ i, M ≤ b' i) ∧
      (place P (fun _ => false) b' P.length).1 = (place P (fun _ => false) b P.length).1.add ⟨4 * u, 4 * v⟩ := by
    intro b hb u v
    obtain ⟨b1, h1, h2⟩ : ∃ b' : Nat → Int, (∀ i, M ≤ b' i) ∧
      (place P (fun _ => false) b' P.length).1 = (place P (fun _ => false) b P.length).1.add ⟨4 * u, 0⟩ := by
      by_cases hu : 0 ≤ u
      · obtain ⟨b', a1, a2⟩ := step b _ ⟨3, by omega, by omega, rfl⟩ hb u hu
        exact ⟨b', a1, by rw [a2]; congr 1; apply Pt.ext' <;> simp [ipow, Pt.mul] <;> omega⟩
      · obtain ⟨b', a1, a2⟩ := step b _ ⟨1, by omega, by omega, rfl⟩ hb (-u) (by omega)
        exact ⟨b', a1, by rw [a2]; congr 1; apply Pt.ext' <;> simp [ipow, Pt.mul] <;> omega⟩
    obtain ⟨b2, h3, h4⟩ : ∃ b' : Nat → Int, (∀ i, M ≤ b' i) ∧
      (place P (fun _ => false) b' P.length).1 = (place P (fun _ => false) b1 P.length).1.add ⟨0, 4 * v⟩ := by
      by_cases hv : 0 ≤ v
      · obtain ⟨b', a1, a2⟩ := step b1 _ ⟨4, by omega, by omega, rfl⟩ h1 v hv
        exact ⟨b', a1, by rw [a2]; congr 1; apply Pt.ext' <;> simp [ipow, Pt.mul] <;> omega⟩
      · obtain ⟨b', a1, a2⟩ := step b1 _ ⟨2, by omega, by omega, rfl⟩ h1 (-v) (by omega)
        exact ⟨b', a1, by rw [a2]; congr 1; apply Pt.ext' <;> simp [ipow, Pt.mul] <;> omega⟩
    refine ⟨b2, h3, ?_⟩
    rw [h4, h2]; apply Pt.ext' <;> simp only [Pt.add] <;> omega
  obtain ⟨u, v, h⟩ := place_charge hP (fun _ => M) P.length (Nat.le_refl _)
  rw [List.drop_length, charge] at h
  obtain ⟨c1, c2⟩ := hC
  have hsh := ((dd_num hP 0).2.2.2.1 false).1
  obtain ⟨b, h1, h2⟩ := step2 (fun _ => M) (fun _ => Int.le_refl _) (u + (2 - (charge P ⟨1, 0⟩).x) / 4) (v + ((nth P 0).sh false - (charge P ⟨1, 0⟩).y) / 4)
  refine ⟨b, h1, ?_⟩
  rw [h2]
  rw [h] at c1 c2 ⊢
  apply Pt.ext' <;> simp only [Pt.add] at * <;> omega

end

/-- **Every ring of parts of the table with four corners that satisfies the conditions 2 (it closes modulo 4) and 3 (order of the
speeds) is the ring of a spiral that starts from a finite board and goes on for ever.** -/
theorem spiral_exists {P : List Part} (hP : ∀ p ∈ P, p ∈ table) (h4 : nCorners P = 4) (hC : Closes P) (hO : Ordered P) :
    ∃ s, Unit4 (hdg s) ∧ (∃ k, HasBlack k s) ∧ Spiral s P := by
  obtain ⟨b, h1, h2⟩ := closing_walls hP h4 hC (3 * P.length + 9)
  obtain ⟨s, a1, a2, a3, _⟩ := design_spiral (f := fun _ => false) (b := b) hP h4 hO (fun i _ => by have := h1 i; omega) h2 (by
    have key : ∀ i j, i < j → j < P.length → (place P (fun _ => false) b j).2 = (place P (fun _ => false) b i).2.mul ⟨-1, 0⟩ →
        24 < outw P (fun _ => false) b i + outw P (fun _ => false) b j := by
      intro i j hij hj e
      obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      obtain ⟨c, e1, e2⟩ := place_turn hP (fun _ => false) b i k
      have hc := cc_bound hP h4 i k (by omega)
      rw [e] at e2
      have e3 := mul_inj (unit_place _ _ _ i) e2
      have : c = 2 := by
        have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact absurd e3 (by decide)
        · exact absurd e3 (by decide)
        · rfl
        · exact absurd e3 (by decide)
        · exact absurd e3 (by decide)
      subst this
      have := (outw_apart hP (fun _ => false) b _ h1 (by omega) i k).2.2.1 e1.symm
      omega
    intro i j hi hj e
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact key i j h hj e
    · subst h
      have hu := unit_place P (fun _ => false) b i
      have : (place P (fun _ => false) b i).2.mul ⟨1, 0⟩ = (place P (fun _ => false) b i).2.mul ⟨-1, 0⟩ := by rw [mul_one']; exact e
      exact absurd (mul_inj hu this) (by decide)
    · rw [Int.add_comm]
      refine key j i h hi ?_
      rw [e, mul_assoc']; exact (mul_one' _).symm)
  exact ⟨s, a1, a2, a3⟩

end Langton.Design
