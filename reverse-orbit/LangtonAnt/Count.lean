import LangtonAnt.Critical
/-! # The reverse orbit with labels, and two counters: all black squares, and those whose label is not in `G` -/
set_option maxRecDepth 100000
namespace Langton

/-- the label is not in `G` -/
def bad (G : Nat) (e : Nat × Nat) : Bool := !(Nat.beq (Nat.land 1 (Nat.shiftRight G e.2)) 1)

noncomputable def updC (G p l N : Nat) (lab : List (Nat × Nat)) (c b : Nat) (k : List (Nat × Nat) → Nat → Nat → Bool) : Bool :=
  cond (Nat.beq (Nat.land 1 (Nat.shiftRight N p)) 1)
    (List.rec (motive := fun _ => List (Nat × Nat) → Bool) (fun _ => false)
      (fun e tl ih acc => cond (Nat.beq e.1 p) (k (List.reverseAux acc tl) (Nat.pred c) (cond (bad G e) (Nat.pred b) b)) (ih (e :: acc))) lab [])
    (k ((p, l) :: lab) (Nat.succ c) (cond (bad G (p, l)) (Nat.succ b) b))

theorem updC_spec {G p l N lab c b k} (h : updC G p l N lab c b k = true) (hc : c = lab.length) (hb : b = lab.countP (bad G)) :
    (N.testBit p = true ∧ ∃ lab' l', lab.Perm ((p, l') :: lab') ∧ k lab' lab'.length (lab'.countP (bad G)) = true) ∨
    (N.testBit p = false ∧ k ((p, l) :: lab) ((p, l) :: lab).length (((p, l) :: lab).countP (bad G)) = true) := by
  unfold updC at h
  rw [land_one] at h
  cases hN : N.testBit p
  · rw [hN] at h
    have h : k ((p, l) :: lab) (Nat.succ c) (cond (bad G (p, l)) (Nat.succ b) b) = true := h
    refine Or.inr ⟨rfl, ?_⟩
    rw [List.length_cons, List.countP_cons, ← hc, ← hb]
    cases hg : bad G (p, l) <;> rw [hg] at h <;> simpa using h
  · rw [hN] at h
    refine Or.inl ⟨rfl, ?_⟩
    have key : ∀ (tl acc : List (Nat × Nat)), lab = List.reverseAux acc tl →
        List.rec (motive := fun _ => List (Nat × Nat) → Bool) (fun _ => false)
          (fun e tl ih acc => cond (Nat.beq e.1 p) (k (List.reverseAux acc tl) (Nat.pred c) (cond (bad G e) (Nat.pred b) b)) (ih (e :: acc))) tl acc = true →
        ∃ lab' l', lab.Perm ((p, l') :: lab') ∧ k lab' lab'.length (lab'.countP (bad G)) = true := by
      intro tl
      induction tl with
      | nil => intro acc _ h2; cases h2
      | cons e tl ih =>
        intro acc h0 h2
        have h2 : cond (Nat.beq e.1 p) (k (List.reverseAux acc tl) (Nat.pred c) (cond (bad G e) (Nat.pred b) b)) _ = true := h2
        cases hb' : Nat.beq e.1 p
        · rw [hb'] at h2; exact ih (e :: acc) h0 h2
        · rw [hb'] at h2
          have he := Nat.eq_of_beq_eq_true hb'
          have hp : lab.Perm ((p, e.2) :: List.reverseAux acc tl) := by
            rw [h0, List.reverseAux_eq, List.reverseAux_eq, ← he]; exact List.perm_middle
          refine ⟨_, e.2, hp, ?_⟩
          have h2 : k (List.reverseAux acc tl) (Nat.pred c) (cond (bad G e) (Nat.pred b) b) = true := h2
          have l1 := hp.length_eq
          have l2 := hp.countP_eq (bad G)
          rw [List.length_cons] at l1
          rw [List.countP_cons] at l2
          have hge : bad G (p, e.2) = bad G e := rfl
          rw [hge] at l2
          have e1 : Nat.pred c = (List.reverseAux acc tl).length := by rw [hc, l1]; rfl
          have e2 : cond (bad G e) (Nat.pred b) b = (List.reverseAux acc tl).countP (bad G) := by
            rw [hb, l2]; cases bad G e <;> simp
          rw [e1, e2] at h2; exact h2
    exact key lab [] rfl h

/-- follow the reverse orbit for `m` steps; `f n c b` is asked at every step -/
noncomputable def scanC (W G : Nat) (f : Nat → Nat → Nat → Bool) (m : Nat) : Nat → List (Nat × Nat) → Nat → Nat → K :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat) → Nat → Nat → K) (fun n _ c b _ _ _ _ => f n c b)
    (fun _ ih n lab c b d1 d0 N p => cond (f n c b) (cond (safe W p)
      (updC G p (Nat.succ n) N lab c b (fun lab' c' b' => sim W 1 (ih (Nat.succ n) lab' c' b') d1 d0 N p)) false) false) m

theorem scanC_spec {W : Nat} {o r : Int} {t0 G f} (m : Nat) : ∀ {n lab d1 d0 N p}, Rel W o r 0 d1 d0 N p (run n t0) →
    Lab W o r t0 n lab → scanC W G f m n lab lab.length (lab.countP (bad G)) d1 d0 N p = true →
    ∀ i, n ≤ i → i ≤ n + m → ∃ lab', Lab W o r t0 i lab' ∧ f i lab'.length (lab'.countP (bad G)) = true := by
  induction m with
  | zero =>
    intro n lab d1 d0 N p _ hl h i h1 h2
    obtain rfl : i = n := by omega
    exact ⟨lab, hl, h⟩
  | succ m ih =>
    intro n lab d1 d0 N p hr hl h i h1 h2
    have h : cond (f n lab.length (lab.countP (bad G))) (cond (safe W p)
      (updC G p (Nat.succ n) N lab lab.length (lab.countP (bad G)) (fun lab' c' b' => sim W 1 (scanC W G f m (Nat.succ n) lab' c' b') d1 d0 N p)) false) false = true := h
    cases hf : f n lab.length (lab.countP (bad G))
    · rw [hf] at h; cases h
    rw [hf] at h
    have h : cond (safe W p) _ false = true := h
    cases hs : safe W p
    · rw [hs] at h; cases h
    rw [hs, cond_true] at h
    by_cases hi : i = n
    · subst hi; exact ⟨lab, hl, hf⟩
    have hr32 := hr.safe hs
    have hnext : ∀ lab', Lab W o r t0 (n + 1) lab' →
        sim W 1 (scanC W G f m (Nat.succ n) lab' lab'.length (lab'.countP (bad G))) d1 d0 N p = true →
        ∃ lab', Lab W o r t0 i lab' ∧ f i lab'.length (lab'.countP (bad G)) = true := by
      intro lab' hl' hs'
      obtain ⟨_, _, _, _, r1, r2⟩ := sim_spec 1 (m := 0) (hr32.mono (by omega)) hs'
      rw [← run_add] at r1
      exact ih r1 hl' r2 i (by omega) (by omega)
    rcases updC_spec h rfl rfl with ⟨_, lab', l', hp, h'⟩ | ⟨hw, h'⟩
    · exact hnext lab' (hl.remove hr.decode hp) h'
    · refine hnext _ (hl.add hr.decode fun e he heq => ?_) h'
      have h3 := (hl.mem (run n t0).x (run n t0).y).2 ⟨e, he, by rw [heq, hr.decode]⟩
      rw [hr.read, hw] at h3; cases h3

/-- the numbers in the list as bits -/
def bitsOf (l : List Nat) : Nat := l.foldr (fun x a => Nat.lor a (Nat.shiftLeft 1 x)) 0

theorem mem_of_bitsOf {l : List Nat} {i : Nat} (h : (bitsOf l).testBit i = true) : i ∈ l := by
  induction l with
  | nil => rw [show bitsOf [] = 0 from rfl, Nat.zero_testBit] at h; cases h
  | cons x l ih =>
    have h : ((bitsOf l) ||| (1 <<< x)).testBit i = true := h
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_self ..

theorem good_of_countP {G : Nat} {lab : List (Nat × Nat)} (h : lab.countP (bad G) = 0) : ∀ e ∈ lab, G.testBit e.2 = true := by
  intro e he
  rw [List.countP_eq_zero] at h
  have := h e he
  simp only [bad, land_one] at this
  cases hb : G.testBit e.2
  · rw [hb] at this; exact (this rfl).elim
  · rfl

end Langton
