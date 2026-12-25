import LangtonAnt.Defs
/-! General facts about `step`, `run`, `back`. -/
namespace Langton

theorem State.ext' {s t : State} (hb : ∀ a c, s.black a c = t.black a c) (hx : s.x = t.x) (hy : s.y = t.y)
    (hdx : s.dx = t.dx) (hdy : s.dy = t.dy) : s = t := by
  cases s; cases t
  simp only [State.mk.injEq] at *
  exact ⟨funext fun a => funext fun c => hb a c, hx, hy, hdx, hdy⟩

theorem run_succ (n : Nat) : ∀ s, run (n + 1) s = step (run n s) := by
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; rw [run, ih]; rfl

theorem run_add (m n : Nat) : ∀ s, run (m + n) s = run n (run m s) := by
  induction m with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ m ih => intro s; rw [Nat.succ_add, run, ih]; rfl

theorem turnAt_run (m t : Nat) (s : State) : turnAt (run m s) t = turnAt s (m + t) := by
  simp only [turnAt, run_add]

theorem highway_run {m : Nat} {s : State} (h : Highway (run m s)) : Highway s := by
  obtain ⟨N, h⟩ := h
  refine ⟨m + N, fun t => ?_⟩
  rw [Nat.add_assoc, ← turnAt_run]; exact h t

/-! ### `back` is the inverse of `step` -/

theorem step_back (s : State) : step (back s) = s := by
  apply State.ext'
  · intro a c
    show (if a = s.x - s.dx ∧ c = s.y - s.dy then _ else _) = _
    simp only [back]
    by_cases h : a = s.x - s.dx ∧ c = s.y - s.dy
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp [h]
  all_goals
    simp only [step, back]
    cases h : s.black (s.x - s.dx) (s.y - s.dy) <;> simp <;> omega

theorem back_step (s : State) : back (step s) = s := by
  apply State.ext'
  · intro a c
    have e1 : (step s).x - (step s).dx = s.x := by simp only [step]; omega
    have e2 : (step s).y - (step s).dy = s.y := by simp only [step]; omega
    show (if a = (step s).x - (step s).dx ∧ c = (step s).y - (step s).dy then _ else _) = _
    simp only [e1, e2]
    by_cases h : a = s.x ∧ c = s.y
    · obtain ⟨rfl, rfl⟩ := h; simp [step]
    · simp [h, step]
  all_goals
    simp only [step, back]
    have e1 : ∀ z : Int, s.x + z - z = s.x := by intro z; omega
    have e2 : ∀ z : Int, s.y + z - z = s.y := by intro z; omega
    simp only [e1, e2]
    try (cases s.black s.x s.y <;> simp)

theorem run_rev (n : Nat) (s : State) : run n (rev n s) = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, rev, step_back, ih]

theorem rev_run (n : Nat) (s : State) : rev n (run n s) = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : ∀ k t, rev (k + 1) t = rev k (back t) := by
      intro k; induction k with
      | zero => intro t; rfl
      | succ k ih => intro t; rw [rev, ih]; rfl
    rw [this, run_succ, back_step, ih]

theorem rev_add (m n : Nat) (s : State) : rev (m + n) s = rev n (rev m s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, rev, ih]; rfl

theorem run_rev_le {j n : Nat} (h : j ≤ n) (s : State) : run (n - j) (rev n s) = rev j s := by
  have : n = j + (n - j) := by omega
  conv => lhs; rw [this, rev_add]
  have e : j + (n - j) - j = n - j := by omega
  rw [e, run_rev]

/-- the square painted by the `(n+1)`-st inverse step is where the ant stands afterwards -/
theorem step_black (s : State) (a c : Int) :
    (step s).black a c = if a = s.x ∧ c = s.y then !(s.black a c) else s.black a c := by
  by_cases h : a = s.x ∧ c = s.y
  · obtain ⟨rfl, rfl⟩ := h; simp [step]
  · simp [step, h]

theorem run_black_of_unvisited (n : Nat) : ∀ (s : State) (a c : Int),
    (∀ t, t < n → ¬ (a = (run t s).x ∧ c = (run t s).y)) → (run n s).black a c = s.black a c := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro s a c h
    rw [run, ih (step s) a c fun t ht => h (t + 1) (by omega), step_black, if_neg (show ¬ (a = s.x ∧ c = s.y) from h 0 (by omega))]

/-! ### Agreement on the visited squares -/

/-- the ants of `s` (shifted by `(u, v)`) and `s'` see the same colours on `U` -/
def Agree (U : Int → Int → Prop) (u v : Int) (s s' : State) : Prop :=
  s.x = s'.x + u ∧ s.y = s'.y + v ∧ s.dx = s'.dx ∧ s.dy = s'.dy ∧
    ∀ a c, U a c → s.black (a + u) (c + v) = s'.black a c

theorem Agree.step {U u v s s'} (h : Agree U u v s s') (hU : U s'.x s'.y) :
    Agree U u v (step s) (step s') ∧ s.black s.x s.y = s'.black s'.x s'.y := by
  obtain ⟨hx, hy, hdx, hdy, hb⟩ := h
  have hc : s.black s.x s.y = s'.black s'.x s'.y := by rw [hx, hy]; exact hb _ _ hU
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hc⟩
  · simp only [Langton.step, hc]; simp only [hx, hdy]; omega
  · simp only [Langton.step, hc]; simp only [hy, hdx]; omega
  · simp only [Langton.step, hc, hdx, hdy]
  · simp only [Langton.step, hc, hdx, hdy]
  · intro a c hac
    rw [step_black, step_black, hb a c hac]
    have : (a + u = s.x ∧ c + v = s.y) ↔ (a = s'.x ∧ c = s'.y) := by rw [hx, hy]; omega
    simp only [this]

theorem Agree.run {U u v} (n : Nat) : ∀ {s s'}, Agree U u v s s' →
    (∀ t, t < n → U (run t s').x (run t s').y) →
    Agree U u v (run n s) (run n s') ∧ ∀ t, t < n → turnAt s t = turnAt s' t := by
  induction n with
  | zero => intro s s' h _; exact ⟨h, fun t ht => by omega⟩
  | succ n ih =>
    intro s s' h hv
    have h1 := h.step (hv 0 (by omega))
    have h2 := ih h1.1 fun t ht => hv (t + 1) (by omega)
    refine ⟨h2.1, fun t ht => ?_⟩
    cases t with
    | zero => exact h1.2
    | succ t => exact h2.2 t (by omega)

/-! ### Erasing a square the ant does not meet -/

theorem run_erase (n : Nat) (u v : Int) : ∀ s, (∀ t, t < n → ¬ (u = (run t s).x ∧ v = (run t s).y)) →
    run n (erase s u v) = erase (run n s) u v := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro s h
    have h0 : ¬ (u = s.x ∧ v = s.y) := h 0 (by omega)
    have h0' : ¬ (s.x = u ∧ s.y = v) := fun h' => h0 ⟨h'.1.symm, h'.2.symm⟩
    have hs : step (erase s u v) = erase (step s) u v := by
      apply State.ext'
      · intro a c
        simp only [erase, step, if_neg h0']
        by_cases h1 : a = u ∧ c = v
        · obtain ⟨rfl, rfl⟩ := h1; simp [h0]
        · simp [h1]
      all_goals simp only [erase, step, if_neg h0']
    rw [run, hs, ih _ fun t ht => h (t + 1) (by omega)]; rfl

/-- `erase` on the reverse orbit: a square not painted by the inverse steps `j+1, …, n` -/
theorem highway_erase_rev {j n : Nat} (hjn : j ≤ n) {s : State} {u v : Int}
    (h : ∀ i, j < i → i ≤ n → ¬ (u = (rev i s).x ∧ v = (rev i s).y)) :
    run (n - j) (erase (rev n s) u v) = erase (rev j s) u v := by
  rw [run_erase, run_rev_le hjn]
  intro t ht
  have : run t (rev n s) = rev (n - t) s := by
    have := run_rev_le (j := n - t) (n := n) (by omega) s
    rwa [show n - (n - t) = t by omega] at this
  rw [this]; exact h _ (by omega) (by omega)

end Langton
