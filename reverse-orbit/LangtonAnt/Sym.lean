import LangtonAnt.Basic
/-! # Translations and rotations do not change the turns -/
namespace Langton

def moveS (u v : Int) (s : State) : State :=
  { black := fun a c => s.black (a - u) (c - v), x := s.x + u, y := s.y + v, dx := s.dx, dy := s.dy }

theorem step_moveS (u v : Int) (s : State) : step (moveS u v s) = moveS u v (step s) := by
  have hx : s.x + u - u = s.x := by omega
  have hy : s.y + v - v = s.y := by omega
  simp only [step, moveS, hx, hy, State.mk.injEq]
  refine ⟨?_, by omega, by omega, trivial, trivial⟩
  funext a c
  have h : (a = s.x + u ∧ c = s.y + v) ↔ (a - u = s.x ∧ c - v = s.y) := by omega
  simp only [h]

theorem run_moveS (u v : Int) : ∀ n s, run n (moveS u v s) = moveS u v (run n s)
  | 0, _ => rfl
  | n + 1, s => by rw [run, run, step_moveS, run_moveS u v n]

theorem turnAt_moveS (u v : Int) (s : State) (t : Nat) : turnAt (moveS u v s) t = turnAt s t := by
  rw [turnAt, run_moveS]
  simp only [moveS, turnAt, Int.add_sub_cancel]

/-- a quarter turn to the right: `(u, v)` goes to `(v, -u)` -/
def rotS (s : State) : State :=
  { black := fun a c => s.black (-c) a, x := s.y, y := -s.x, dx := s.dy, dy := -s.dx }

theorem step_rotS (s : State) : step (rotS s) = rotS (step s) := by
  apply State.ext'
  · intro a c
    show (if a = s.y ∧ c = -s.x then _ else _) = (if -c = s.x ∧ a = s.y then _ else _)
    have h : (a = s.y ∧ c = -s.x) ↔ (-c = s.x ∧ a = s.y) := by omega
    simp only [h, rotS, Int.neg_neg]
  all_goals
    simp only [step, rotS, Int.neg_neg]
    try (cases s.black s.x s.y <;> simp <;> omega)

theorem run_rotS : ∀ n s, run n (rotS s) = rotS (run n s)
  | 0, _ => rfl
  | n + 1, s => by rw [run, run, step_rotS, run_rotS n]

theorem turnAt_rotS (s : State) (t : Nat) : turnAt (rotS s) t = turnAt s t := by
  rw [turnAt, run_rotS]
  simp only [rotS, turnAt, Int.neg_neg]

/-- a board given by a list, the ant anywhere -/
def boardOf (l : List (Int × Int)) (x y dx dy : Int) : State :=
  { black := fun a c => l.contains (a, c), x := x, y := y, dx := dx, dy := dy }

theorem contains_map {f : Int × Int → Int × Int} (hf : ∀ p q, f p = f q → p = q) (p : Int × Int) :
    ∀ l : List (Int × Int), (l.map f).contains (f p) = l.contains p
  | [] => rfl
  | q :: l => by
    have : (f p == f q) = (p == q) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨hf p q, fun h => h ▸ rfl⟩
    rw [List.map_cons, List.contains_cons, List.contains_cons, this, contains_map hf p l]

/-- a listed board and its image under a quarter turn and a translation make the same turns -/
theorem turnAt_boardOf_rot (l : List (Int × Int)) (u v x y dx dy : Int) (t : Nat) :
    turnAt (boardOf (l.map fun p => (p.2 + u, -p.1 + v)) (y + u) (-x + v) dy (-dx)) t
      = turnAt (boardOf l x y dx dy) t := by
  have : boardOf (l.map fun p => (p.2 + u, -p.1 + v)) (y + u) (-x + v) dy (-dx)
      = moveS u v (rotS (boardOf l x y dx dy)) := by
    apply State.ext'
    · intro a c
      have h := contains_map (f := fun p => (p.2 + u, -p.1 + v))
        (by intro p q h; simp only [Prod.mk.injEq] at h; ext <;> omega) (-(c - v), a - u) l
      simp only [Int.neg_neg, Int.sub_add_cancel] at h
      exact h
    all_goals rfl
  rw [this, turnAt_moveS, turnAt_rotS]

/-- `Highway` implies period 104 -/
theorem Highway.periodic {s : State} (h : Highway s) : ∃ N, ∀ t, N ≤ t → turnAt s (t + 104) = turnAt s t := by
  obtain ⟨N, h⟩ := h
  refine ⟨N, fun t ht => ?_⟩
  have h1 := h (t - N)
  have h2 := h (t - N + 104)
  rw [show N + (t - N) = t by omega] at h1
  rw [show N + (t - N + 104) = t + 104 by omega] at h2
  rw [h1, h2]; congr 1; omega

end Langton
