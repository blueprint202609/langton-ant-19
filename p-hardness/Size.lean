import Boolean
/-! The instance is small: explicit polynomial bounds for the number and the place of black cells. -/
namespace AntCircuit
open Langton Switch12

/-- everything lies in the square of radius `R`, and there are at most `n` black cells -/
def Small (R n : Nat) (s : State) : Prop :=
  (-(R:Int) ≤ s.x ∧ s.x ≤ R ∧ -(R:Int) ≤ s.y ∧ s.y ≤ R) ∧
  (-1 ≤ s.dx ∧ s.dx ≤ 1 ∧ -1 ≤ s.dy ∧ s.dy ≤ 1) ∧
  ∃ l : List (Int × Int), l.length ≤ n ∧ ∀ a c, s.black a c = true →
    (a,c) ∈ l ∧ -(R:Int) ≤ a ∧ a ≤ R ∧ -(R:Int) ≤ c ∧ c ≤ R

theorem small_step {R n s} (h : Small R n s) : Small (R+1) (n+1) (step s) := by
  obtain ⟨⟨h1,h2,h3,h4⟩,⟨h5,h6,h7,h8⟩,l,hl,hb⟩ := h
  refine ⟨?_,?_,(s.x,s.y)::l,by simpa using hl,fun a c hc => ?_⟩
  · simp only [step]; split <;> omega
  · simp only [step]; split <;> omega
  · rw [step_black] at hc
    split at hc
    · rename_i hh; obtain ⟨rfl,rfl⟩ := hh
      exact ⟨by simp,by omega,by omega,by omega,by omega⟩
    · have := hb a c hc
      exact ⟨List.mem_cons_of_mem _ this.1,by omega,by omega,by omega,by omega⟩

theorem small_run (k : Nat) : ∀ {R n s}, Small R n s → Small (R+k) (n+k) (run k s) := by
  induction k with
  | zero => intro R n s h; exact h
  | succ k ih =>
    intro R n s h
    have := ih (small_step h)
    rw [show R+1+k = R+(k+1) by omega, show n+1+k = n+(k+1) by omega] at this
    exact this

theorem small_start : Small 11 12 start := by
  refine ⟨by decide,by decide,cells,by decide,fun a c h => ?_⟩
  have h1 : (a,c) ∈ cells := List.contains_iff_mem.1 h
  have h2 : ∀ p ∈ cells, -(11:Int) ≤ p.1 ∧ p.1 ≤ 11 ∧ -(11:Int) ≤ p.2 ∧ p.2 ≤ 11 := by decide
  exact ⟨h1,h2 _ h1⟩

theorem square_length (r : Int) : (squarePoints r).length = (2*r+1).toNat*(2*r+1).toNat := by
  simp [squarePoints, List.length_flatMap, List.map_const', List.sum_replicate_nat]

/-- steps after which the 12-cell spiral is cut, as a function of the size parameter -/
def cutTime (j : Nat) : Nat := 256*(j*j)+4696*j+20933

/-- **Polynomial size.**  With `j = 5·wires + 9·gates + 3`, all black cells have coordinates of absolute
value at most `cutTime j + 11`, and there are at most `cutTime j + 12 + (8j+57)²` of them. -/
theorem compile_small (C : Circuit) (x : List Bool) :
    ∃ l : List (Int × Int),
      l.length ≤ cutTime C.size+12+(8*C.size+57)*(8*C.size+57) ∧
      ∀ a c, (compile C x).black a c = true → (a,c) ∈ l ∧
        -((cutTime C.size+11:Nat):Int) ≤ a ∧ a ≤ (cutTime C.size+11:Nat) ∧
        -((cutTime C.size+11:Nat):Int) ≤ c ∧ c ≤ (cutTime C.size+11:Nat) := by
  generalize hj : C.size = j
  have h := small_run (cutTime j) small_start
  rw [cutTime, ← cut_time] at h
  obtain ⟨-,-,l,hl,hb⟩ := h
  have hr : radius j = 28+4*(j:Int) := rfl
  refine ⟨l++squarePoints (radius j),?_,fun a c h => ?_⟩
  · rw [List.length_append, square_length, show (2*radius j+1).toNat = 8*j+57 by omega]
    unfold cutTime; omega
  · simp only [compile, board, hj] at h
    split at h
    · have := hb a c h
      exact ⟨List.mem_append_left _ this.1,by unfold cutTime; omega,by unfold cutTime; omega,
        by unfold cutTime; omega,by unfold cutTime; omega⟩
    · rename_i hf
      refine ⟨List.mem_append_right _ (mem_squarePoints _ _ _ hf),?_⟩
      unfold Far at hf; unfold cutTime
      generalize j*j = jj
      omega

end AntCircuit
