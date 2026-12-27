import FoldCore
namespace LangtonAnt

/-- The read set of the entire ordinary trajectory, not a finite observed prefix. -/
def FutureRead (s : State) (x y : Int) : Prop :=
  ∃ n : Nat, (run n s).pose.x = x ∧ (run n s).pose.y = y

/-- A finite or infinite grid change outside the actual future read set cannot
alter any pose or read color. No assumption of eventual periodicity is used. -/
theorem future_read_agreement (s t : State) (hp : s.pose = t.pose)
    (hg : ∀ x y, FutureRead s x y → s.grid x y = t.grid x y) :
    ∀ n, (run n s).pose = (run n t).pose ∧
      ∀ x y, FutureRead s x y → (run n s).grid x y = (run n t).grid x y := by
  intro n
  induction n with
  | zero => exact ⟨hp, hg⟩
  | succ n ih =>
    obtain ⟨hpose, hgrid⟩ := ih
    have hread : FutureRead s (run n s).pose.x (run n s).pose.y :=
      ⟨n, rfl, rfl⟩
    have hcolor : sees (run n s) = sees (run n t) := by
      unfold sees
      rw [← hpose]
      exact hgrid _ _ hread
    have hs : run (n + 1) s = step (run n s) := by
      rw [run_add]
      rfl
    have ht : run (n + 1) t = step (run n t) := by
      rw [run_add]
      rfl
    rw [hs, ht]
    constructor
    · simp only [step]
      rw [hpose, hcolor]
    · intro x y hx
      simp only [step, flip]
      rw [← hpose, hgrid x y hx]

theorem same_future_turns (s t : State) (hp : s.pose = t.pose)
    (hg : ∀ x y, FutureRead s x y → s.grid x y = t.grid x y) :
    ∀ n, turn s n = turn t n := by
  intro n
  obtain ⟨h, g⟩ := future_read_agreement s t hp hg n
  unfold turn sees
  rw [← h]
  exact g _ _ ⟨n, rfl, rfl⟩

/-- An exact finite bridge followed by future-read agreement transfers the whole
infinite turn word, not just a computed interval. -/
theorem bridge_same_future_turns (s t : State) (k : Nat)
    (hp : s.pose = (run k t).pose)
    (hg : ∀ x y, FutureRead s x y → s.grid x y = (run k t).grid x y) :
    ∀ n, turn s n = turn t (k+n) := by
  intro n
  have h := same_future_turns s (run k t) hp hg n
  simpa only [turn, run_add] using h

#print axioms future_read_agreement
#print axioms same_future_turns
#print axioms bridge_same_future_turns
end LangtonAnt
