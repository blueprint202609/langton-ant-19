import Shared
import Decoder
namespace ConvergenceBridge
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Supported (s : State) : Prop :=
  ∃ l : List (Int × Int), ∀ a c, s.black a c = true → (a,c) ∈ l

theorem step_supported {s : State} (h : Supported s) : Supported (step s) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨(s.x,s.y)::l,?_⟩
  intro a c hb
  rw [step_black] at hb
  split at hb
  · rename_i h
    obtain ⟨ha,hc⟩ := h
    subst a; subst c
    simp
  · exact List.mem_cons_of_mem _ (hl _ _ hb)

theorem run_supported (n : Nat) (s : State) (h : Supported s) : Supported (run n s) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [run_add n 1 s]
    exact step_supported ih

theorem start_supported : Supported start := by
  refine ⟨cells,?_⟩
  intro a c h
  exact List.contains_iff_mem.1 h

theorem cut_supported (j : Nat) : Supported (cutState j) :=
  run_supported _ _ (run_supported _ _ start_supported)

def squarePoints (r : Int) : List (Int × Int) :=
  (List.range (2*r+1).toNat).flatMap
    (fun (i : Nat) => (List.range (2*r+1).toNat).map (fun (k : Nat) => ((i:Int)-r,(k:Int)-r)))

theorem mem_squarePoints (r a c : Int) (h : ¬ Far r a c) : (a,c) ∈ squarePoints r := by
  simp only [Far,not_or] at h
  let i := (a+r).toNat
  let k := (c+r).toNat
  have hi : (i:Int)=a+r := Int.toNat_of_nonneg (by omega)
  have hk : (k:Int)=c+r := Int.toNat_of_nonneg (by omega)
  unfold squarePoints
  apply List.mem_flatMap.2
  refine ⟨i,List.mem_range.2 (by omega),?_⟩
  apply List.mem_map.2
  exact ⟨k,List.mem_range.2 (by omega),by rw [hi,hk]; congr <;> omega⟩

theorem south_supported (j : Nat) (inside : Int → Int → Bool) : Supported (southState j inside) := by
  obtain ⟨l,hl⟩ := cut_supported j
  refine ⟨l ++ squarePoints (radius j),?_⟩
  intro a c hb
  change (if Far (radius j) a c then (cutState j).black a c else inside a c) = true at hb
  split at hb
  · exact List.mem_append_left _ (hl _ _ hb)
  · rename_i hf
    exact List.mem_append_right _ (mem_squarePoints _ _ _ hf)

theorem north_supported (j : Nat) (inside : Int → Int → Bool) : Supported (northState j inside) := by
  simpa only [Supported, ← shared_board j inside] using south_supported j inside

/-- Arbitrarily large square with arbitrary interior and a common finite exterior.
    The two entry poses induce different infinite behaviours. -/
theorem same_finite_board_two_outcomes (n : Nat) (inside : Int → Int → Bool) :
    Supported (southState (3+n) inside) ∧
    Supported (northState (3+n) inside) ∧
    (southState (3+n) inside).black = (northState (3+n) inside).black ∧
    pose (southState (3+n) inside) = (radius (3+n)-2,-radius (3+n)-1,0,-1) ∧
    pose (northState (3+n) inside) = (radius (3+n),radius (3+n)+1,0,1) ∧
    (∀ t, readTurn (northState (3+n) inside) (t+104)=readTurn (northState (3+n) inside) t) ∧
    ¬ EventuallyPeriodic (southState (3+n) inside) :=
  ⟨south_supported _ _,north_supported _ _,shared_board _ _,south_pose _ _,rfl,
    north_highway _ _,south_nonperiodic _ _⟩

/-- The semantic reduction, conditional only on the finite prefix delivering the
    two entry states. The circuit-to-prefix construction is a separate obligation. -/
theorem finite_prefix_switch (s : State) (n : Nat) (inside : Int → Int → Bool)
    (b : Bool) (t : Nat)
    (h : run t s = if b then northState (3+n) inside else southState (3+n) inside) :
    Highway s ↔ b = true :=
  convergence_switch s _ _ b t h ⟨0,fun k _ => north_highway n inside k⟩
    (south_nonperiodic _ _)

end ConvergenceBridge
