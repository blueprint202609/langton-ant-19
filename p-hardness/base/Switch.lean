import Highway
/-! One finite board, two exits of the square: spiral on the south-west side,
highway on the south-east side.  All sizes `r = 28+4j`, `j ≥ 0`, any interior. -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- outside the square: the 12-cell walk stopped at the cut; inside: anything -/
def board (j : Nat) (inside : Int → Int → Bool) (a c : Int) : Bool :=
  if Far (radius j) a c then (cutState j).black a c else inside a c

/-- the ant has just left the square at its south-west corner, facing west -/
def swExit (j : Nat) (inside : Int → Int → Bool) : State :=
  ⟨board j inside, -radius j-1, -radius j, -1, 0⟩
/-- the mirror image pose: just left at the south-east corner, facing east -/
def seExit (j : Nat) (inside : Int → Int → Bool) : State :=
  ⟨board j inside, radius j+1, -radius j, 1, 0⟩

/-! ### South-west: spiral -/

theorem sw_same (j : Nat) (inside) : SameOn (Far (radius j)) (cutState j) (swExit j inside) := by
  have hp := cut_pose j
  simp only [pose, Prod.mk.injEq] at hp
  refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_⟩
  intro a c h
  simp [swExit, board, h]

theorem sw_nonperiodic (j : Nat) (inside) : ¬ EventuallyPeriodic (swExit j inside) :=
  spiral_exit j _ (sw_same j inside)

theorem sw_avoids_square (j : Nat) (inside) (t : Nat) :
    Far (radius j) (run t (swExit j inside)).x (run t (swExit j inside)).y := by
  have ht := same_time _ _ _ (sw_same j inside) (cut_future_far j) t
  rw [← ht.1, ← ht.2.1]
  exact cut_future_far j t

/-- turn for turn, the walk from the south-west exit is the 12-cell walk after the cut -/
theorem sw_turns (j : Nat) (inside) (t : Nat) :
    readTurn (swExit j inside) t = readTurn start (256*(j*j)+4696*j+20933+t) := by
  rw [← same_turns _ _ _ (sw_same j inside) (cut_future_far j), cut_time, readTurn_add]

/-! ### South-east: highway -/

theorem board_corner (j : Nat) (inside) (a c : Int) (ha : 1 ≤ a) (hc : c ≤ 0) :
    board j inside (a+radius j) (c-radius j) = cornerCells.contains (a,c) := by
  have hf : Far (radius j) (a+radius j) (c-radius j) := by unfold Far; omega
  rw [board, if_pos hf, cut_corner j _ _ (by omega) (by omega)]
  rw [show a+radius j-radius j=a by omega, show c-radius j+radius j=c by omega]

theorem se_relative (j : Nat) (inside) :
    SameOn Ray hwState (translate (-radius j) (radius j) (step (seExit j inside))) := by
  have h0 : (seExit j inside).black (seExit j inside).x (seExit j inside).y = false := by
    have := board_corner j inside 1 0 (by omega) (by omega)
    rw [show (1:Int)+radius j=radius j+1 by omega, Int.zero_sub] at this
    exact this.trans (by decide)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [translate, step, h0]; simp [seExit, hwState]; omega
  · simp only [translate, step, h0]; simp [seExit, hwState]; omega
  · simp only [translate, step, h0]; simp [seExit, hwState]
  · simp only [translate, step, h0]; simp [seExit, hwState]
  · intro a c hr
    have hq := ray_quadrant hr
    simp only [translate]
    rw [step_black, show a - -radius j=a+radius j by omega]
    have hb : (seExit j inside).black (a+radius j) (c-radius j) = cornerCells.contains (a,c) :=
      board_corner j inside a c hq.1 hq.2
    rw [hb]
    by_cases h : a=1 ∧ c=0
    · obtain ⟨rfl,rfl⟩ := h
      rw [if_pos (by simp only [seExit]; omega)]; decide
    · rw [if_neg (by simp only [seExit]; omega)]
      have hne : ((a,c) == ((1,0) : Int×Int)) = false := by
        rw [beq_eq_false_iff_ne]; intro hh
        simp only [Prod.mk.injEq] at hh; exact h hh
      simp only [hwState, hwCells, List.contains_cons, hne, Bool.false_or]

theorem se_read_succ (j : Nat) (inside) (t : Nat) : readTurn (seExit j inside) (t+1) =
    readTurn (translate (-radius j) (radius j) (step (seExit j inside))) t := by
  rw [translate_read, Nat.add_comm, readTurn_add]; rfl

/-- From the first step after the exit on, the turns repeat with period 104. -/
theorem se_highway (j : Nat) (inside) (t : Nat) (ht : 1 ≤ t) :
    readTurn (seExit j inside) (t+104) = readTurn (seExit j inside) t := by
  obtain ⟨t,rfl⟩ : ∃ u, t=u+1 := ⟨t-1,by omega⟩
  rw [show t+1+104=t+104+1 by omega, se_read_succ, se_read_succ]
  exact corner_highway _ (se_relative j inside) t

/-- The one step before the repetition is really needed: turn 0 is right, turn 104 is left. -/
theorem se_highway_sharp (j : Nat) (inside) :
    readTurn (seExit j inside) 0 = false ∧ readTurn (seExit j inside) 104 = true := by
  constructor
  · have := board_corner j inside 1 0 (by omega) (by omega)
    rw [show (1:Int)+radius j=radius j+1 by omega, Int.zero_sub] at this
    exact this.trans (by decide)
  · rw [show 104=103+1 from rfl, se_read_succ]
    exact hw_at _ (se_relative j inside) 0 103 (by decide)

/-- Every 104 steps the ant is two cells further east and two further south, same heading. -/
theorem se_block_pose (j k : Nat) (inside) :
    pose (run (1+104*k) (seExit j inside)) =
      (radius j+1+2*(k:Int),-radius j-1-2*(k:Int),0,-1) := by
  have h := corner_pose _ (se_relative j inside) k
  rw [translate_run] at h
  rw [run_add]
  simp only [pose, translate, Prod.mk.injEq] at h
  change pose (run (104*k) (step (seExit j inside))) = _
  simp only [pose, Prod.mk.injEq]
  omega

theorem se_avoids_square (j : Nat) (inside) (t : Nat) :
    Far (radius j) (run t (seExit j inside)).x (run t (seExit j inside)).y := by
  cases t with
  | zero => simp only [run, seExit, Far]; omega
  | succ t =>
    have h := corner_reads _ (se_relative j inside) t
    rw [translate_run] at h
    simp only [translate] at h
    rw [run]; unfold Far; omega

theorem se_isHighway (j : Nat) (inside) : Highway (seExit j inside) :=
  ⟨1,fun t ht => se_highway j inside t ht⟩

/-! ### Finiteness -/

/-- only finitely many black cells -/
def Supported (s : State) : Prop :=
  ∃ l : List (Int × Int), ∀ a c, s.black a c = true → (a,c) ∈ l

theorem step_supported {s : State} (h : Supported s) : Supported (step s) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨(s.x,s.y)::l,?_⟩
  intro a c hb
  rw [step_black] at hb
  split at hb
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    simp
  · exact List.mem_cons_of_mem _ (hl _ _ hb)

theorem run_supported (n : Nat) : ∀ s : State, Supported s → Supported (run n s) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun s h => ih _ (step_supported h)

theorem start_supported : Supported start := ⟨cells,fun _ _ h => List.contains_iff_mem.1 h⟩

def squarePoints (r : Int) : List (Int × Int) :=
  (List.range (2*r+1).toNat).flatMap fun i : Nat =>
    (List.range (2*r+1).toNat).map fun k : Nat => ((i:Int)-r,(k:Int)-r)

theorem mem_squarePoints (r a c : Int) (h : ¬ Far r a c) : (a,c) ∈ squarePoints r := by
  unfold Far at h
  have hi : ((a+r).toNat:Int)=a+r := Int.toNat_of_nonneg (by omega)
  have hk : ((c+r).toNat:Int)=c+r := Int.toNat_of_nonneg (by omega)
  refine List.mem_flatMap.2 ⟨(a+r).toNat,List.mem_range.2 (by omega),
    List.mem_map.2 ⟨(c+r).toNat,List.mem_range.2 (by omega),?_⟩⟩
  simp only [Prod.mk.injEq]; omega

theorem board_supported (j : Nat) (inside) (x y dx dy : Int) :
    Supported ⟨board j inside,x,y,dx,dy⟩ := by
  obtain ⟨l,hl⟩ : Supported (cutState j) := run_supported _ _ (run_supported _ _ start_supported)
  refine ⟨l ++ squarePoints (radius j),fun a c hb => ?_⟩
  simp only [board] at hb
  split at hb
  · exact List.mem_append_left _ (hl _ _ hb)
  · rename_i hf; exact List.mem_append_right _ (mem_squarePoints _ _ _ hf)

/-- **The switch.** For every size and every colouring of the inside there is one finite board
such that the ant placed at the south-west exit never becomes periodic, and the ant placed at the
south-east exit is on the 104-step highway from its first step on. -/
theorem same_finite_board_two_outcomes (j : Nat) (inside : Int → Int → Bool) :
    Supported (swExit j inside) ∧ Supported (seExit j inside) ∧
    (swExit j inside).black = (seExit j inside).black ∧
    pose (swExit j inside) = (-(radius j+1),-radius j,-1,0) ∧
    pose (seExit j inside) = (radius j+1,-radius j,1,0) ∧
    ¬ EventuallyPeriodic (swExit j inside) ∧
    (∀ t, 1 ≤ t → readTurn (seExit j inside) (t+104)=readTurn (seExit j inside) t) ∧
    (∀ k : Nat, pose (run (1+104*k) (seExit j inside)) =
      (radius j+1+2*(k:Int),-radius j-1-2*(k:Int),0,-1)) :=
  ⟨board_supported ..,board_supported ..,rfl,
    by simp only [pose, swExit, Prod.mk.injEq, and_true]; omega,rfl,
    sw_nonperiodic j inside,se_highway j inside,fun k => se_block_pose j k inside⟩

/-! ### Composition with a finite prefix -/

theorem finite_prefix_switch (s : State) (j : Nat) (inside : Int → Int → Bool) (b : Bool) (t : Nat)
    (h : run t s = if b then seExit j inside else swExit j inside) : Highway s ↔ b = true :=
  convergence_switch s _ _ b t h (se_isHighway j inside) (sw_nonperiodic j inside)

theorem state_ext {s t : State} (hb : s.black=t.black) (hp : pose s=pose t) : s=t := by
  cases s; cases t
  simp only [pose, Prod.mk.injEq] at hp
  simp only [State.mk.injEq]
  exact ⟨hb,hp⟩

/-- the pose at the exit chosen by the bit -/
def exitPose (j : Nat) (b : Bool) : Int × Int × Int × Int :=
  if b then (radius j+1,-radius j,1,0) else (-radius j-1,-radius j,-1,0)

/-- A prefix may change any inside cell, must leave the outside as it was, and must arrive at the
exit that belongs to the bit. -/
theorem routed_exit (j : Nat) (t : State) (b : Bool)
    (he : ∀ a c, Far (radius j) a c → t.black a c = (cutState j).black a c)
    (hp : pose t = exitPose j b) :
    t = if b then seExit j t.black else swExit j t.black := by
  have hc : t.black = board j t.black := by
    funext a c; unfold board
    split
    · rename_i h; exact he _ _ h
    · rfl
  cases b <;> exact state_ext hc hp

theorem routed_prefix_switch (s : State) (j time : Nat) (b : Bool)
    (he : ∀ a c, Far (radius j) a c → (run time s).black a c = (cutState j).black a c)
    (hp : pose (run time s) = exitPose j b) : Highway s ↔ b = true :=
  finite_prefix_switch s j (run time s).black b time (routed_exit j _ b he hp)

theorem routed_periodicity_switch (s : State) (j time : Nat) (b : Bool)
    (he : ∀ a c, Far (radius j) a c → (run time s).black a c = (cutState j).black a c)
    (hp : pose (run time s) = exitPose j b) : EventuallyPeriodic s ↔ b = true := by
  cases b with
  | false =>
    have h := routed_exit j _ false he hp
    have hn : ¬ EventuallyPeriodic s :=
      nonperiodic_prefix (by rw [h]; exact sw_nonperiodic j _)
    simp [hn]
  | true =>
    obtain ⟨N,hN⟩ := (routed_prefix_switch s j time true he hp).2 rfl
    exact ⟨fun _ => rfl,fun _ => ⟨104,by decide,N,hN⟩⟩

end Switch12
