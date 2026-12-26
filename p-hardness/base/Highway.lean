import Corner
/-! South-east exit: one step, then the 104-step highway, for ever. -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def translate (u v : Int) (s : State) : State :=
  {black := fun a c => s.black (a-u) (c-v), x:=s.x+u, y:=s.y+v, dx:=s.dx, dy:=s.dy}

theorem translate_step (u v : Int) (s : State) :
    step (translate u v s) = translate u v (step s) := by
  have hx : s.x + u - u = s.x := by omega
  have hy : s.y + v - v = s.y := by omega
  simp only [step, translate, hx, hy]
  congr 1
  · funext a c
    have h1 : a = s.x + u ↔ a-u = s.x := by omega
    have h2 : c = s.y + v ↔ c-v = s.y := by omega
    simp [h1,h2]
  · omega
  · omega

theorem translate_run (u v : Int) (n : Nat) : ∀ s, run n (translate u v s) = translate u v (run n s) := by
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; rw [run, translate_step, ih, run]

theorem translate_read (u v : Int) (s : State) (n : Nat) :
    readTurn (translate u v s) n = readTurn s n := by
  rw [readTurn, translate_run]
  simp [translate, readTurn]

/-- the corner one step after the exit -/
def hwCells : List (Int × Int) := (1,0) :: cornerCells
def hwState : State :=
  {black := fun a c => hwCells.contains (a,c), x:=1, y:= -1, dx:=0, dy:= -1}

def hw : List Bool := [L,R,L,R,L,L,R,R,R,R,L,L,R,L,L,R,R,R,R,L,L,R,R,R,R,L,L,R,L,R,R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,R,R,L,R,L,L,R,R,L,L,L,L,R,R,L,L,R,R,R,R,L,L,R,R,L,R,L,L,R,L]
def hwEvents : List Ev := evS hw hwState

/-- cells read in the first block, moved along by `(2,-2)` -/
def Ray (a c : Int) : Prop :=
  ∃ e ∈ hwEvents, ∃ n : Nat, a = e.1 + 2*(n:Int) ∧ c = e.2.1 - 2*(n:Int)
def rayB (a c : Int) : Bool :=
  hwEvents.any fun e => decide (e.1 ≤ a ∧ (a-e.1)%2=0 ∧ e.2.1-c=a-e.1)

theorem ray_to_B {a c : Int} (h : Ray a c) : rayB a c = true := by
  obtain ⟨e,he,n,ha,hc⟩ := h
  exact List.any_eq_true.2 ⟨e,he,by simp only [decide_eq_true_eq]; omega⟩

theorem ray_closed {a c : Int} (h : Ray a c) : Ray (a+2) (c-2) := by
  obtain ⟨e,he,n,ha,hc⟩ := h
  exact ⟨e,he,n+1,by omega,by omega⟩

theorem hw_length : hw.length = 104 := by decide
theorem hw_follow : foll hw hwState := followB_sound _ _ (by decide +kernel)
theorem hw_fin : finS hw hwState = (3,-3,0,-1) := by decide +kernel
theorem hw_in_ray : ReadsIn Ray hw hwState := fun e he => ⟨e,he,0,by simp,by simp⟩

theorem ray_quadrant {a c : Int} (h : Ray a c) : 1 ≤ a ∧ c ≤ 0 := by
  obtain ⟨e,he,n,ha,hc⟩ := h
  have hq : hwEvents.all (fun e => decide (1 ≤ e.1 ∧ e.2.1 ≤ 0)) = true := by decide +kernel
  have := of_decide_eq_true (List.all_eq_true.1 hq e he)
  omega

theorem hw_table : tableB rayB hwCells hwCells hwEvents 2 2 = true := by decide +kernel

theorem ray_end (a c : Int) (h : Ray a c) :
    (run 104 hwState).black (a+2) (c-2) = hwState.black a c := by
  have := ((good_of_foll _ _ hw_follow).1 (a+2) (c-2)).2
  rw [hw_length] at this
  rw [this]
  exact table_sound hw_table a c (ray_to_B h)

theorem block_invariant (s : State) (hs : SameOn Ray hwState s) :
    SameOn Ray hwState (translate (-2) 2 (run 104 s)) := by
  have hh := (foll_same Ray hw _ _ hw_follow hs hw_in_ray).2
  have hp := (good_of_foll _ _ hw_follow).2.trans hw_fin
  simp only [Prod.mk.injEq] at hp
  rcases hh with ⟨hx,hy,hdx,hdy,hcol⟩
  rw [hw_length] at hx hy hdx hdy hcol hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [translate, hwState]; omega
  · simp only [translate, hwState]; omega
  · simp only [translate, hwState]; omega
  · simp only [translate, hwState]; omega
  · intro a c hr
    simp only [translate]
    rw [show a - -2 = a+2 by omega, ← hcol _ _ (ray_closed hr)]
    exact (ray_end a c hr).symm

def relRun : Nat → State → State
  | 0,s => s
  | n+1,s => translate (-2) 2 (run 104 (relRun n s))

theorem relRun_same (s : State) (hs : SameOn Ray hwState s) : ∀ n, SameOn Ray hwState (relRun n s)
  | 0 => hs
  | n+1 => block_invariant _ (relRun_same s hs n)

theorem relRun_eq (s : State) (n : Nat) :
    relRun n s = translate (-(2*(n:Int))) (2*(n:Int)) (run (104*n) s) := by
  induction n with
  | zero => simp [relRun, translate, run]
  | succ n ih =>
    rw [relRun, ih, translate_run, ← run_add, show 104*(n+1) = 104*n+104 from rfl]
    simp only [translate, State.mk.injEq]
    refine ⟨?_,?_,?_,True.intro,True.intro⟩
    · funext u v; congr 1 <;> omega
    · omega
    · omega

theorem relRun_read (s : State) (n i : Nat) : readTurn (relRun n s) i = readTurn s (104*n+i) := by
  rw [relRun_eq, translate_read, readTurn_add]

/-- the `i`-th turn of every block is the `i`-th letter of `hw` -/
theorem hw_at (s : State) (hs : SameOn Ray hwState s) (n i : Nat) (hi : i < 104) :
    readTurn s (104*n+i) = hw[i]'(by simpa [hw_length] using hi) := by
  rw [← relRun_read]
  have hh := (foll_same Ray hw _ _ hw_follow (relRun_same s hs n) hw_in_ray).1
  exact foll_get _ _ hh i (by simpa [hw_length] using hi)

theorem corner_highway (s : State) (hs : SameOn Ray hwState s) (t : Nat) :
    readTurn s (t+104) = readTurn s t := by
  have hi : t%104 < 104 := Nat.mod_lt _ (by decide)
  have h1 := hw_at s hs (t/104) (t%104) hi
  have h2 := hw_at s hs (t/104+1) (t%104) hi
  rw [show 104*(t/104)+t%104 = t by omega] at h1
  rw [show 104*(t/104+1)+t%104 = t+104 by omega] at h2
  rw [h1, h2]

theorem corner_pose (s : State) (hs : SameOn Ray hwState s) (n : Nat) :
    pose (run (104*n) s) = (1+2*(n:Int),-1-2*(n:Int),0,-1) := by
  have h := relRun_same s hs n
  rw [relRun_eq] at h
  obtain ⟨hx,hy,hdx,hdy,_⟩ := h
  simp only [hwState, translate] at hx hy hdx hdy
  simp only [pose, Prod.mk.injEq]
  exact ⟨by omega,by omega,hdx.symm,hdy.symm⟩

theorem corner_reads (s : State) (hs : SameOn Ray hwState s) (t : Nat) :
    1 ≤ (run t s).x ∧ (run t s).y ≤ 0 := by
  have hr := relRun_same s hs (t/104)
  have hf := (foll_same Ray hw _ _ hw_follow hr hw_in_ray).1
  have hm := foll_read_mem _ _ hf (t%104) (by rw [hw_length]; exact Nat.mod_lt _ (by decide))
  have he : evS hw (relRun (t/104) s) = hwEvents := by
    simp only [hwEvents, evS, ← hr.1, ← hr.2.1, ← hr.2.2.1, ← hr.2.2.2.1]
  rw [he] at hm
  have hq := ray_quadrant (hw_in_ray _ hm)
  simp only at hq
  rw [relRun_eq, translate_run, ← run_add, show 104*(t/104)+t%104 = t by omega] at hq
  simp only [translate] at hq
  omega

end Switch12
