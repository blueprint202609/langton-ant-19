import BridgeCore

namespace ConvergenceBridge
open Langton

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def translate (u v : Int) (s : State) : State :=
  {black := fun a c => s.black (a-u) (c-v), x:=s.x+u, y:=s.y+v,dx:=s.dx,dy:=s.dy}

theorem translate_step (u v : Int) (s : State) :
    step (translate u v s) = translate u v (step s) := by
  have hx : s.x + u - u = s.x := by omega
  have hy : s.y + v - v = s.y := by omega
  simp only [step, translate,hx,hy]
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
  | succ n ih => intro s; rw [run,translate_step,ih,run]

theorem translate_read (u v : Int) (s : State) (n : Nat) :
    readTurn (translate u v s) n = readTurn s n := by
  rw [readTurn,translate_run]
  simp [translate,readTurn]

def cornerCells : List (Int × Int) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(1,1),(1,5),(1,6),(1,7),(2,1),(2,2),(2,3),(2,6),(3,1),(3,4),(3,5)]

def cornerState : State :=
  {black := fun a c => cornerCells.contains (a,c), x:=0,y:=1,dx:=0,dy:=1}

def hw : List Bool := [R,L,R,L,L,R,R,R,R,L,L,R,L,L,R,R,R,R,L,L,R,R,R,R,L,L,R,L,R,R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,R,R,L,R,L,L,R,R,L,L,L,L,R,R,L,L,R,R,R,R,L,L,R,R,L,R,L,L,R,L,L]
def hwEvents : List Ev := evS hw cornerState

def Ray (a c : Int) : Prop :=
  ∃ e ∈ hwEvents, ∃ n : Nat, a = e.1 + 2*(n:Int) ∧ c = e.2.1 + 2*(n:Int)

def rayB (a c : Int) : Bool :=
  hwEvents.any fun e => decide (e.1 ≤ a ∧ (a-e.1)%2=0 ∧ c-e.2.1=a-e.1)

theorem ray_to_B (a c : Int) (h : Ray a c) : rayB a c = true := by
  obtain ⟨e,he,n,ha,hc⟩ := h
  apply List.any_eq_true.2
  exact ⟨e,he,by simp only [decide_eq_true_eq]; omega⟩

theorem ray_closed {a c : Int} (h : Ray a c) : Ray (a+2) (c+2) := by
  obtain ⟨e,he,n,ha,hc⟩ := h
  exact ⟨e,he,n+1,by omega,by omega⟩

theorem hw_length : hw.length = 104 := by decide
theorem hw_follow : foll hw cornerState := followB_sound _ _ (by decide +kernel)
theorem hw_pose : pose (run hw.length cornerState) = (2,3,0,1) := by decide +kernel

theorem hw_in_ray : ReadsIn Ray hw cornerState := by
  intro e he
  exact ⟨e,he,0,by simp,by simp⟩

theorem hw_quadrant : ∀ e ∈ hwEvents, 0 ≤ e.1 ∧ 1 ≤ e.2.1 := by
  have h : hwEvents.all (fun e => decide (0 ≤ e.1 ∧ 1 ≤ e.2.1)) = true := by decide +kernel
  intro e he
  exact of_decide_eq_true (List.all_eq_true.1 h e he)

theorem ray_quadrant {a c : Int} (h : Ray a c) : 0 ≤ a ∧ 1 ≤ c := by
  obtain ⟨e,he,n,ha,hc⟩ := h
  have := hw_quadrant e he
  omega

def endColor (a c : Int) : Bool := par (cornerState.black a c) (vl hwEvents a c)

theorem endColor_eq (a c : Int) :
    (run hw.length cornerState).black a c = endColor a c :=
  (good_of_foll _ _ hw_follow).1 a c |>.2

def testSupport : List (Int × Int) :=
  cornerCells ++ (cornerCells.map fun p => (p.1-2,p.2-2)) ++
  (hwEvents.map fun e => (e.1-2,e.2.1-2))

theorem vl_empty_off (l : List Ev) (a c : Int)
    (h : ∀ e ∈ l, ¬(e.1=a ∧ e.2.1=c)) : vl l a c = [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x,y,b⟩ := e
    rw [vl_cons]
    have hb : ¬(x=a ∧ y=c) := h (x,y,b) (by simp)
    simp [hb,ih (fun e he => h e (List.mem_cons_of_mem _ he))]

theorem support_outside (a c : Int) (h : (a,c) ∉ testSupport) :
    cornerState.black a c = false ∧ endColor (a+2) (c+2) = false := by
  have h1 : (a,c) ∉ cornerCells := by
    intro h'; exact h (by simp [testSupport,h'])
  have h2 : (a+2,c+2) ∉ cornerCells := by
    intro h'
    apply h
    have hm := List.mem_map_of_mem (f := fun p : Int × Int => (p.1-2,p.2-2)) h'
    have he : (a+2-2,c+2-2)=(a,c) := by congr <;> omega
    change (a+2-2,c+2-2) ∈ _ at hm
    rw [he] at hm
    simp [testSupport,hm]
  have h3 : vl hwEvents (a+2) (c+2) = [] := by
    apply vl_empty_off
    intro e he H
    apply h
    have hm := List.mem_map_of_mem (f := fun e : Ev => (e.1-2,e.2.1-2)) he
    have eq : (e.1-2,e.2.1-2)=(a,c) := by congr <;> omega
    rw [eq] at hm
    simp [testSupport,hm]
  constructor
  · simp [cornerState,List.contains_iff_mem,h1]
  · simp [endColor,cornerState,h3,par,List.contains_iff_mem,h2]

theorem support_check : testSupport.all (fun p =>
    !rayB p.1 p.2 || (cornerState.black p.1 p.2 == endColor (p.1+2) (p.2+2))) = true := by decide +kernel

theorem ray_end (a c : Int) (h : Ray a c) :
    cornerState.black a c = (run hw.length cornerState).black (a+2) (c+2) := by
  rw [endColor_eq]
  by_cases hm : (a,c) ∈ testSupport
  · have hc := List.all_eq_true.1 support_check (a,c) hm
    simpa [ray_to_B a c h] using hc
  · exact (support_outside a c hm).1.trans (support_outside a c hm).2.symm

theorem block_invariant (s : State) (hs : SameOn Ray cornerState s) :
    SameOn Ray cornerState (translate (-2) (-2) (run 104 s)) := by
  have hh := (foll_same Ray hw _ _ hw_follow hs hw_in_ray).2
  have hp := hw_pose
  simp only [pose,Prod.mk.injEq] at hp
  rcases hh with ⟨hx,hy,hdx,hdy,hcol⟩
  rw [hw_length] at hx hy hdx hdy hcol hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [translate,cornerState]; omega
  · simp [translate,cornerState]; omega
  · simp [translate,cornerState]; omega
  · simp [translate,cornerState]; omega
  · intro a c hr
    have h := ray_end a c hr
    rw [hw_length] at h
    have hh := hcol (a+2) (c+2) (ray_closed hr)
    simp [translate]
    exact h.trans hh

def relRun : Nat → State → State
  | 0,s => s
  | n+1,s => translate (-2) (-2) (run 104 (relRun n s))

theorem relRun_same (s : State) (hs : SameOn Ray cornerState s) :
    ∀ n, SameOn Ray cornerState (relRun n s)
  | 0 => hs
  | n+1 => block_invariant _ (relRun_same s hs n)

theorem relRun_read (s : State) (n i : Nat) :
    readTurn (relRun n s) i = readTurn s (104*n+i) := by
  induction n generalizing i with
  | zero => simp [relRun]
  | succ n ih =>
    rw [relRun,translate_read,← readTurn_add,ih]
    congr 1; omega

theorem hw_at (s : State) (hs : SameOn Ray cornerState s) (n i : Nat) (hi : i < 104) :
    readTurn s (104*n+i) = hw[i]'(by simpa [hw_length] using hi) := by
  rw [← relRun_read]
  have hh := (foll_same Ray hw _ _ hw_follow (relRun_same s hs n) hw_in_ray).1
  exact foll_get _ _ hh i (by simpa [hw_length] using hi)

theorem corner_highway (s : State) (hs : SameOn Ray cornerState s) :
    ∀ t, readTurn s (t+104) = readTurn s t := by
  intro t
  let n := t/104
  let i := t%104
  have hi : i<104 := Nat.mod_lt _ (by decide)
  have ht : t=104*n+i := by dsimp [n,i]; omega
  have ht2 : t+104=104*(n+1)+i := by omega
  rw [ht2,ht,hw_at s hs,hw_at s hs]
  all_goals exact hi

theorem quadrant_highway (s : State) (hs : SameOn (fun a c => 0 ≤ a ∧ 1 ≤ c) cornerState s) :
    ∀ t, readTurn s (t+104) = readTurn s t := by
  apply corner_highway
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,fun a c h => hs.2.2.2.2 _ _ (ray_quadrant h)⟩

end ConvergenceBridge
