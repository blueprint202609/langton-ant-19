import FiniteBoard
namespace ConvergenceBridge
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem translate_comp (a b c d : Int) (s : State) :
    translate a b (translate c d s) = translate (a+c) (b+d) s := by
  simp only [translate, State.mk.injEq]
  refine ⟨?_,?_,?_,True.intro,True.intro⟩
  · funext u v
    rw [show u-a-c=u-(a+c) by omega,show v-b-d=v-(b+d) by omega]
  · omega
  · omega

theorem relRun_eq (s : State) (n : Nat) :
    relRun n s = translate (-2*(n:Int)) (-2*(n:Int)) (run (104*n) s) := by
  induction n with
  | zero => simp [relRun,translate,run]
  | succ n ih =>
    rw [relRun,ih,translate_run,translate_comp,← run_add]
    congr 1 <;> omega

theorem north_relative (n : Nat) (inside : Int → Int → Bool) :
    SameOn Ray cornerState
      (translate (-radius (3+n)) (-radius (3+n)) (northState (3+n) inside)) := by
  let j := 3+n
  let s := northState j inside
  let tr := translate (-radius j) (-radius j) s
  refine ⟨?_,?_,rfl,rfl,?_⟩
  · simp [tr,s,northState,translate,cornerState]; omega
  · simp [tr,s,northState,translate,cornerState]; omega
  · intro a c hc
    have hq := ray_quadrant hc
    have hfar : Far (radius j) (a+radius j) (c+radius j) := by unfold Far; omega
    have hp := cut_corner n (a+radius j) (c+radius j) (by change radius j ≤ _; omega) (by change radius j+1 ≤ _; omega)
    change (cutState j).black (a+radius j) (c+radius j) = cornerState.black (a+radius j-radius j) (c+radius j-radius j) at hp
    rw [show a+radius j-radius j=a by omega,show c+radius j-radius j=c by omega] at hp
    change cornerState.black a c =
      (if Far (radius j) (a - -radius j) (c - -radius j) then (cutState j).black (a - -radius j) (c - -radius j) else inside (a - -radius j) (c - -radius j))
    rw [show a - -radius j=a+radius j by omega,show c - -radius j=c+radius j by omega,if_pos hfar]
    exact hp.symm

/-- Every 104-step block advances by (2,2), with the original direction. -/
theorem north_block_pose (n k : Nat) (inside : Int → Int → Bool) :
    pose (run (104*k) (northState (3+n) inside)) =
      (radius (3+n)+2*(k:Int),radius (3+n)+1+2*(k:Int),0,1) := by
  have h := relRun_same _ (north_relative n inside) k
  rw [relRun_eq,translate_run,translate_comp] at h
  obtain ⟨hx,hy,hdx,hdy,_⟩ := h
  simp only [cornerState,translate] at hx hy hdx hdy
  simp only [pose,Prod.mk.injEq]
  exact ⟨by omega,by omega,hdx.symm,hdy.symm⟩

/-- South never reads a cell inside the square, for arbitrary interior colors. -/
theorem south_avoids_square (j : Nat) (inside : Int → Int → Bool) :
    ∀ t, Far (radius j) (run t (southState j inside)).x (run t (southState j inside)).y := by
  have hs : SameOn (Far (radius j)) (cutState j) (southState j inside) := by
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro a c hc
    simp [southState,hc]
  intro t
  have ht := same_time _ _ _ hs (cut_future_far j) t
  rw [← ht.1,← ht.2.1]
  exact cut_future_far j t

end ConvergenceBridge
