import Paths
/-! The two register readers of the 19-cell version (`../highway-switch`; sizes 4 and 5), with the exact set of cells
they read.  The register is the pair `(1,h-1),(2,h-1)` of the top row. -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- black cells of the reader of size `h`, without the register -/
def decCells (h : Nat) : List (Int × Int) :=
  if h = 4 then [(0,1),(3,2)] else
    [(3,0),(4,0),(2,1),(0,2),(1,2),(2,2),(3,2),(1,3),(2,3),(0,4)]

def decState (h : Nat) (b : Bool) : State :=
  {black := fun x y => if y = (h:Int)-1 ∧ (x = 1 ∨ x = 2) then b else (decCells h).contains (x,y),
   x := 0, y := 2, dx := 1, dy := 0}

/-- the cells a reader may look at: the square, without `(0,3)` (size 4) or `(3,4),(4,4)` (size 5) -/
def decRead (h : Nat) (x y : Int) : Prop :=
  0 ≤ x ∧ x < h ∧ 0 ≤ y ∧ y < h ∧ (h = 4 → y = 3 → 1 ≤ x) ∧ (h = 5 → y = 4 → x ≤ 2)
instance (h x y) : Decidable (decRead h x y) := by unfold decRead; infer_instance

def decWord (h : Nat) (b : Bool) : List Bool :=
  if h = 4 then
    if b then [R,L,R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,L,L,L,R,L,R,R,R,R,L,L,L,L,R,L]
    else [R,L,R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,L]
  else
    if b then [L,R,L,L,L,L,R,L,L,L,L,R,R,R,R,L,R,L,R,L,L,R]
    else [L,R,L,R,R,L,R,L,R,R,R,R,L,R]

theorem dec_check : ([4,5] : List Nat).all (fun h => [true,false].all fun b =>
    followB (decWord h b) (decState h b) &&
    (evS (decWord h b) (decState h b)).all (fun e => decide (decRead h e.1 e.2.1)) &&
    finS (decWord h b) (decState h b) == ((h:Int),(h:Int)-(if b then 4 else 2),1,0)) = true := by
  decide +kernel

/-- Reader with lower left cell `(u,v)`: entered at `(u,v+2)` going east, it leaves at the right
side, in row `v+h-2` for a white register and in row `v+h-4` for a black one, both going east. -/
theorem dec_goes (h : Nat) (hh : h = 4 ∨ h = 5) (b : Bool) (s : State) (u v : Int)
    (hp : pose s = (u,v+2,1,0))
    (hc : ∀ x y, decRead h x y → s.black (u+x) (v+y) = (decState h b).black x y) :
    Goes s (u+(h:Int),v+(h:Int)-(if b then 4 else 2),1,0) (fun a c => decRead h (a-u) (c-v))
      (decWord h b).length := by
  have hk := List.all_eq_true.1 (List.all_eq_true.1 dec_check h (by simpa using hh)) b (by simp)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨h1,h2⟩,h3⟩ := hk
  have hf := followB_sound _ _ h1
  simp only [pose, Prod.mk.injEq] at hp
  have hs : SameOn (decRead h) (decState h b) (translate (-u) (-v) s) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [decState, translate]; omega
    · simp only [decState, translate]; omega
    · simp only [decState, translate]; omega
    · simp only [decState, translate]; omega
    · intro x y hr
      simp only [translate]
      rw [show x - -u = u+x by omega, show y - -v = v+y by omega]
      exact (hc x y hr).symm
  have hg := foll_same _ _ _ _ hf hs h2
  have hq := (good_of_foll _ _ hg.1).2
  have he : finS (decWord h b) (translate (-u) (-v) s) = finS (decWord h b) (decState h b) := by
    simp only [finS, ← hs.1, ← hs.2.1, ← hs.2.2.1, ← hs.2.2.2.1]
  rw [he, h3, translate_run] at hq
  constructor
  · simp only [translate, Prod.mk.injEq] at hq
    simp only [pose, Prod.mk.injEq]
    omega
  · intro a c hn
    have hr := foll_frame _ _ hg.1 (a-u) (c-v) (by
      intro e hm hh
      have : evS (decWord h b) (translate (-u) (-v) s) = evS (decWord h b) (decState h b) := by
        simp only [evS, ← hs.1, ← hs.2.1, ← hs.2.2.1, ← hs.2.2.2.1]
      rw [this] at hm
      have := h2 e hm
      rw [hh.1, hh.2] at this; exact hn this)
    rw [translate_run] at hr
    simp only [translate] at hr
    rw [show a-u- -u=a by omega, show c-v- -v=c by omega] at hr
    exact hr

end Switch12
