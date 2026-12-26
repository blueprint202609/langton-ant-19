import Box
/-! A whole row of boxes, walked from one end to the other. -/
namespace AntCircuit
open Langton Switch12

/-- left column of the box met at time `j` in a row of `N` boxes -/
def left (w : Bool) (N j : Nat) : Int := if w then 18*((N:Int)-1-(j:Int))+1 else 18*(j:Int)+1

/-- pose before the box met at time `j`, on rail `c`, in the row with lowest line `v` -/
def at_ (w : Bool) (N : Nat) (v : Int) (j : Nat) (c : Bool) : Int × Int × Int × Int :=
  if w then (18*((N:Int)-(j:Int)),v+(height c:Int),-1,0) else (18*(j:Int)+1,v+(height c:Int),1,0)

/-- rail before the box met at time `j` -/
def rails (bx : Nat → Box) (t : Nat → Bool) (c : Bool) : Nat → Bool
  | 0 => c
  | j+1 => (bx j).rail (rails bx t c j) (t j)

theorem start_at {b : Box} {w N v j c} (hw : b.west = w) : b.start (left w N j) v c = at_ w N v j c := by
  unfold Box.start left at_; rw [hw]
  cases w <;> simp only [if_true, Bool.false_eq_true, if_false]
  exact pose_eq (by omega) rfl
theorem stop_at {b : Box} {w N v j c} (hw : b.west = w) : b.stop (left w N j) v c = at_ w N v (j+1) c := by
  unfold Box.stop left at_; rw [hw]
  cases w <;> simp only [if_true, Bool.false_eq_true, if_false] <;> exact pose_eq (by omega) rfl

theorem apart {w N v i j x y} (h : i ≠ j) (h1 : Cells (left w N i) v x y) : ¬ Cells (left w N j) v x y := by
  unfold Cells left at *
  cases w <;> simp only [if_true, Bool.false_eq_true, if_false] at * <;> omega

/-- **One row.**  Every box sees its register `t i`; the register below gets the colour `out`. -/
theorem sweep (w : Bool) (N : Nat) (v : Int) (bx : Nat → Box) (t : Nat → Bool) (c : Bool)
    (hw : ∀ i, (bx i).west = w) (m : Nat) : ∀ (j : Nat) (s : State), j+m = N →
    pose s = at_ w N v j (rails bx t c j) →
    (∀ i, j ≤ i → i < N → Drawn (bx i) (left w N i) v (t i) s) →
    ∃ n, Walk s n (at_ w N v N (rails bx t c N)) (fun x y => ∃ i, j ≤ i ∧ i < N ∧ Cells (left w N i) v x y) ∧
      ∀ i, j ≤ i → i < N → ∀ x, (x = left w N i+8 ∨ x = left w N i+9) →
        (run n s).black x (v-1) = (bx i).out (rails bx t c i) (t i) := by
  induction m with
  | zero =>
    intro j s hj hp _
    obtain rfl : j = N := by omega
    exact ⟨0,Walk.nil hp,fun i h1 h2 => by omega⟩
  | succ m ih =>
    intro j s hj hp hd
    have hjN : j < N := by omega
    obtain ⟨n,h1,h2⟩ := box_walk (bx j) (left w N j) v (rails bx t c j) (t j) s
      (hp.trans (start_at (hw j)).symm) (hd j (Nat.le_refl j) hjN)
    rw [stop_at (hw j)] at h1
    obtain ⟨k,h3,h4⟩ := ih (j+1) (run n s) (by omega) h1.1 fun i hi hN =>
      (hd i (by omega) hN).congr fun x y hc => h1.keep (apart (by omega) hc)
    refine ⟨n+k,(h1.mono fun x y h => ⟨j,Nat.le_refl j,hjN,h⟩).trans
      (h3.mono fun x y ⟨i,h,h'⟩ => ⟨i,by omega,h'⟩),fun i hi hN x hx => ?_⟩
    rw [run_add]
    by_cases hij : i = j
    · subst hij
      have hc : Cells (left w N i) v x (v-1) := Or.inr ⟨rfl,hx⟩
      rw [h3.keep fun ⟨i',h5,_,h6⟩ => apart (by omega) hc h6]
      exact h2 x hx
    · exact h4 i (by omega) hN x hx

end AntCircuit
