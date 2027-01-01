import Lean
namespace R5PumpingRelation
def iter {A : Type} (f : A → A) : Nat → A → A
| 0, x => x
| n+1, x => f (iter f n x)
theorem iter_add {A : Type} (f : A → A) (a b : Nat) (x : A) :
  iter f (a+b) x = iter f b (iter f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => simp [iter,ih,Nat.add_succ]
theorem loop_pumps {A : Type} (f : A → A) (x : A) (a p : Nat)
    (h : iter f a x = iter f (a+p) x) (n : Nat) :
    iter f (a+n) x = iter f (a+p+n) x := by
  rw [iter_add,iter_add,h]
-- The physical prefix has support [7+4k,23+4k], the suffix
-- support is [-23,13]. Only k=0,1 can overlap.
theorem separated_after_two (k : Nat) (hk : k ≥ 2) (u v : Int)
    (hu : u ≥ 7+4*(k:Int)) (hv : v ≤ 13) : v < u := by omega
theorem shift_keeps_gap (k : Nat) :
    (16+4*(k:Int))-13-1 = 2+4*(k:Int) := by omega
#print axioms iter_add
#print axioms loop_pumps
#print axioms separated_after_two
#print axioms shift_keeps_gap
end R5PumpingRelation
