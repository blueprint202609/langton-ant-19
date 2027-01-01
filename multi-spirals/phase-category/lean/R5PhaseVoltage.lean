import Lean
namespace R5PhaseVoltage
-- A common physical translation preserving posture parity (C=0).
-- Phase = (u/2 mod 2, y mod 2).
abbrev Phase := Bool × Bool
def zero : Phase := (false,false)
def add (a b : Phase) : Phase := (Bool.xor a.1 b.1, Bool.xor a.2 b.2)
-- A quarter turn sends (u/2,y) to (u/2+y,y) mod 2.
def act (c : Bool) (a : Phase) : Phase :=
  (Bool.xor a.1 (c && a.2), a.2)
structure Affine where
  twist : Bool
  voltage : Phase
  deriving DecidableEq
def run (f : Affine) (a : Phase) : Phase := add (act f.twist a) f.voltage
def comp (f g : Affine) : Affine :=
  ⟨Bool.xor g.twist f.twist,add (act g.twist f.voltage) g.voltage⟩
theorem action_composition (f g : Affine) (a : Phase) :
    run (comp f g) a = run g (run f a) := by
  rcases f with ⟨t,x,y⟩
  rcases g with ⟨s,u,v⟩
  rcases a with ⟨a,b⟩
  cases t <;> cases s <;> cases x <;> cases y <;> cases u <;> cases v <;> cases a <;> cases b <;> decide
theorem neutral_loop (f : Affine) (h : f.twist = false) (a : Phase) :
    run f a = a ↔ f.voltage = zero := by
  rcases f with ⟨t,x,y⟩
  rcases a with ⟨a,b⟩
  cases t <;> cases x <;> cases y <;> cases a <;> cases b <;> simp_all [run,act,add,zero]
-- A tunable outgoing common translation in a fixed seam contributes one
-- parameter. Every other fixed affine suffix is invertible. For an
-- even-winding loop, the unique correction is independent of the
-- starting phase.
theorem unique_adjustment (pre post : Affine) (h : pre.twist = post.twist) :
    ∃ v : Phase, (∀ a, run post (add (run pre a) v) = a) ∧
      ∀ w : Phase, (∃ a, run post (add (run pre a) w) = a) → w = v := by
  let v := add pre.voltage (act post.twist post.voltage)
  refine ⟨v, ?_, ?_⟩
  · intro a
    rcases pre with ⟨t,x,y⟩
    rcases post with ⟨s,u,z⟩
    rcases a with ⟨a,b⟩
    cases t <;> cases s <;> cases x <;> cases y <;> cases u <;> cases z <;> cases a <;> cases b <;> simp_all [v,run,add,act]
  · intro w hw
    obtain ⟨a,ha⟩ := hw
    rcases pre with ⟨t,x,y⟩
    rcases post with ⟨s,u,z⟩
    rcases a with ⟨a,b⟩
    rcases w with ⟨c,d⟩
    cases t <;> cases s <;> cases x <;> cases y <;> cases u <;> cases z <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [v,run,add,act]
#print axioms action_composition
#print axioms neutral_loop
#print axioms unique_adjustment
end R5PhaseVoltage
