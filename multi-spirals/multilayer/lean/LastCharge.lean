import Std
namespace CyclicLast

def Alt : Bool → List Bool → Prop
 | _, [] => True
 | s,c::cs => s=c ∧ Alt (!s) cs

def charge : List Bool → Int
 | [] => 0
 | c::cs => (if c then -1 else 1) + charge cs

/-- An alternating nonempty visit list begins with its prescribed color;
    its signed charge determines the last color. -/
theorem last_charge (s : Bool) (w : List Bool) (c : Bool)
    (h : Alt s w) (hl : w.getLast? = some c) :
    charge w = (if s then -1 else 0) + (if c then 0 else 1) := by
  induction w generalizing s with
  | nil => simp at hl
  | cons a as ih =>
    rcases h with ⟨rfl,h⟩
    cases as with
    | nil =>
      simp at hl
      subst c
      cases s <;> decide
    | cons b bs =>
      have he : (b::bs).getLast? = some c := by simpa using hl
      have q := ih (!s) h he
      cases s <;> simp [charge] at q ⊢ <;> omega

theorem last_white_of_odd_charge (w : List Bool) (c : Bool)
    (h : Alt false w) (hl : w.getLast? = some c) (hc : charge w = 1) :
    c = false := by
  have q := last_charge false w c h hl
  cases c <;> simp_all

#print axioms last_charge
#print axioms last_white_of_odd_charge
end CyclicLast
