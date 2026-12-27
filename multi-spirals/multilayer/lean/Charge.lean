import Std
namespace AntCharge

def Alt : Bool → List Bool → Prop
 | _, [] => True
 | s, c::cs => s=c ∧ Alt (!s) cs

def charge : List Bool → Int
 | [] => 0
 | c::cs => (if c then -1 else 1) + charge cs

theorem charge_alternating (s : Bool) (L : List Bool) (h : Alt s L) :
    (if s then -1 else 0) ≤ charge L ∧ charge L ≤ (if s then 0 else 1) := by
  induction L generalizing s with
  | nil => cases s <;> decide
  | cons c cs ih =>
    rcases h with ⟨rfl,h⟩
    have v := ih (!s) h
    cases s <;> simp [charge] at v ⊢ <;> omega

theorem charge_white (L : List Bool) (h : Alt false L) :
    charge L = 0 ∨ charge L = 1 := by
  have q := charge_alternating false L h
  simp at q
  omega

theorem charge_append (a b : List Bool) : charge (a++b) = charge a + charge b := by
  induction a with
  | nil => simp [charge]
  | cons c cs ih => simp [charge,ih,Int.add_assoc]

/-- Exact modular wall connection condition. A change in wall length is
    invisible to the longitudinal coordinate modulo four. -/
theorem wall_connection (u v u0 v0 x y x0 y0 cX cY a a0 : Int)
    (hx : u = cX-y) (hx0 : u0 = cX-y0)
    (hy : v-4*a = cY+x) (hy0 : v0-4*a0 = cY+x0) :
    -(u-u0) = y-y0 ∧ (v-v0)%4 = (x-x0)%4 := by omega

theorem scalar_dual (w q : Int) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    w*q ≤ max w 0 := by
  have h : q=0 ∨ q=1 := by omega
  rcases h with rfl|rfl <;> simp [Int.mul_zero,Int.mul_one] <;> omega

#print axioms charge_white
#print axioms charge_append
#print axioms wall_connection
#print axioms scalar_dual
end AntCharge
