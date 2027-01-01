import Lean
namespace R5PureVTail
set_option maxRecDepth 100000
set_option maxHeartbeats 0
structure Pose where
 x : Int
 y : Int
 h : Nat
 deriving DecidableEq, Repr
structure Event where
 u : Int
 y : Int
 t : Int
 left : Bool
 deriving DecidableEq, Repr
def step (p : Pose) (b : Bool) : Pose :=
 let h := (p.h + if b then 3 else 1) % 4
 match h with
 | 0 => ⟨p.x,p.y+1,h⟩
 | 1 => ⟨p.x+1,p.y,h⟩
 | 2 => ⟨p.x,p.y-1,h⟩
 | _ => ⟨p.x-1,p.y,h⟩
def V : List Bool := [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false]
def walk : List Bool → Pose → Int → List Event × Pose
 | [],p,_ => ([],p)
 | c::w,p,t =>
   let z := walk w (step p c) (t+1)
   (⟨p.x-p.y,p.y,t,c⟩::z.1,z.2)
def ev := (walk V ⟨0,0,0⟩ 0).1
def key (e : Event) : Int := e.t+8*e.u
def precedes (a b : Event) : Bool := decide (a.y>b.y ∨ (a.y=b.y ∧ key a<=key b))
def insertEvent (e : Event) : List Event → List Event
 | [] => [e]
 | x::xs => if precedes e x then e::x::xs else x::insertEvent e xs
def sort : List Event → List Event
 | [] => []
 | x::xs => insertEvent x (sort xs)
def colors (r p : Int) : List Bool :=
 (sort (ev.filter (fun e => decide (e.u%4=r ∧ e.y%2=p)))).map Event.left
def alternating : List Bool → Bool
 | [] => true
 | [_] => true
 | a::b::xs => (a != b) && alternating (b::xs)
def valid (L : List Bool) : Bool :=
 !L.isEmpty && (L.head? == some false) && (L.getLast? == some true) && alternating L
theorem V_displacement : (walk V ⟨0,0,0⟩ 0).2 = ⟨-4,0,0⟩ := by decide
theorem V_all_eight_rays :
 valid (colors 0 0)=true ∧ valid (colors 0 1)=true ∧
 valid (colors 1 0)=true ∧ valid (colors 1 1)=true ∧
 valid (colors 2 0)=true ∧ valid (colors 2 1)=true ∧
 valid (colors 3 0)=true ∧ valid (colors 3 1)=true := by decide
-- For a ray u, the unique translated occurrence has time t+32*n.
-- Ordering by t+8*v is exactly that order, up to the shared -8*u.
theorem periodic_time_key (t v u n : Int) (h : v-u=4*n) :
 t+32*n=t+8*v-8*u := by omega
theorem tail_below (v u n : Int) (h : u=v-4*n) (hu : u<v) : 0<n := by omega
theorem tail_above (v u n : Int) (h : u=v-4*n) (hu : v<u) : n<0 := by omega
#print axioms V_displacement
#print axioms V_all_eight_rays
#print axioms periodic_time_key
#print axioms tail_below
#print axioms tail_above
end R5PureVTail
