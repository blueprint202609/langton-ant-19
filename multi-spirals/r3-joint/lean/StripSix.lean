import Init
namespace StripSix
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev XY := Int × Int
def wall : List Bool := [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false]
def unit (d : Nat) : XY := if d = 0 then (0,1) else if d = 1 then (1,0) else if d = 2 then (0,-1) else (-1,0)
def trace (p : XY) (d : Nat) : List Bool → List (XY × Bool)
 | [] => []
 | c::cs =>
   let e := (d + (if c then 3 else 1))%4
   let u := unit e
   (p,c) :: trace (p.1+u.1,p.2+u.2) e cs
abbrev Event := Int × Nat × Int × Nat × Bool
def traceV := (trace (0,0) 0 wall).zipIdx
def events (rows : List (Int × Int)) (yp h : Int) : List Event :=
  rows.zipIdx.flatMap fun ((a,Y),i) =>
    traceV.filterMap fun (((x,y),c),j) =>
      if (Y+y)%6 == yp && (a+x-y)%4 == h then
        some (-Y-y,i,x,j,c) else none
def before (a b : Event) : Bool :=
  if a.1 != b.1 then decide (a.1 < b.1)
  else if a.2.1 != b.2.1 then decide (a.2.1 < b.2.1)
  else if a.2.2.1 != b.2.2.1 then decide (a.2.2.1 < b.2.2.1)
  else decide (a.2.2.2.1 ≤ b.2.2.2.1)
def ins (a : Event) : List Event → List Event
  | [] => [a]
  | b::bs => if before a b then a::b::bs else b::ins a bs
def sortEvents : List Event → List Event
  | [] => []
  | a::as => ins a (sortEvents as)
def alternating : List Bool → Bool → Bool
  | [], _ => true
  | c::cs, b => (c == b) && alternating cs (!b)
def strip (rows : List (Int × Int)) : Bool :=
  (List.range 6).all fun y =>
    (List.range 4).all fun h =>
      alternating ((sortEvents (events rows (Int.ofNat y) (Int.ofNat h))).map fun e => e.2.2.2.2) false

def permutations3 (a b c : Int) : List (Int × Int × Int) :=
 [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

/-- Only even gaps not divisible by six remain after the residue-count theorem,
and gaps greater than four can be compressed modulo six. -/
def representatives : List (List (Int × Int)) :=
  ([2,4,8,10] : List Int).flatMap fun g =>
    ([2,4,8,10] : List Int).flatMap fun h =>
      if (g+h)%6 == 0 then [] else
      (permutations3 0 g (g+h)).flatMap fun (a,b,c) =>
        (List.range 4).flatMap fun p =>
          (List.range 4).map fun q => [(0,a),(Int.ofNat p,b),(Int.ofNat q,c)]

theorem representative_count : representatives.length = 768 := by decide
theorem sole_strip : representatives.filter strip = [[(0,0),(0,2),(0,4)]] := by decide +kernel
#print axioms representative_count
#print axioms sole_strip
end StripSix
