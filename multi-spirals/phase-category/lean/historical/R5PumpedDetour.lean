import Lean
namespace R5PumpedDetour
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev Pose := Int × Int × Nat
abbrev Read := Int × Int × Bool
def step (p : Pose) (left : Bool) : Pose :=
  let h := (p.2.2 + if left then 3 else 1) % 4
  (p.1 + (if h=1 then 1 else if h=3 then -1 else 0),
   p.2.1 + (if h=0 then 1 else if h=2 then -1 else 0),h)
def walk : Pose → List Bool → List Read
  | _,[] => []
  | p,b::bs => (p.1-p.2.1,p.2.1,b)::walk (step p b) bs
def qpose : Pose → List Bool → Pose
  | p,[] => p
  | p,b::bs => qpose (step p b) bs
def V : List Bool := [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false]
def P : List Bool := [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,true,false]
def B : List Bool := [false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,false,true,false]
def S : List Bool := [false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false]

def repeatWord (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ repeatWord w n
def coreWord (n : Nat) : List Bool := P ++ repeatWord B (n-1) ++ S
def tailWord (n : Nat) : List Bool :=
  repeatWord V 8 ++ coreWord n ++ repeatWord V 8
def readList (n : Nat) : List Read := walk (8*(Int.ofNat n-1)+32,0,0) (tailWord n)
def insertY (r : Read) : List Read → List Read
  | [] => [r]
  | a::as => if r.2.1>a.2.1 then r::a::as else a::insertY r as
def atRay (A : List Read) (u r : Int) : List Bool :=
  ((A.filter (fun a => decide (a.1=u ∧ a.2.1%2=r))).foldl
    (fun l x => insertY x l) []).map (fun a => a.2.2)
def scan : Bool → List Bool → Option Bool
  | c,[] => some c
  | c,a::as => if c=a then scan (!c) as else none
def base : List (Int × Int) := [(-6,0),(-5,1),(-3,0),(-2,1),(-1,0),(0,0),(0,1),(1,1)]
def expected (n : Nat) (u r : Int) : Bool :=
  (List.range n).any (fun k => base.any (fun a => decide (u=a.1+8*Int.ofNat k ∧ r=a.2)))
def check (n : Nat) : Bool :=
  let A := readList n
  (List.range (33+8*(n-1))).all (fun i =>
    let u := Int.ofNat i-20
    ([0,1] : List Int).all (fun r =>
      decide (scan false (atRay A u r) = some (expected n u r))))
theorem prefix_end : qpose (0,0,0) P = (-4,0,0) := by decide
theorem block_end : qpose (-4,0,0) B = (-12,0,0) := by decide
theorem suffix_end : qpose (-4,0,0) S = (-12,0,0) := by decide
theorem v_end : qpose (0,0,0) V = (-4,0,0) := by decide
theorem test1 : check 1 = true := by decide
theorem test2 : check 2 = true := by decide
theorem test3 : check 3 = true := by decide
theorem test4 : check 4 = true := by decide
theorem test5 : check 5 = true := by decide
theorem test6 : check 6 = true := by decide
#print axioms test1
#print axioms test2
#print axioms test3
#print axioms test4
#print axioms test5
#print axioms test6
end R5PumpedDetour
