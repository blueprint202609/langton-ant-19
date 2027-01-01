import Lean
namespace R5PumpedProfile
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


abbrev Timed := Int × Int × Int × Bool

def timedAux : Pose → Int → List Bool → List Timed
 | _,_,[] => []
 | p,t,b::bs => (p.1-p.2.1,p.2.1,t,b)::timedAux (step p b) (t+1) bs
def timed (p : Pose) (w : List Bool) := timedAux p 0 w
def pv : List Timed := [(0,0,0,false),(1,0,1,false),(2,-1,2,false),(1,-1,3,true),(2,-2,4,false),(1,-2,5,true),(2,-3,6,true),(3,-3,7,true),(2,-2,8,true),(1,-2,9,false),(0,-1,10,false),(1,-1,11,false),(2,-2,12,false),(1,-2,13,true),(2,-3,14,false),(1,-3,15,true),(2,-4,16,true),(3,-4,17,true),(2,-3,18,true),(1,-3,19,false),(0,-2,20,true),(-1,-2,21,false),(-2,-1,22,false),(-1,-1,23,false),(0,-2,24,false),(-1,-2,25,true),(0,-3,26,true),(1,-3,27,true),(0,-2,28,true),(-1,-2,29,false),(-2,-1,30,true),(-3,-1,31,false)]
theorem pv_exact : timed (0,0,0) V = pv := by decide
def pp : List Timed := [(0,0,0,false),(1,0,1,false),(2,-1,2,false),(1,-1,3,true),(2,-2,4,false),(1,-2,5,true),(2,-3,6,true),(3,-3,7,true),(2,-2,8,true),(1,-2,9,false),(0,-1,10,false),(1,-1,11,false),(2,-2,12,false),(1,-2,13,true),(2,-3,14,false),(1,-3,15,true),(2,-4,16,true),(3,-4,17,true),(2,-3,18,true),(1,-3,19,false),(0,-2,20,true),(-1,-2,21,false),(-2,-1,22,true),(-3,-1,23,false)]
theorem pp_exact : timed (0,0,0) P = pp := by decide
def pb : List Timed := [(-4,0,0,false),(-3,0,1,true),(-4,1,2,false),(-3,1,3,false),(-2,0,4,false),(-3,0,5,false),(-4,1,6,true),(-5,1,7,true),(-4,0,8,true),(-3,0,9,true),(-4,1,10,false),(-3,1,11,true),(-4,2,12,false),(-3,2,13,false),(-2,1,14,false),(-3,1,15,false),(-4,2,16,true),(-5,2,17,false),(-6,3,18,false),(-5,3,19,false),(-4,2,20,false),(-5,2,21,true),(-4,1,22,true),(-3,1,23,true),(-4,2,24,true),(-5,2,25,false),(-6,3,26,true),(-7,3,27,false),(-8,4,28,false),(-7,4,29,false),(-6,3,30,false),(-7,3,31,true),(-6,2,32,false),(-7,2,33,true),(-6,1,34,true),(-5,1,35,false),(-4,0,36,false),(-5,0,37,true),(-4,-1,38,false),(-5,-1,39,true),(-4,-2,40,true),(-3,-2,41,false),(-2,-3,42,false),(-3,-3,43,true),(-2,-4,44,true),(-1,-4,45,true),(-2,-3,46,true),(-3,-3,47,false),(-4,-2,48,false),(-3,-2,49,true),(-4,-1,50,true),(-5,-1,51,false),(-6,0,52,true),(-7,0,53,false),(-8,1,54,false),(-7,1,55,false),(-6,0,56,false),(-7,0,57,true),(-6,-1,58,false),(-7,-1,59,true),(-6,-2,60,true),(-5,-2,61,false),(-4,-3,62,false),(-5,-3,63,true),(-4,-4,64,true),(-3,-4,65,false),(-2,-5,66,false),(-3,-5,67,true),(-2,-6,68,false),(-3,-6,69,true),(-2,-7,70,true),(-1,-7,71,false),(0,-8,72,false),(-1,-8,73,false),(-2,-7,74,false),(-1,-7,75,true),(-2,-6,76,true),(-3,-6,77,false),(-4,-5,78,true),(-5,-5,79,false),(-6,-4,80,false),(-5,-4,81,true),(-6,-3,82,true),(-7,-3,83,false),(-8,-2,84,true),(-9,-2,85,false),(-10,-1,86,true),(-11,-1,87,false)]
theorem pb_exact : timed (-4,0,0) B = pb := by decide
def ps : List Timed := [(-4,0,0,false),(-3,0,1,true),(-4,1,2,false),(-3,1,3,false),(-2,0,4,false),(-3,0,5,false),(-4,1,6,true),(-5,1,7,true),(-4,0,8,true),(-3,0,9,true),(-4,1,10,false),(-3,1,11,true),(-4,2,12,false),(-3,2,13,false),(-2,1,14,false),(-3,1,15,false),(-4,2,16,true),(-5,2,17,false),(-6,3,18,false),(-5,3,19,false),(-4,2,20,false),(-5,2,21,true),(-4,1,22,true),(-3,1,23,true),(-4,2,24,true),(-5,2,25,false),(-6,3,26,true),(-7,3,27,false),(-8,4,28,false),(-7,4,29,false),(-6,3,30,false),(-7,3,31,true),(-6,2,32,false),(-7,2,33,true),(-6,1,34,true),(-5,1,35,false),(-4,0,36,false),(-5,0,37,true),(-4,-1,38,false),(-5,-1,39,true),(-4,-2,40,true),(-3,-2,41,false),(-2,-3,42,false),(-3,-3,43,true),(-2,-4,44,true),(-1,-4,45,true),(-2,-3,46,true),(-3,-3,47,false),(-4,-2,48,false),(-3,-2,49,true),(-4,-1,50,true),(-5,-1,51,false),(-6,0,52,true),(-7,0,53,false),(-8,1,54,false),(-7,1,55,false),(-6,0,56,false),(-7,0,57,true),(-6,-1,58,false),(-7,-1,59,true),(-6,-2,60,true),(-5,-2,61,false),(-4,-3,62,false),(-5,-3,63,true),(-4,-4,64,true),(-3,-4,65,false),(-2,-5,66,false),(-3,-5,67,true),(-2,-6,68,false),(-3,-6,69,true),(-2,-7,70,true),(-1,-7,71,false),(0,-8,72,false),(-1,-8,73,false),(-2,-7,74,false),(-1,-7,75,true),(-2,-6,76,true),(-3,-6,77,false),(-4,-5,78,true),(-5,-5,79,false),(-6,-4,80,false),(-5,-4,81,true),(-6,-3,82,true),(-7,-3,83,false),(-8,-2,84,true),(-9,-2,85,false),(-10,-1,86,false),(-9,-1,87,false),(-8,-2,88,false),(-9,-2,89,true),(-8,-3,90,true),(-7,-3,91,true),(-8,-2,92,true),(-9,-2,93,false),(-10,-1,94,true),(-11,-1,95,false)]
theorem ps_exact : timed (-4,0,0) S = ps := by decide

def translateAt (A : List Timed) (u r d τ : Int) : List Timed :=
  (A.filter (fun a => decide (a.1+d=u ∧ a.2.1%2=r))).map
    (fun a => (u,a.2.1,a.2.2.1+τ,a.2.2.2))
def selectV (u r d τ : Int) (pre : Bool) : List Timed :=
  (pv.filter (fun a =>
    let diff := a.1+d-u
    decide (diff%4=0 ∧ a.2.1%2=r ∧ (if pre then diff<0 else 0≤diff)))).map
      (fun a => (u,a.2.1,a.2.2.1+τ+8*(a.1+d-u),a.2.2.2))
def insertEvent (a : Timed) : List Timed → List Timed
 | [] => [a]
 | b::bs => if a.2.1>b.2.1 ∨ (a.2.1=b.2.1 ∧ a.2.2.1<b.2.2.1)
    then a::b::bs else b::insertEvent a bs
def readProfile (n : Nat) (u r : Int) : List Bool :=
  let m := Int.ofNat n
  let pre := selectV u r (8*(m-1)) 0 true
  let pref := translateAt pp u r (8*(m-1)) 0
  let blocks := (List.range (n-1)).foldl (fun acc k =>
    let j := Int.ofNat k+1
    acc ++ translateAt pb u r (8*j) (24+88*(m-1-j))) []
  let suff := translateAt ps u r 0 (24+88*(m-1))
  let post := selectV u r (-12) (88*m+32) false
  ((pre++pref++blocks++suff++post).foldl (fun l x => insertEvent x l) []).map
       (fun a => a.2.2.2)
def testRay (n : Nat) (u r : Int) : Bool :=
  decide (scan false (readProfile n u r) = some (expected n u r))
theorem n1_um16_r0 : testRay 1 (-16) 0 = true := by decide
theorem n1_um16_r1 : testRay 1 (-16) 1 = true := by decide
theorem n1_um15_r0 : testRay 1 (-15) 0 = true := by decide
theorem n1_um15_r1 : testRay 1 (-15) 1 = true := by decide
theorem n1_um14_r0 : testRay 1 (-14) 0 = true := by decide
theorem n1_um14_r1 : testRay 1 (-14) 1 = true := by decide
theorem n1_um13_r0 : testRay 1 (-13) 0 = true := by decide
theorem n1_um13_r1 : testRay 1 (-13) 1 = true := by decide
theorem n1_um12_r0 : testRay 1 (-12) 0 = true := by decide
theorem n1_um12_r1 : testRay 1 (-12) 1 = true := by decide
theorem n1_um11_r0 : testRay 1 (-11) 0 = true := by decide
theorem n1_um11_r1 : testRay 1 (-11) 1 = true := by decide
theorem n1_um10_r0 : testRay 1 (-10) 0 = true := by decide
theorem n1_um10_r1 : testRay 1 (-10) 1 = true := by decide
theorem n1_um9_r0 : testRay 1 (-9) 0 = true := by decide
theorem n1_um9_r1 : testRay 1 (-9) 1 = true := by decide
theorem n1_um8_r0 : testRay 1 (-8) 0 = true := by decide
theorem n1_um8_r1 : testRay 1 (-8) 1 = true := by decide
theorem n1_um7_r0 : testRay 1 (-7) 0 = true := by decide
theorem n1_um7_r1 : testRay 1 (-7) 1 = true := by decide
theorem n1_um6_r0 : testRay 1 (-6) 0 = true := by decide
theorem n1_um6_r1 : testRay 1 (-6) 1 = true := by decide
theorem n1_um5_r0 : testRay 1 (-5) 0 = true := by decide
theorem n1_um5_r1 : testRay 1 (-5) 1 = true := by decide
theorem n1_um4_r0 : testRay 1 (-4) 0 = true := by decide
theorem n1_um4_r1 : testRay 1 (-4) 1 = true := by decide
theorem n1_um3_r0 : testRay 1 (-3) 0 = true := by decide
theorem n1_um3_r1 : testRay 1 (-3) 1 = true := by decide
theorem n1_um2_r0 : testRay 1 (-2) 0 = true := by decide
theorem n1_um2_r1 : testRay 1 (-2) 1 = true := by decide
theorem n1_um1_r0 : testRay 1 (-1) 0 = true := by decide
theorem n1_um1_r1 : testRay 1 (-1) 1 = true := by decide
theorem n1_u0_r0 : testRay 1 (0) 0 = true := by decide
theorem n1_u0_r1 : testRay 1 (0) 1 = true := by decide
theorem n1_u1_r0 : testRay 1 (1) 0 = true := by decide
theorem n1_u1_r1 : testRay 1 (1) 1 = true := by decide
theorem n1_u2_r0 : testRay 1 (2) 0 = true := by decide
theorem n1_u2_r1 : testRay 1 (2) 1 = true := by decide
theorem n1_u3_r0 : testRay 1 (3) 0 = true := by decide
theorem n1_u3_r1 : testRay 1 (3) 1 = true := by decide
theorem n1_u4_r0 : testRay 1 (4) 0 = true := by decide
theorem n1_u4_r1 : testRay 1 (4) 1 = true := by decide
theorem n1_u5_r0 : testRay 1 (5) 0 = true := by decide
theorem n1_u5_r1 : testRay 1 (5) 1 = true := by decide
theorem n1_u6_r0 : testRay 1 (6) 0 = true := by decide
theorem n1_u6_r1 : testRay 1 (6) 1 = true := by decide
theorem n1_u7_r0 : testRay 1 (7) 0 = true := by decide
theorem n1_u7_r1 : testRay 1 (7) 1 = true := by decide
theorem n1_u8_r0 : testRay 1 (8) 0 = true := by decide
theorem n1_u8_r1 : testRay 1 (8) 1 = true := by decide
theorem n2_um16_r0 : testRay 2 (-16) 0 = true := by decide
theorem n2_um16_r1 : testRay 2 (-16) 1 = true := by decide
theorem n2_um15_r0 : testRay 2 (-15) 0 = true := by decide
theorem n2_um15_r1 : testRay 2 (-15) 1 = true := by decide
theorem n2_um14_r0 : testRay 2 (-14) 0 = true := by decide
theorem n2_um14_r1 : testRay 2 (-14) 1 = true := by decide
theorem n2_um13_r0 : testRay 2 (-13) 0 = true := by decide
theorem n2_um13_r1 : testRay 2 (-13) 1 = true := by decide
theorem n2_um12_r0 : testRay 2 (-12) 0 = true := by decide
theorem n2_um12_r1 : testRay 2 (-12) 1 = true := by decide
theorem n2_um11_r0 : testRay 2 (-11) 0 = true := by decide
theorem n2_um11_r1 : testRay 2 (-11) 1 = true := by decide
theorem n2_um10_r0 : testRay 2 (-10) 0 = true := by decide
theorem n2_um10_r1 : testRay 2 (-10) 1 = true := by decide
theorem n2_um9_r0 : testRay 2 (-9) 0 = true := by decide
theorem n2_um9_r1 : testRay 2 (-9) 1 = true := by decide
theorem n2_um8_r0 : testRay 2 (-8) 0 = true := by decide
theorem n2_um8_r1 : testRay 2 (-8) 1 = true := by decide
theorem n2_um7_r0 : testRay 2 (-7) 0 = true := by decide
theorem n2_um7_r1 : testRay 2 (-7) 1 = true := by decide
theorem n2_um6_r0 : testRay 2 (-6) 0 = true := by decide
theorem n2_um6_r1 : testRay 2 (-6) 1 = true := by decide
theorem n2_um5_r0 : testRay 2 (-5) 0 = true := by decide
theorem n2_um5_r1 : testRay 2 (-5) 1 = true := by decide
theorem n2_um4_r0 : testRay 2 (-4) 0 = true := by decide
theorem n2_um4_r1 : testRay 2 (-4) 1 = true := by decide
theorem n2_um3_r0 : testRay 2 (-3) 0 = true := by decide
theorem n2_um3_r1 : testRay 2 (-3) 1 = true := by decide
theorem n2_um2_r0 : testRay 2 (-2) 0 = true := by decide
theorem n2_um2_r1 : testRay 2 (-2) 1 = true := by decide
theorem n2_um1_r0 : testRay 2 (-1) 0 = true := by decide
theorem n2_um1_r1 : testRay 2 (-1) 1 = true := by decide
theorem n2_u0_r0 : testRay 2 (0) 0 = true := by decide
theorem n2_u0_r1 : testRay 2 (0) 1 = true := by decide
theorem n2_u1_r0 : testRay 2 (1) 0 = true := by decide
theorem n2_u1_r1 : testRay 2 (1) 1 = true := by decide
theorem n2_u2_r0 : testRay 2 (2) 0 = true := by decide
theorem n2_u2_r1 : testRay 2 (2) 1 = true := by decide
theorem n2_u3_r0 : testRay 2 (3) 0 = true := by decide
theorem n2_u3_r1 : testRay 2 (3) 1 = true := by decide
theorem n2_u4_r0 : testRay 2 (4) 0 = true := by decide
theorem n2_u4_r1 : testRay 2 (4) 1 = true := by decide
theorem n2_u5_r0 : testRay 2 (5) 0 = true := by decide
theorem n2_u5_r1 : testRay 2 (5) 1 = true := by decide
theorem n2_u6_r0 : testRay 2 (6) 0 = true := by decide
theorem n2_u6_r1 : testRay 2 (6) 1 = true := by decide
theorem n2_u7_r0 : testRay 2 (7) 0 = true := by decide
theorem n2_u7_r1 : testRay 2 (7) 1 = true := by decide
theorem n2_u8_r0 : testRay 2 (8) 0 = true := by decide
theorem n2_u8_r1 : testRay 2 (8) 1 = true := by decide
theorem n2_u9_r0 : testRay 2 (9) 0 = true := by decide
theorem n2_u9_r1 : testRay 2 (9) 1 = true := by decide
theorem n2_u10_r0 : testRay 2 (10) 0 = true := by decide
theorem n2_u10_r1 : testRay 2 (10) 1 = true := by decide
theorem n2_u11_r0 : testRay 2 (11) 0 = true := by decide
theorem n2_u11_r1 : testRay 2 (11) 1 = true := by decide
theorem n2_u12_r0 : testRay 2 (12) 0 = true := by decide
theorem n2_u12_r1 : testRay 2 (12) 1 = true := by decide
theorem n2_u13_r0 : testRay 2 (13) 0 = true := by decide
theorem n2_u13_r1 : testRay 2 (13) 1 = true := by decide
theorem n2_u14_r0 : testRay 2 (14) 0 = true := by decide
theorem n2_u14_r1 : testRay 2 (14) 1 = true := by decide
theorem n2_u15_r0 : testRay 2 (15) 0 = true := by decide
theorem n2_u15_r1 : testRay 2 (15) 1 = true := by decide
theorem n2_u16_r0 : testRay 2 (16) 0 = true := by decide
theorem n2_u16_r1 : testRay 2 (16) 1 = true := by decide
theorem n3_um16_r0 : testRay 3 (-16) 0 = true := by decide
theorem n3_um16_r1 : testRay 3 (-16) 1 = true := by decide
theorem n3_um15_r0 : testRay 3 (-15) 0 = true := by decide
theorem n3_um15_r1 : testRay 3 (-15) 1 = true := by decide
theorem n3_um14_r0 : testRay 3 (-14) 0 = true := by decide
theorem n3_um14_r1 : testRay 3 (-14) 1 = true := by decide
theorem n3_um13_r0 : testRay 3 (-13) 0 = true := by decide
theorem n3_um13_r1 : testRay 3 (-13) 1 = true := by decide
theorem n3_um12_r0 : testRay 3 (-12) 0 = true := by decide
theorem n3_um12_r1 : testRay 3 (-12) 1 = true := by decide
theorem n3_um11_r0 : testRay 3 (-11) 0 = true := by decide
theorem n3_um11_r1 : testRay 3 (-11) 1 = true := by decide
theorem n3_um10_r0 : testRay 3 (-10) 0 = true := by decide
theorem n3_um10_r1 : testRay 3 (-10) 1 = true := by decide
theorem n3_um9_r0 : testRay 3 (-9) 0 = true := by decide
theorem n3_um9_r1 : testRay 3 (-9) 1 = true := by decide
theorem n3_um8_r0 : testRay 3 (-8) 0 = true := by decide
theorem n3_um8_r1 : testRay 3 (-8) 1 = true := by decide
theorem n3_um7_r0 : testRay 3 (-7) 0 = true := by decide
theorem n3_um7_r1 : testRay 3 (-7) 1 = true := by decide
theorem n3_um6_r0 : testRay 3 (-6) 0 = true := by decide
theorem n3_um6_r1 : testRay 3 (-6) 1 = true := by decide
theorem n3_um5_r0 : testRay 3 (-5) 0 = true := by decide
theorem n3_um5_r1 : testRay 3 (-5) 1 = true := by decide
theorem n3_um4_r0 : testRay 3 (-4) 0 = true := by decide
theorem n3_um4_r1 : testRay 3 (-4) 1 = true := by decide
theorem n3_um3_r0 : testRay 3 (-3) 0 = true := by decide
theorem n3_um3_r1 : testRay 3 (-3) 1 = true := by decide
theorem n3_um2_r0 : testRay 3 (-2) 0 = true := by decide
theorem n3_um2_r1 : testRay 3 (-2) 1 = true := by decide
theorem n3_um1_r0 : testRay 3 (-1) 0 = true := by decide
theorem n3_um1_r1 : testRay 3 (-1) 1 = true := by decide
theorem n3_u0_r0 : testRay 3 (0) 0 = true := by decide
theorem n3_u0_r1 : testRay 3 (0) 1 = true := by decide
theorem n3_u1_r0 : testRay 3 (1) 0 = true := by decide
theorem n3_u1_r1 : testRay 3 (1) 1 = true := by decide
theorem n3_u2_r0 : testRay 3 (2) 0 = true := by decide
theorem n3_u2_r1 : testRay 3 (2) 1 = true := by decide
theorem n3_u3_r0 : testRay 3 (3) 0 = true := by decide
theorem n3_u3_r1 : testRay 3 (3) 1 = true := by decide
theorem n3_u4_r0 : testRay 3 (4) 0 = true := by decide
theorem n3_u4_r1 : testRay 3 (4) 1 = true := by decide
theorem n3_u5_r0 : testRay 3 (5) 0 = true := by decide
theorem n3_u5_r1 : testRay 3 (5) 1 = true := by decide
theorem n3_u6_r0 : testRay 3 (6) 0 = true := by decide
theorem n3_u6_r1 : testRay 3 (6) 1 = true := by decide
theorem n3_u7_r0 : testRay 3 (7) 0 = true := by decide
theorem n3_u7_r1 : testRay 3 (7) 1 = true := by decide
theorem n3_u8_r0 : testRay 3 (8) 0 = true := by decide
theorem n3_u8_r1 : testRay 3 (8) 1 = true := by decide
theorem n3_u9_r0 : testRay 3 (9) 0 = true := by decide
theorem n3_u9_r1 : testRay 3 (9) 1 = true := by decide
theorem n3_u10_r0 : testRay 3 (10) 0 = true := by decide
theorem n3_u10_r1 : testRay 3 (10) 1 = true := by decide
theorem n3_u11_r0 : testRay 3 (11) 0 = true := by decide
theorem n3_u11_r1 : testRay 3 (11) 1 = true := by decide
theorem n3_u12_r0 : testRay 3 (12) 0 = true := by decide
theorem n3_u12_r1 : testRay 3 (12) 1 = true := by decide
theorem n3_u13_r0 : testRay 3 (13) 0 = true := by decide
theorem n3_u13_r1 : testRay 3 (13) 1 = true := by decide
theorem n3_u14_r0 : testRay 3 (14) 0 = true := by decide
theorem n3_u14_r1 : testRay 3 (14) 1 = true := by decide
theorem n3_u15_r0 : testRay 3 (15) 0 = true := by decide
theorem n3_u15_r1 : testRay 3 (15) 1 = true := by decide
theorem n3_u16_r0 : testRay 3 (16) 0 = true := by decide
theorem n3_u16_r1 : testRay 3 (16) 1 = true := by decide
theorem n3_u17_r0 : testRay 3 (17) 0 = true := by decide
theorem n3_u17_r1 : testRay 3 (17) 1 = true := by decide
theorem n3_u18_r0 : testRay 3 (18) 0 = true := by decide
theorem n3_u18_r1 : testRay 3 (18) 1 = true := by decide
theorem n3_u19_r0 : testRay 3 (19) 0 = true := by decide
theorem n3_u19_r1 : testRay 3 (19) 1 = true := by decide
theorem n3_u20_r0 : testRay 3 (20) 0 = true := by decide
theorem n3_u20_r1 : testRay 3 (20) 1 = true := by decide
theorem n3_u21_r0 : testRay 3 (21) 0 = true := by decide
theorem n3_u21_r1 : testRay 3 (21) 1 = true := by decide
theorem n3_u22_r0 : testRay 3 (22) 0 = true := by decide
theorem n3_u22_r1 : testRay 3 (22) 1 = true := by decide
theorem n3_u23_r0 : testRay 3 (23) 0 = true := by decide
theorem n3_u23_r1 : testRay 3 (23) 1 = true := by decide
theorem n3_u24_r0 : testRay 3 (24) 0 = true := by decide
theorem n3_u24_r1 : testRay 3 (24) 1 = true := by decide
theorem n4_um16_r0 : testRay 4 (-16) 0 = true := by decide
theorem n4_um16_r1 : testRay 4 (-16) 1 = true := by decide
theorem n4_um15_r0 : testRay 4 (-15) 0 = true := by decide
theorem n4_um15_r1 : testRay 4 (-15) 1 = true := by decide
theorem n4_um14_r0 : testRay 4 (-14) 0 = true := by decide
theorem n4_um14_r1 : testRay 4 (-14) 1 = true := by decide
theorem n4_um13_r0 : testRay 4 (-13) 0 = true := by decide
theorem n4_um13_r1 : testRay 4 (-13) 1 = true := by decide
theorem n4_um12_r0 : testRay 4 (-12) 0 = true := by decide
theorem n4_um12_r1 : testRay 4 (-12) 1 = true := by decide
theorem n4_um11_r0 : testRay 4 (-11) 0 = true := by decide
theorem n4_um11_r1 : testRay 4 (-11) 1 = true := by decide
theorem n4_um10_r0 : testRay 4 (-10) 0 = true := by decide
theorem n4_um10_r1 : testRay 4 (-10) 1 = true := by decide
theorem n4_um9_r0 : testRay 4 (-9) 0 = true := by decide
theorem n4_um9_r1 : testRay 4 (-9) 1 = true := by decide
theorem n4_um8_r0 : testRay 4 (-8) 0 = true := by decide
theorem n4_um8_r1 : testRay 4 (-8) 1 = true := by decide
theorem n4_um7_r0 : testRay 4 (-7) 0 = true := by decide
theorem n4_um7_r1 : testRay 4 (-7) 1 = true := by decide
theorem n4_um6_r0 : testRay 4 (-6) 0 = true := by decide
theorem n4_um6_r1 : testRay 4 (-6) 1 = true := by decide
theorem n4_um5_r0 : testRay 4 (-5) 0 = true := by decide
theorem n4_um5_r1 : testRay 4 (-5) 1 = true := by decide
theorem n4_um4_r0 : testRay 4 (-4) 0 = true := by decide
theorem n4_um4_r1 : testRay 4 (-4) 1 = true := by decide
theorem n4_um3_r0 : testRay 4 (-3) 0 = true := by decide
theorem n4_um3_r1 : testRay 4 (-3) 1 = true := by decide
theorem n4_um2_r0 : testRay 4 (-2) 0 = true := by decide
theorem n4_um2_r1 : testRay 4 (-2) 1 = true := by decide
theorem n4_um1_r0 : testRay 4 (-1) 0 = true := by decide
theorem n4_um1_r1 : testRay 4 (-1) 1 = true := by decide
theorem n4_u0_r0 : testRay 4 (0) 0 = true := by decide
theorem n4_u0_r1 : testRay 4 (0) 1 = true := by decide
theorem n4_u1_r0 : testRay 4 (1) 0 = true := by decide
theorem n4_u1_r1 : testRay 4 (1) 1 = true := by decide
theorem n4_u2_r0 : testRay 4 (2) 0 = true := by decide
theorem n4_u2_r1 : testRay 4 (2) 1 = true := by decide
theorem n4_u3_r0 : testRay 4 (3) 0 = true := by decide
theorem n4_u3_r1 : testRay 4 (3) 1 = true := by decide
theorem n4_u4_r0 : testRay 4 (4) 0 = true := by decide
theorem n4_u4_r1 : testRay 4 (4) 1 = true := by decide
theorem n4_u5_r0 : testRay 4 (5) 0 = true := by decide
theorem n4_u5_r1 : testRay 4 (5) 1 = true := by decide
theorem n4_u6_r0 : testRay 4 (6) 0 = true := by decide
theorem n4_u6_r1 : testRay 4 (6) 1 = true := by decide
theorem n4_u7_r0 : testRay 4 (7) 0 = true := by decide
theorem n4_u7_r1 : testRay 4 (7) 1 = true := by decide
theorem n4_u8_r0 : testRay 4 (8) 0 = true := by decide
theorem n4_u8_r1 : testRay 4 (8) 1 = true := by decide
theorem n4_u9_r0 : testRay 4 (9) 0 = true := by decide
theorem n4_u9_r1 : testRay 4 (9) 1 = true := by decide
theorem n4_u10_r0 : testRay 4 (10) 0 = true := by decide
theorem n4_u10_r1 : testRay 4 (10) 1 = true := by decide
theorem n4_u11_r0 : testRay 4 (11) 0 = true := by decide
theorem n4_u11_r1 : testRay 4 (11) 1 = true := by decide
theorem n4_u12_r0 : testRay 4 (12) 0 = true := by decide
theorem n4_u12_r1 : testRay 4 (12) 1 = true := by decide
theorem n4_u13_r0 : testRay 4 (13) 0 = true := by decide
theorem n4_u13_r1 : testRay 4 (13) 1 = true := by decide
theorem n4_u14_r0 : testRay 4 (14) 0 = true := by decide
theorem n4_u14_r1 : testRay 4 (14) 1 = true := by decide
theorem n4_u15_r0 : testRay 4 (15) 0 = true := by decide
theorem n4_u15_r1 : testRay 4 (15) 1 = true := by decide
theorem n4_u16_r0 : testRay 4 (16) 0 = true := by decide
theorem n4_u16_r1 : testRay 4 (16) 1 = true := by decide
theorem n4_u17_r0 : testRay 4 (17) 0 = true := by decide
theorem n4_u17_r1 : testRay 4 (17) 1 = true := by decide
theorem n4_u18_r0 : testRay 4 (18) 0 = true := by decide
theorem n4_u18_r1 : testRay 4 (18) 1 = true := by decide
theorem n4_u19_r0 : testRay 4 (19) 0 = true := by decide
theorem n4_u19_r1 : testRay 4 (19) 1 = true := by decide
theorem n4_u20_r0 : testRay 4 (20) 0 = true := by decide
theorem n4_u20_r1 : testRay 4 (20) 1 = true := by decide
theorem n4_u21_r0 : testRay 4 (21) 0 = true := by decide
theorem n4_u21_r1 : testRay 4 (21) 1 = true := by decide
theorem n4_u22_r0 : testRay 4 (22) 0 = true := by decide
theorem n4_u22_r1 : testRay 4 (22) 1 = true := by decide
theorem n4_u23_r0 : testRay 4 (23) 0 = true := by decide
theorem n4_u23_r1 : testRay 4 (23) 1 = true := by decide
theorem n4_u24_r0 : testRay 4 (24) 0 = true := by decide
theorem n4_u24_r1 : testRay 4 (24) 1 = true := by decide
theorem n4_u25_r0 : testRay 4 (25) 0 = true := by decide
theorem n4_u25_r1 : testRay 4 (25) 1 = true := by decide
theorem n4_u26_r0 : testRay 4 (26) 0 = true := by decide
theorem n4_u26_r1 : testRay 4 (26) 1 = true := by decide
theorem n4_u27_r0 : testRay 4 (27) 0 = true := by decide
theorem n4_u27_r1 : testRay 4 (27) 1 = true := by decide
theorem n4_u28_r0 : testRay 4 (28) 0 = true := by decide
theorem n4_u28_r1 : testRay 4 (28) 1 = true := by decide
theorem n4_u29_r0 : testRay 4 (29) 0 = true := by decide
theorem n4_u29_r1 : testRay 4 (29) 1 = true := by decide
theorem n4_u30_r0 : testRay 4 (30) 0 = true := by decide
theorem n4_u30_r1 : testRay 4 (30) 1 = true := by decide
theorem n4_u31_r0 : testRay 4 (31) 0 = true := by decide
theorem n4_u31_r1 : testRay 4 (31) 1 = true := by decide
theorem n4_u32_r0 : testRay 4 (32) 0 = true := by decide
theorem n4_u32_r1 : testRay 4 (32) 1 = true := by decide
theorem n5_um16_r0 : testRay 5 (-16) 0 = true := by decide
theorem n5_um16_r1 : testRay 5 (-16) 1 = true := by decide
theorem n5_um15_r0 : testRay 5 (-15) 0 = true := by decide
theorem n5_um15_r1 : testRay 5 (-15) 1 = true := by decide
theorem n5_um14_r0 : testRay 5 (-14) 0 = true := by decide
theorem n5_um14_r1 : testRay 5 (-14) 1 = true := by decide
theorem n5_um13_r0 : testRay 5 (-13) 0 = true := by decide
theorem n5_um13_r1 : testRay 5 (-13) 1 = true := by decide
theorem n5_um12_r0 : testRay 5 (-12) 0 = true := by decide
theorem n5_um12_r1 : testRay 5 (-12) 1 = true := by decide
theorem n5_um11_r0 : testRay 5 (-11) 0 = true := by decide
theorem n5_um11_r1 : testRay 5 (-11) 1 = true := by decide
theorem n5_um10_r0 : testRay 5 (-10) 0 = true := by decide
theorem n5_um10_r1 : testRay 5 (-10) 1 = true := by decide
theorem n5_um9_r0 : testRay 5 (-9) 0 = true := by decide
theorem n5_um9_r1 : testRay 5 (-9) 1 = true := by decide
theorem n5_um8_r0 : testRay 5 (-8) 0 = true := by decide
theorem n5_um8_r1 : testRay 5 (-8) 1 = true := by decide
theorem n5_um7_r0 : testRay 5 (-7) 0 = true := by decide
theorem n5_um7_r1 : testRay 5 (-7) 1 = true := by decide
theorem n5_um6_r0 : testRay 5 (-6) 0 = true := by decide
theorem n5_um6_r1 : testRay 5 (-6) 1 = true := by decide
theorem n5_um5_r0 : testRay 5 (-5) 0 = true := by decide
theorem n5_um5_r1 : testRay 5 (-5) 1 = true := by decide
theorem n5_um4_r0 : testRay 5 (-4) 0 = true := by decide
theorem n5_um4_r1 : testRay 5 (-4) 1 = true := by decide
theorem n5_um3_r0 : testRay 5 (-3) 0 = true := by decide
theorem n5_um3_r1 : testRay 5 (-3) 1 = true := by decide
theorem n5_um2_r0 : testRay 5 (-2) 0 = true := by decide
theorem n5_um2_r1 : testRay 5 (-2) 1 = true := by decide
theorem n5_um1_r0 : testRay 5 (-1) 0 = true := by decide
theorem n5_um1_r1 : testRay 5 (-1) 1 = true := by decide
theorem n5_u0_r0 : testRay 5 (0) 0 = true := by decide
theorem n5_u0_r1 : testRay 5 (0) 1 = true := by decide
theorem n5_u1_r0 : testRay 5 (1) 0 = true := by decide
theorem n5_u1_r1 : testRay 5 (1) 1 = true := by decide
theorem n5_u2_r0 : testRay 5 (2) 0 = true := by decide
theorem n5_u2_r1 : testRay 5 (2) 1 = true := by decide
theorem n5_u3_r0 : testRay 5 (3) 0 = true := by decide
theorem n5_u3_r1 : testRay 5 (3) 1 = true := by decide
theorem n5_u4_r0 : testRay 5 (4) 0 = true := by decide
theorem n5_u4_r1 : testRay 5 (4) 1 = true := by decide
theorem n5_u5_r0 : testRay 5 (5) 0 = true := by decide
theorem n5_u5_r1 : testRay 5 (5) 1 = true := by decide
theorem n5_u6_r0 : testRay 5 (6) 0 = true := by decide
theorem n5_u6_r1 : testRay 5 (6) 1 = true := by decide
theorem n5_u7_r0 : testRay 5 (7) 0 = true := by decide
theorem n5_u7_r1 : testRay 5 (7) 1 = true := by decide
theorem n5_u8_r0 : testRay 5 (8) 0 = true := by decide
theorem n5_u8_r1 : testRay 5 (8) 1 = true := by decide
theorem n5_u9_r0 : testRay 5 (9) 0 = true := by decide
theorem n5_u9_r1 : testRay 5 (9) 1 = true := by decide
theorem n5_u10_r0 : testRay 5 (10) 0 = true := by decide
theorem n5_u10_r1 : testRay 5 (10) 1 = true := by decide
theorem n5_u11_r0 : testRay 5 (11) 0 = true := by decide
theorem n5_u11_r1 : testRay 5 (11) 1 = true := by decide
theorem n5_u12_r0 : testRay 5 (12) 0 = true := by decide
theorem n5_u12_r1 : testRay 5 (12) 1 = true := by decide
theorem n5_u13_r0 : testRay 5 (13) 0 = true := by decide
theorem n5_u13_r1 : testRay 5 (13) 1 = true := by decide
theorem n5_u14_r0 : testRay 5 (14) 0 = true := by decide
theorem n5_u14_r1 : testRay 5 (14) 1 = true := by decide
theorem n5_u15_r0 : testRay 5 (15) 0 = true := by decide
theorem n5_u15_r1 : testRay 5 (15) 1 = true := by decide
theorem n5_u16_r0 : testRay 5 (16) 0 = true := by decide
theorem n5_u16_r1 : testRay 5 (16) 1 = true := by decide
theorem n5_u17_r0 : testRay 5 (17) 0 = true := by decide
theorem n5_u17_r1 : testRay 5 (17) 1 = true := by decide
theorem n5_u18_r0 : testRay 5 (18) 0 = true := by decide
theorem n5_u18_r1 : testRay 5 (18) 1 = true := by decide
theorem n5_u19_r0 : testRay 5 (19) 0 = true := by decide
theorem n5_u19_r1 : testRay 5 (19) 1 = true := by decide
theorem n5_u20_r0 : testRay 5 (20) 0 = true := by decide
theorem n5_u20_r1 : testRay 5 (20) 1 = true := by decide
theorem n5_u21_r0 : testRay 5 (21) 0 = true := by decide
theorem n5_u21_r1 : testRay 5 (21) 1 = true := by decide
theorem n5_u22_r0 : testRay 5 (22) 0 = true := by decide
theorem n5_u22_r1 : testRay 5 (22) 1 = true := by decide
theorem n5_u23_r0 : testRay 5 (23) 0 = true := by decide
theorem n5_u23_r1 : testRay 5 (23) 1 = true := by decide
theorem n5_u24_r0 : testRay 5 (24) 0 = true := by decide
theorem n5_u24_r1 : testRay 5 (24) 1 = true := by decide
theorem n5_u25_r0 : testRay 5 (25) 0 = true := by decide
theorem n5_u25_r1 : testRay 5 (25) 1 = true := by decide
theorem n5_u26_r0 : testRay 5 (26) 0 = true := by decide
theorem n5_u26_r1 : testRay 5 (26) 1 = true := by decide
theorem n5_u27_r0 : testRay 5 (27) 0 = true := by decide
theorem n5_u27_r1 : testRay 5 (27) 1 = true := by decide
theorem n5_u28_r0 : testRay 5 (28) 0 = true := by decide
theorem n5_u28_r1 : testRay 5 (28) 1 = true := by decide
theorem n5_u29_r0 : testRay 5 (29) 0 = true := by decide
theorem n5_u29_r1 : testRay 5 (29) 1 = true := by decide
theorem n5_u30_r0 : testRay 5 (30) 0 = true := by decide
theorem n5_u30_r1 : testRay 5 (30) 1 = true := by decide
theorem n5_u31_r0 : testRay 5 (31) 0 = true := by decide
theorem n5_u31_r1 : testRay 5 (31) 1 = true := by decide
theorem n5_u32_r0 : testRay 5 (32) 0 = true := by decide
theorem n5_u32_r1 : testRay 5 (32) 1 = true := by decide
theorem n5_u33_r0 : testRay 5 (33) 0 = true := by decide
theorem n5_u33_r1 : testRay 5 (33) 1 = true := by decide
theorem n5_u34_r0 : testRay 5 (34) 0 = true := by decide
theorem n5_u34_r1 : testRay 5 (34) 1 = true := by decide
theorem n5_u35_r0 : testRay 5 (35) 0 = true := by decide
theorem n5_u35_r1 : testRay 5 (35) 1 = true := by decide
theorem n5_u36_r0 : testRay 5 (36) 0 = true := by decide
theorem n5_u36_r1 : testRay 5 (36) 1 = true := by decide
theorem n5_u37_r0 : testRay 5 (37) 0 = true := by decide
theorem n5_u37_r1 : testRay 5 (37) 1 = true := by decide
theorem n5_u38_r0 : testRay 5 (38) 0 = true := by decide
theorem n5_u38_r1 : testRay 5 (38) 1 = true := by decide
theorem n5_u39_r0 : testRay 5 (39) 0 = true := by decide
theorem n5_u39_r1 : testRay 5 (39) 1 = true := by decide
theorem n5_u40_r0 : testRay 5 (40) 0 = true := by decide
theorem n5_u40_r1 : testRay 5 (40) 1 = true := by decide
theorem n6_um16_r0 : testRay 6 (-16) 0 = true := by decide
theorem n6_um16_r1 : testRay 6 (-16) 1 = true := by decide
theorem n6_um15_r0 : testRay 6 (-15) 0 = true := by decide
theorem n6_um15_r1 : testRay 6 (-15) 1 = true := by decide
theorem n6_um14_r0 : testRay 6 (-14) 0 = true := by decide
theorem n6_um14_r1 : testRay 6 (-14) 1 = true := by decide
theorem n6_um13_r0 : testRay 6 (-13) 0 = true := by decide
theorem n6_um13_r1 : testRay 6 (-13) 1 = true := by decide
theorem n6_um12_r0 : testRay 6 (-12) 0 = true := by decide
theorem n6_um12_r1 : testRay 6 (-12) 1 = true := by decide
theorem n6_um11_r0 : testRay 6 (-11) 0 = true := by decide
theorem n6_um11_r1 : testRay 6 (-11) 1 = true := by decide
theorem n6_um10_r0 : testRay 6 (-10) 0 = true := by decide
theorem n6_um10_r1 : testRay 6 (-10) 1 = true := by decide
theorem n6_um9_r0 : testRay 6 (-9) 0 = true := by decide
theorem n6_um9_r1 : testRay 6 (-9) 1 = true := by decide
theorem n6_um8_r0 : testRay 6 (-8) 0 = true := by decide
theorem n6_um8_r1 : testRay 6 (-8) 1 = true := by decide
theorem n6_um7_r0 : testRay 6 (-7) 0 = true := by decide
theorem n6_um7_r1 : testRay 6 (-7) 1 = true := by decide
theorem n6_um6_r0 : testRay 6 (-6) 0 = true := by decide
theorem n6_um6_r1 : testRay 6 (-6) 1 = true := by decide
theorem n6_um5_r0 : testRay 6 (-5) 0 = true := by decide
theorem n6_um5_r1 : testRay 6 (-5) 1 = true := by decide
theorem n6_um4_r0 : testRay 6 (-4) 0 = true := by decide
theorem n6_um4_r1 : testRay 6 (-4) 1 = true := by decide
theorem n6_um3_r0 : testRay 6 (-3) 0 = true := by decide
theorem n6_um3_r1 : testRay 6 (-3) 1 = true := by decide
theorem n6_um2_r0 : testRay 6 (-2) 0 = true := by decide
theorem n6_um2_r1 : testRay 6 (-2) 1 = true := by decide
theorem n6_um1_r0 : testRay 6 (-1) 0 = true := by decide
theorem n6_um1_r1 : testRay 6 (-1) 1 = true := by decide
theorem n6_u0_r0 : testRay 6 (0) 0 = true := by decide
theorem n6_u0_r1 : testRay 6 (0) 1 = true := by decide
theorem n6_u1_r0 : testRay 6 (1) 0 = true := by decide
theorem n6_u1_r1 : testRay 6 (1) 1 = true := by decide
theorem n6_u2_r0 : testRay 6 (2) 0 = true := by decide
theorem n6_u2_r1 : testRay 6 (2) 1 = true := by decide
theorem n6_u3_r0 : testRay 6 (3) 0 = true := by decide
theorem n6_u3_r1 : testRay 6 (3) 1 = true := by decide
theorem n6_u4_r0 : testRay 6 (4) 0 = true := by decide
theorem n6_u4_r1 : testRay 6 (4) 1 = true := by decide
theorem n6_u5_r0 : testRay 6 (5) 0 = true := by decide
theorem n6_u5_r1 : testRay 6 (5) 1 = true := by decide
theorem n6_u6_r0 : testRay 6 (6) 0 = true := by decide
theorem n6_u6_r1 : testRay 6 (6) 1 = true := by decide
theorem n6_u7_r0 : testRay 6 (7) 0 = true := by decide
theorem n6_u7_r1 : testRay 6 (7) 1 = true := by decide
theorem n6_u8_r0 : testRay 6 (8) 0 = true := by decide
theorem n6_u8_r1 : testRay 6 (8) 1 = true := by decide
theorem n6_u9_r0 : testRay 6 (9) 0 = true := by decide
theorem n6_u9_r1 : testRay 6 (9) 1 = true := by decide
theorem n6_u10_r0 : testRay 6 (10) 0 = true := by decide
theorem n6_u10_r1 : testRay 6 (10) 1 = true := by decide
theorem n6_u11_r0 : testRay 6 (11) 0 = true := by decide
theorem n6_u11_r1 : testRay 6 (11) 1 = true := by decide
theorem n6_u12_r0 : testRay 6 (12) 0 = true := by decide
theorem n6_u12_r1 : testRay 6 (12) 1 = true := by decide
theorem n6_u13_r0 : testRay 6 (13) 0 = true := by decide
theorem n6_u13_r1 : testRay 6 (13) 1 = true := by decide
theorem n6_u14_r0 : testRay 6 (14) 0 = true := by decide
theorem n6_u14_r1 : testRay 6 (14) 1 = true := by decide
theorem n6_u15_r0 : testRay 6 (15) 0 = true := by decide
theorem n6_u15_r1 : testRay 6 (15) 1 = true := by decide
theorem n6_u16_r0 : testRay 6 (16) 0 = true := by decide
theorem n6_u16_r1 : testRay 6 (16) 1 = true := by decide
theorem n6_u17_r0 : testRay 6 (17) 0 = true := by decide
theorem n6_u17_r1 : testRay 6 (17) 1 = true := by decide
theorem n6_u18_r0 : testRay 6 (18) 0 = true := by decide
theorem n6_u18_r1 : testRay 6 (18) 1 = true := by decide
theorem n6_u19_r0 : testRay 6 (19) 0 = true := by decide
theorem n6_u19_r1 : testRay 6 (19) 1 = true := by decide
theorem n6_u20_r0 : testRay 6 (20) 0 = true := by decide
theorem n6_u20_r1 : testRay 6 (20) 1 = true := by decide
theorem n6_u21_r0 : testRay 6 (21) 0 = true := by decide
theorem n6_u21_r1 : testRay 6 (21) 1 = true := by decide
theorem n6_u22_r0 : testRay 6 (22) 0 = true := by decide
theorem n6_u22_r1 : testRay 6 (22) 1 = true := by decide
theorem n6_u23_r0 : testRay 6 (23) 0 = true := by decide
theorem n6_u23_r1 : testRay 6 (23) 1 = true := by decide
theorem n6_u24_r0 : testRay 6 (24) 0 = true := by decide
theorem n6_u24_r1 : testRay 6 (24) 1 = true := by decide
theorem n6_u25_r0 : testRay 6 (25) 0 = true := by decide
theorem n6_u25_r1 : testRay 6 (25) 1 = true := by decide
theorem n6_u26_r0 : testRay 6 (26) 0 = true := by decide
theorem n6_u26_r1 : testRay 6 (26) 1 = true := by decide
theorem n6_u27_r0 : testRay 6 (27) 0 = true := by decide
theorem n6_u27_r1 : testRay 6 (27) 1 = true := by decide
theorem n6_u28_r0 : testRay 6 (28) 0 = true := by decide
theorem n6_u28_r1 : testRay 6 (28) 1 = true := by decide
theorem n6_u29_r0 : testRay 6 (29) 0 = true := by decide
theorem n6_u29_r1 : testRay 6 (29) 1 = true := by decide
theorem n6_u30_r0 : testRay 6 (30) 0 = true := by decide
theorem n6_u30_r1 : testRay 6 (30) 1 = true := by decide
theorem n6_u31_r0 : testRay 6 (31) 0 = true := by decide
theorem n6_u31_r1 : testRay 6 (31) 1 = true := by decide
theorem n6_u32_r0 : testRay 6 (32) 0 = true := by decide
theorem n6_u32_r1 : testRay 6 (32) 1 = true := by decide
theorem n6_u33_r0 : testRay 6 (33) 0 = true := by decide
theorem n6_u33_r1 : testRay 6 (33) 1 = true := by decide
theorem n6_u34_r0 : testRay 6 (34) 0 = true := by decide
theorem n6_u34_r1 : testRay 6 (34) 1 = true := by decide
theorem n6_u35_r0 : testRay 6 (35) 0 = true := by decide
theorem n6_u35_r1 : testRay 6 (35) 1 = true := by decide
theorem n6_u36_r0 : testRay 6 (36) 0 = true := by decide
theorem n6_u36_r1 : testRay 6 (36) 1 = true := by decide
theorem n6_u37_r0 : testRay 6 (37) 0 = true := by decide
theorem n6_u37_r1 : testRay 6 (37) 1 = true := by decide
theorem n6_u38_r0 : testRay 6 (38) 0 = true := by decide
theorem n6_u38_r1 : testRay 6 (38) 1 = true := by decide
theorem n6_u39_r0 : testRay 6 (39) 0 = true := by decide
theorem n6_u39_r1 : testRay 6 (39) 1 = true := by decide
theorem n6_u40_r0 : testRay 6 (40) 0 = true := by decide
theorem n6_u40_r1 : testRay 6 (40) 1 = true := by decide
theorem n6_u41_r0 : testRay 6 (41) 0 = true := by decide
theorem n6_u41_r1 : testRay 6 (41) 1 = true := by decide
theorem n6_u42_r0 : testRay 6 (42) 0 = true := by decide
theorem n6_u42_r1 : testRay 6 (42) 1 = true := by decide
theorem n6_u43_r0 : testRay 6 (43) 0 = true := by decide
theorem n6_u43_r1 : testRay 6 (43) 1 = true := by decide
theorem n6_u44_r0 : testRay 6 (44) 0 = true := by decide
theorem n6_u44_r1 : testRay 6 (44) 1 = true := by decide
theorem n6_u45_r0 : testRay 6 (45) 0 = true := by decide
theorem n6_u45_r1 : testRay 6 (45) 1 = true := by decide
theorem n6_u46_r0 : testRay 6 (46) 0 = true := by decide
theorem n6_u46_r1 : testRay 6 (46) 1 = true := by decide
theorem n6_u47_r0 : testRay 6 (47) 0 = true := by decide
theorem n6_u47_r1 : testRay 6 (47) 1 = true := by decide
theorem n6_u48_r0 : testRay 6 (48) 0 = true := by decide
theorem n6_u48_r1 : testRay 6 (48) 1 = true := by decide
#print axioms pv_exact
#print axioms pb_exact
#print axioms n1_um16_r0
#print axioms n6_u48_r1
end R5PumpedProfile
