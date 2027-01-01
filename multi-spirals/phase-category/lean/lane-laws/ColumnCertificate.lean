import Lean
namespace ColumnCertificate

structure Read where
  u : Int
  k : Int
  t : Int
  c : Bool
  j : Nat
  deriving Repr, DecidableEq

abbrev Node := Nat × Int
abbrev Pose := Int × Int
abbrev Geometry := Pose × Pose × Pose

def flatMap (xs : List α) (f : α → List β) : List β := (xs.map f).join

def V : List Bool := [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false]

def traceV (u k : Int) (h : Nat) (t : Int) (j : Nat) : List Bool → List Read
  | [] => []
  | b :: w =>
    let h' := (h + if b then 3 else 1) % 4
    let du : Int := if h' == 1 then -1 else if h' == 3 then 1 else 0
    let dk : Int := if h' == 0 || h' == 1 then -1 else 1
    let k' := k % 4
    ⟨u,k',t + 32 * ((k'-k)/4),b,j⟩ ::
      traceV (u+du) (k+dk) h' (t+1) j w

def allReads (g : Geometry) : List Read :=
  traceV g.1.1 g.1.2 3 0 0 V ++
  traceV g.2.1.1 g.2.1.2 3 0 1 V ++
  traceV g.2.2.1 g.2.2.2 3 0 2 V

def readBefore (a b : Read) : Bool :=
  a.u > b.u || (a.u == b.u && (a.j < b.j || (a.j == b.j && a.t < b.t)))

def insertRead (r : Read) : List Read → List Read
  | [] => [r]
  | a :: w => if readBefore r a then r :: a :: w else a :: insertRead r w

def sortReads : List Read → List Read
  | [] => []
  | r :: w => insertRead r (sortReads w)

def row (R : List Read) (k r : Nat) : List Read :=
  sortReads (R.filter (fun e => e.k == k && e.u % 2 == r))

def rows (g : Geometry) : List (List Read) :=
  (List.range 8).map (fun i => row (allReads g) (i/2) (i%2))

def alternating (b : Bool) : List Read → Bool
  | [] => !b
  | r :: w => r.c == b && alternating (!b) w

def oldLegal (R : List (List Read)) : Bool :=
  R.all (alternating false)

def oldLane (a b j : Nat) : Nat :=
  let r := if j >= a then j+1 else j
  if r >= b then r+1 else r

def beforeNode (a b : Nat) (e : Read) (v : Node) : Bool :=
  e.u > v.2 || (e.u == v.2 && oldLane a b e.j < v.1)

def bounds (a b : Nat) (v : Node) : List Read → Option (Read × Read)
  | [] => none
  | r :: w =>
    if beforeNode a b r v then
      match w with
      | [] => none
      | s :: _ => if beforeNode a b s v then bounds a b v w else some (r,s)
    else none

def listOfNodes (a b : Nat) (u0 u1 : Int) : List Node :=
  flatMap (List.range ((u1-u0).toNat+1)) (fun d => [(a,u0+d),(b,u0+d)])

def closeAt (R : List Read) (a b : Nat) (C : List Node) (v : Node) : Bool :=
  match bounds a b v R with
  | none => false
  | some (lo,hi) =>
    -- All possible nodes with the same ray and between the two frozen
    -- reads; includes every possible new lane and radial coordinate.
    (listOfNodes a b hi.u lo.u).all (fun z =>
      if z.2 % 2 == v.2 % 2 && beforeNode a b lo z && !(beforeNode a b hi z)
      then C.contains z else true)

def distinctNodes : List Node → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinctNodes xs

def verifyComponent (R : List (List Read)) (a b : Nat) (C : List Node) : Bool :=
  C.length % 2 == 1 && distinctNodes C &&
  C.all (fun v => (v.1 == a || v.1 == b) &&
    (List.range 4).all (fun k => closeAt (R.getD (2*k+(v.2%2).toNat) []) a b C v))

-- The five non-cyclic-adjacent choices of two lanes out of five.
def blockedSlots : List (Nat × Nat) := [(0,2),(0,3),(1,3),(1,4),(2,4)]

structure Case where
  g : Geometry
  certificates : List (List Node)
  deriving Repr, DecidableEq

def verifyCase (c : Case) : Bool :=
  let R := rows c.g
  if oldLegal R then
    c.certificates.length == 5 &&
    (blockedSlots.zip c.certificates).all (fun ((a,b),C) => verifyComponent R a b C)
  else true

-- Compact normal positions: d,e are in [0,10]. Six permutations include
-- repetitions on tied origins. The first old lane's common k phase can
-- be normalized to 1 by a global shift by two.
def perm3 (a b c : Int) : List (Int × Int × Int) :=
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

def geometries : List Geometry :=
  flatMap (List.range 11) (fun d =>
    flatMap (List.range 11) (fun e =>
      flatMap (perm3 0 d (d+e)) (fun (u,v,w) =>
        flatMap ([1,3] : List Int) (fun p =>
          ([1,3] : List Int).map (fun q => ((u,1),(v,p),(w,q)))))))

end ColumnCertificate
