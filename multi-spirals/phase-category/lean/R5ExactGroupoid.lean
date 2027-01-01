import Lean
namespace R5ExactGroupoid
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Pos := Nat × Nat
def rot1 (p : Pos) : Pos := ( (4-p.2%4)%4, p.1%4 )
def rot (p : Pos) : Nat → Pos
 | 0 => p
 | n+1 => rot1 (rot p n)
def add (p q : Pos) : Pos := ((p.1+q.1)%4,(p.2+q.2)%4)
-- The second phase charge is odd normal-coordinate count modulo four.
def high (h : Nat) (P : List Pos) : Bool :=
  2 ≤ (P.foldl (fun n p => n + (if h%2=0 then p.2%2 else p.1%2)) 0)%4
structure Corner where
  kind : Nat -- 0 = L, 1 = R=(2 3)(4 5), 2 = S=(1 2)(3 4)
  P : List Pos
  Q : List Pos
  deriving DecidableEq
def hIn (k c : Nat) := ((if k=0 then 1 else 0)+4-c)%4
def hOut (k c : Nat) := ((if k=0 then 0 else 1)+4-c)%4
def phaseIn (K : Corner) (c : Nat) (t : Pos) :=
  high (hIn K.kind c) (K.P.map (fun p => add (rot p c) t))
def phaseOut (K : Corner) (c : Nat) (t : Pos) :=
  high (hOut K.kind c) (K.Q.map (fun p => add (rot p c) t))
def Good (a b : Bool) (k : Nat) : Prop :=
  (a=false → b=false) ∧
  (a=true → b=true → k=0) ∧
  (a=false → b=false → k=1)
def checkCorner (K : Corner) (c : Nat) (t : Pos) : Bool :=
  if (t.1+t.2+c)%2=0 then
    let a:=phaseIn K c t
    let b:=phaseOut K c t
    (!(!a && b)) && (!(a && b) || K.kind==0) && (!(!a && !b) || K.kind==1)
  else true
def checkType (K : Corner) : Bool :=
 (List.range 4).all (fun c =>
  (List.range 4).all (fun x => (List.range 4).all (fun y => checkCorner K c (x,y))))
def rankAction (k i : Nat) : Nat :=
 if k=0 then i
 else if k=1 then
   if i=1 then 2 else if i=2 then 1 else if i=3 then 4 else if i=4 then 3 else i
 else if i=0 then 1 else if i=1 then 0 else if i=2 then 3 else if i=3 then 2 else i
def allTypes : List Corner := [⟨0,[(1,0),(1,2),(0,3),(0,1),(1,0)],[(2,2),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(0,3),(1,2),(0,3),(0,1),(1,0)],[(0,0),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(1,0),(1,2),(0,3),(0,1),(1,0)],[(1,3),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(0,3),(1,2),(0,3),(0,1),(1,0)],[(3,1),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(1,0),(1,2),(0,3),(0,1),(1,0)],[(0,0),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(0,3),(1,2),(0,3),(0,1),(1,0)],[(2,2),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(1,0),(1,2),(0,3),(0,1),(1,0)],[(3,1),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(0,3),(1,2),(0,3),(0,1),(1,0)],[(1,3),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(0,1),(1,2),(0,3),(0,1),(1,0)],[(2,2),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(1,2),(1,2),(0,3),(0,1),(1,0)],[(2,2),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(0,1),(1,2),(0,3),(0,1),(1,0)],[(1,3),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(1,2),(1,2),(0,3),(0,1),(1,0)],[(1,3),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(0,1),(1,2),(0,3),(0,1),(1,0)],[(0,0),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(1,2),(1,2),(0,3),(0,1),(1,0)],[(0,0),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(0,1),(1,2),(0,3),(0,1),(1,0)],[(3,1),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨0,[(1,2),(1,2),(0,3),(0,1),(1,0)],[(3,1),(1,1),(2,2),(2,0),(0,0)]⟩,
⟨1,[(0,0),(0,2),(0,2),(1,1),(0,0)],[(0,1),(3,2),(3,0),(3,0),(1,0)]⟩,
⟨1,[(0,2),(0,2),(0,2),(1,1),(0,0)],[(0,1),(3,2),(3,0),(3,0),(1,0)]⟩,
⟨1,[(1,3),(0,2),(0,2),(1,1),(0,0)],[(2,3),(3,2),(3,0),(3,0),(1,0)]⟩,
⟨1,[(1,3),(0,2),(0,2),(1,1),(0,0)],[(0,1),(3,2),(3,0),(3,0),(1,0)]⟩,
⟨1,[(1,1),(0,2),(0,2),(1,1),(0,0)],[(2,3),(3,2),(3,0),(3,0),(1,0)]⟩,
⟨1,[(1,1),(0,0),(1,3),(1,1),(0,0)],[(0,1),(3,2),(1,2),(3,0),(1,0)]⟩,
⟨1,[(0,2),(0,0),(1,3),(1,1),(0,0)],[(0,1),(3,2),(1,2),(3,0),(1,0)]⟩,
⟨2,[(0,2),(0,2),(1,3),(0,2),(1,3)],[(3,0),(3,2),(3,2),(3,0),(3,2)]⟩]


-- A compact rank-type functor: the normal pattern alone determines the
-- type except four ambiguous patterns. On these, a2 xor a3 resolves it.
def localFrame (h : Nat) (P : List Pos) : List Pos :=
  P.map (fun p => add (rot p h) (h%2,0))
def angular (p : Pos) : Nat := ((p.1+4-p.2)%4)/2
def normalCode (P : List Pos) : Nat :=
  P.foldl (fun n p => 2*n+p.2%2) 0
def kindOf (h : Nat) (P : List Pos) : Nat :=
  let F:=localFrame h P
  let n:=normalCode F
  if n∈[0,5,26,31] then 2
  else if n∈[2,13,15,16,18,29] then 1
  else if n∈[7,8,23,24] then 0
  else if n∈[6,9,22,25] then
    if angular ((F.get? 1).getD (0,0)) ≠ angular ((F.get? 2).getD (0,0)) then 1 else 0
  else 3
def checkKind (K : Corner) (c : Nat) (t : Pos) : Bool :=
  if (t.1+t.2+c)%2=0 then
    let P:=K.P.map (fun p => add (rot p c) t)
    let Q:=K.Q.map (fun p => add (rot p c) t)
    let Qs:=(List.range 5).map (fun i => (Q.get? (rankAction K.kind i)).getD (0,0))
    decide (kindOf (hIn K.kind c) P=K.kind ∧
            kindOf (hOut K.kind c) Qs=K.kind)
  else true
def checkTypeKind (K : Corner) : Bool :=
 (List.range 4).all (fun c =>
  (List.range 4).all (fun x => (List.range 4).all (fun y => checkKind K c (x,y))))
theorem kind_table : allTypes.all checkTypeKind = true := by decide
theorem kind_catalog (K : Corner) (c x y : Nat)
    (hK : K∈allTypes) (hc : c∈List.range 4)
    (hx : x∈List.range 4) (hy : y∈List.range 4)
    (ht : (x+y+c)%2=0) :
    let P:=K.P.map (fun p => add (rot p c) (x,y))
    let Q:=K.Q.map (fun p => add (rot p c) (x,y))
    let Qs:=(List.range 5).map (fun i => (Q.get? (rankAction K.kind i)).getD (0,0))
    kindOf (hIn K.kind c) P=K.kind ∧
    kindOf (hOut K.kind c) Qs=K.kind := by
  have a:=List.all_eq_true.mp kind_table K hK
  unfold checkTypeKind at a
  have b:=List.all_eq_true.mp a c hc
  have d:=List.all_eq_true.mp b x hx
  have e:=List.all_eq_true.mp d y hy
  simpa [checkKind,ht] using e
-- Three fixed types each have involutory action on rank 0..4.
theorem rank_involution (k i : Nat) (hk : k≤2) (hi : i<5) :
    rankAction k (rankAction k i)=i := by
  have Hk : k=0 ∨ k=1 ∨ k=2 := by omega
  have Hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases Hk with h|h|h <;> subst k <;> rcases Hi with h|h|h|h|h <;> subst i <;> rfl
-- Abstract degree potential of the source/sink bipartition.
def degree (k : Nat) : Int := if k=0 then 1 else -1
def potential (k : Nat) (sink : Bool) : Int := if sink then degree k else 0
theorem forward_degree (k : Nat) : potential k true-potential k false=degree k := by
  simp [potential]
theorem inverse_degree (k : Nat) : potential k false-potential k true= -degree k := by
  simp [potential]
-- Potential rank action: a forward or inverse exact edge toggles sink,
-- so fixed homogeneous type and involution yield a telescoping action.
def rankPotential (k : Nat) (sink : Bool) (i : Nat) : Nat :=
  if sink then rankAction k i else i
theorem rank_potential_toggle (k i : Nat) (sink : Bool) (hk : k≤2) (hi : i<5) :
    rankAction k (rankPotential k sink i)=rankPotential k (!sink) i := by
  cases sink
  · rfl
  · exact rank_involution k i hk hi
#print axioms kind_table
#print axioms kind_catalog
#print axioms rank_involution
#print axioms forward_degree
#print axioms inverse_degree
#print axioms rank_potential_toggle
end R5ExactGroupoid
