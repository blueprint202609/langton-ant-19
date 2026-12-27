import Std
namespace StripCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
structure St where
  par : Nat
  expected : Nat
  old : List (Nat × Nat)
  dense : Bool
deriving DecidableEq, BEq
def tab : List (List Bool) := [[false],
[false],
[],
[],
[],
[false],
[false],
[],
[],
[],
[false],
[false],
[false],
[],
[],
[false],
[false],
[false, true, false],
[false, true, false],
[false],
[false],
[false],
[false, true, false],
[false, true, false],
[false, true, false],
[false],
[false],
[false, true, false],
[false, true, false],
[false, true, false],
[false],
[false],
[true, false, true],
[true, false, true],
[false, true, false],
[false, true, false],
[false, true, false],
[true, false, true],
[true, false, true],
[false, true, false],
[false, true, false],
[false, true, false],
[true, false, true],
[true, false, true],
[true, false, true],
[false, true, false],
[false, true, false],
[true, false, true],
[true],
[true, false, true],
[true, false, true],
[true],
[true],
[true],
[true, false, true],
[true, false, true],
[true, false, true],
[true],
[true],
[true, false, true],
[true, false, true],
[true, false, true],
[true],
[true],
[],
[],
[true],
[true],
[true],
[],
[],
[true],
[true],
[true],
[],
[],
[],
[true],
[true],
[]]
def certificate : List St := [⟨0,243,[(4,2), (1,3), (1,1)],true⟩,
⟨1,15,[(1,2), (1,0)],true⟩,
⟨0,0,[],false⟩,
⟨0,63,[(3,2)],false⟩,
⟨1,150,[(4,1), (1,1)],false⟩,
⟨1,48,[(4,2)],false⟩,
⟨1,99,[(4,3), (1,0)],false⟩,
⟨1,198,[(4,0), (1,1)],false⟩,
⟨1,246,[(3,3)],false⟩,
⟨1,252,[(3,0)],false⟩,
⟨0,96,[(1,1)],false⟩,
⟨1,63,[(2,0)],false⟩,
⟨0,54,[(4,3), (1,0)],false⟩,
⟨0,249,[(4,1), (1,0), (1,2)],true⟩,
⟨0,252,[(2,2)],false⟩,
⟨0,246,[(4,3), (1,0), (1,2)],true⟩,
⟨1,207,[(4,0), (1,1), (1,3)],true⟩,
⟨1,108,[(4,3), (1,2)],false⟩,
⟨0,255,[(3,0), (1,0)],false⟩,
⟨1,144,[(4,1)],false⟩,
⟨1,201,[(4,0), (1,3)],false⟩,
⟨0,198,[(4,3), (1,2)],false⟩,
⟨1,63,[(4,2), (1,2), (1,0)],true⟩,
⟨0,240,[(1,1), (1,3)],true⟩,
⟨1,15,[(1,0), (1,2)],true⟩,
⟨1,156,[(4,1), (1,2)],false⟩,
⟨0,204,[(4,0), (1,2)],false⟩,
⟨1,159,[(4,1), (1,0), (1,2)],true⟩,
⟨1,255,[(3,2), (1,2)],false⟩,
⟨0,207,[(3,0)],false⟩,
⟨0,48,[(1,0)],false⟩,
⟨1,207,[(4,0), (1,3), (1,1)],true⟩,
⟨1,255,[(3,3), (1,3)],false⟩,
⟨1,255,[(3,0), (1,0)],false⟩,
⟨1,63,[(4,2), (1,0), (1,2)],true⟩,
⟨1,111,[(2,1)],false⟩,
⟨1,255,[(4,2), (2,2)],false⟩,
⟨1,96,[(4,3)],false⟩,
⟨1,15,[(1,1), (1,3)],true⟩,
⟨0,243,[(2,0)],false⟩,
⟨0,102,[(4,3), (1,1)],false⟩,
⟨0,255,[(4,3), (2,3)],false⟩,
⟨0,252,[(4,0), (1,2), (1,0)],true⟩,
⟨0,195,[(4,2), (1,2)],false⟩,
⟨0,3,[(4,2)],false⟩,
⟨0,144,[(1,3)],false⟩,
⟨0,252,[(4,0), (1,0), (1,2)],true⟩,
⟨0,255,[(4,2), (2,2)],false⟩,
⟨1,195,[(4,0), (1,0)],false⟩,
⟨0,249,[(4,1), (1,2), (1,0)],true⟩,
⟨1,111,[(4,3), (1,3), (1,1)],true⟩,
⟨1,207,[(4,0), (1,2), (1,0)],true⟩,
⟨1,54,[(4,2), (1,1)],false⟩,
⟨0,60,[(4,0), (1,0)],false⟩,
⟨1,153,[(4,1), (1,3)],false⟩,
⟨0,246,[(2,1)],false⟩,
⟨1,63,[(4,2), (1,1), (1,3)],true⟩,
⟨0,240,[(1,3), (1,1)],true⟩,
⟨1,159,[(4,1), (1,2), (1,0)],true⟩,
⟨0,243,[(4,2), (1,0), (1,2)],true⟩,
⟨1,192,[(4,0)],false⟩,
⟨0,249,[(4,1), (1,1), (1,3)],true⟩,
⟨1,243,[(3,2)],false⟩,
⟨1,105,[(4,3), (1,3)],false⟩,
⟨0,108,[(4,0), (1,1)],false⟩,
⟨0,153,[(4,1), (1,3)],false⟩,
⟨1,57,[(4,2), (1,3)],false⟩,
⟨0,252,[(4,0), (1,1), (1,3)],true⟩,
⟨0,255,[(4,0), (2,0)],false⟩,
⟨1,63,[(4,2), (1,3), (1,1)],true⟩,
⟨0,9,[(4,1)],false⟩,
⟨1,15,[(1,3), (1,1)],true⟩,
⟨1,12,[(1,2)],false⟩,
⟨0,192,[(1,2)],false⟩,
⟨1,159,[(4,1), (1,1), (1,3)],true⟩,
⟨0,12,[(4,0)],false⟩,
⟨0,243,[(4,2), (1,2), (1,0)],true⟩,
⟨0,252,[(4,0), (1,3), (1,1)],true⟩,
⟨0,255,[(3,1), (1,1)],false⟩,
⟨1,207,[(4,0), (1,0), (1,2)],true⟩,
⟨0,51,[(4,2), (1,0)],false⟩,
⟨0,159,[(3,1)],false⟩,
⟨1,111,[(4,3), (1,0), (1,2)],true⟩,
⟨1,207,[(2,2)],false⟩,
⟨0,156,[(4,0), (1,3)],false⟩,
⟨1,255,[(4,3), (2,3)],false⟩,
⟨0,249,[(2,3)],false⟩,
⟨0,111,[(3,3)],false⟩,
⟨1,204,[(4,0), (1,2)],false⟩,
⟨0,255,[(3,2), (1,2)],false⟩,
⟨0,99,[(4,2), (1,1)],false⟩,
⟨1,255,[(3,1), (1,1)],false⟩,
⟨1,249,[(3,1)],false⟩,
⟨1,6,[(1,1)],false⟩,
⟨0,6,[(4,3)],false⟩,
⟨1,255,[(4,0), (2,0)],false⟩,
⟨1,159,[(4,1), (1,3), (1,1)],true⟩,
⟨1,255,[(4,1), (2,1)],false⟩,
⟨0,240,[(1,0), (1,2)],true⟩,
⟨1,102,[(4,3), (1,1)],false⟩,
⟨1,111,[(4,3), (1,2), (1,0)],true⟩,
⟨1,111,[(4,3), (1,1), (1,3)],true⟩,
⟨1,147,[(4,1), (1,0)],false⟩,
⟨0,246,[(4,3), (1,3), (1,1)],true⟩,
⟨0,57,[(4,1), (1,0)],false⟩,
⟨0,147,[(4,2), (1,3)],false⟩,
⟨1,60,[(4,2), (1,2)],false⟩,
⟨0,150,[(4,3), (1,3)],false⟩,
⟨1,159,[(2,3)],false⟩,
⟨0,255,[(3,3), (1,3)],false⟩,
⟨1,51,[(4,2), (1,0)],false⟩,
⟨0,105,[(4,1), (1,1)],false⟩,
⟨1,9,[(1,3)],false⟩,
⟨0,243,[(4,2), (1,1), (1,3)],true⟩,
⟨0,240,[(1,2), (1,0)],true⟩,
⟨0,246,[(4,3), (1,2), (1,0)],true⟩,
⟨0,246,[(4,3), (1,1), (1,3)],true⟩,
⟨1,3,[(1,0)],false⟩,
⟨0,255,[(4,1), (2,1)],false⟩,
⟨0,249,[(4,1), (1,3), (1,1)],true⟩,
⟨0,201,[(4,1), (1,2)],false⟩]

def word (a p h : Nat) : List Bool := tab[(a*4+p)*4+h]?.getD []
def bias (w : List Bool) : Int := w.foldl (fun n c => n + if c then -1 else 1) 0
def ceiling (s : St) : Int :=
  let old := s.old.foldl (fun n ap => n + (List.range 4).foldl (fun z h => z + bias (word ap.1 ap.2 h)) 0) 0
  let mx : Int := (List.range 4).foldl (fun n h => n + if s.expected.testBit (4*s.par+h) then 0 else 1) 0
  (mx-old)/2

def insert : Nat → List (Nat × Nat) → Nat → List (List (Nat × Nat))
 | 0, [], 0 => [[]]
 | 0, _, _ => []
 | k+1, A, n =>
   (match A with | [] => [] | x::xs => (insert k xs n).map (x::·)) ++
   (if n=0 then [] else (List.range 4).flatMap (fun p => (insert k A (n-1)).map ((0,p)::·)))

def readBits (q e : Nat) : List Bool → Option Nat
 | [] => some e
 | c::cs => if e.testBit q == c then readBits q (e ^^^ (1 <<< q)) cs else none

def stepWords (s : St) (Z : List (Nat × Nat)) : Option Nat :=
  (List.range 4).foldl (fun x h => x.bind (fun e =>
    readBits (4*s.par+h) e (Z.flatMap (fun ap => word ap.1 ap.2 h)))) (some s.expected)

def transitions (s : St) : List (Option St × Bool) :=
  (List.range (ceiling s).toNat.succ).flatMap (fun n =>
    if s.old.isEmpty && n==0 then [] else
    (insert (s.old.length+n) s.old n).filterMap (fun Z =>
      (stepWords s Z).map (fun e =>
        let dense := s.dense || n>=2 || (n>=1 && s.old.any (fun ap => ap.1==1))
        let X := (Z.filter (fun ap => ap.1<4)).map (fun ap => (ap.1+1,ap.2))
        if X.isEmpty then (none, e==0 && dense)
        else (some ⟨1-s.par,e,X,dense⟩,false))))

def mem (q : St) : Bool := certificate.any (fun t => decide (t=q))

def closed (s : St) : Bool :=
  ceiling s <= 4 && (transitions s).all (fun t =>
    !t.2 && match t.1 with | none => true | some q => mem q)

theorem graph_closed : certificate.all closed = true := by decide +kernel

theorem start_member : mem ⟨0,0,[],false⟩ = true := by decide

theorem mem_iff (q : St) : mem q = true ↔ q ∈ certificate := by
  simp [mem, List.any_eq_true]

theorem no_bad_edge (s : St) (hs : mem s = true) (t : Option St × Bool)
    (ht : t ∈ transitions s) : t.2 = false := by
  have hmem : s ∈ certificate := (mem_iff s).mp hs
  have h := List.all_eq_true.mp graph_closed s hmem
  simp only [closed, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := List.all_eq_true.mp h.2 t ht
  simp only [Bool.and_eq_true] at he
  simpa using he.1

theorem successor_closed (s q : St) (hs : mem s = true)
    (ht : (some q, false) ∈ transitions s) : mem q = true := by
  have hmem : s ∈ certificate := (mem_iff s).mp hs
  have h := List.all_eq_true.mp graph_closed s hmem
  simp only [closed, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := List.all_eq_true.mp h.2 (some q,false) ht
  simpa using he

inductive Reachable : St → Prop where
  | start : Reachable ⟨0,0,[],false⟩
  | next {s q : St} : Reachable s → (some q,false) ∈ transitions s → Reachable q

theorem reachable_mem {s : St} (h : Reachable s) : mem s = true := by
  induction h with
  | start => exact start_member
  | next prev edge ih => exact successor_closed _ _ ih edge

theorem cannot_accept_dense {s : St} (h : Reachable s) :
    (none,true) ∉ transitions s := by
  intro hbad
  have q := no_bad_edge s (reachable_mem h) (none,true) hbad
  contradiction

#print axioms cannot_accept_dense
#print axioms graph_closed
#print axioms no_bad_edge
#print axioms successor_closed
end StripCert
