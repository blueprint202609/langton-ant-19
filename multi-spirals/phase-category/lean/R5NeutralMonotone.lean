import Lean
namespace R5NeutralMonotone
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
theorem bool_good (a b : Bool) (k : Nat)
    (h : ((!(!a && b)) && (!(a && b) || k==0) && (!(!a && !b) || k==1))=true) :
    Good a b k := by
  cases a <;> cases b <;> simp [Good] at * <;> omega

inductive NeutralPath : Bool → Bool → List Nat → Prop
 | nil (a : Bool) : NeutralPath a a []
 | cons {a b c : Bool} {k : Nat} {ks : List Nat} :
   Good a b k → NeutralPath b c ks → NeutralPath a c (k::ks)

theorem low_path {a b : Bool} {ks : List Nat} (p : NeutralPath a b ks) :
    a=false → b=false ∧ ∀ k, k∈ks → k=1 := by
  induction p with
  | nil a => simp
  | @cons a b c k ks good rest ih =>
    intro ha
    have hb : b=false := good.1 ha
    obtain ⟨hc,hs⟩ := ih hb
    refine ⟨hc, ?_⟩
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with h | h
    · subst j; exact good.2.2 ha hb
    · exact hs j h

theorem high_path {a b : Bool} {ks : List Nat} (p : NeutralPath a b ks) :
    a=true → b=true → ∀ k, k∈ks → k=0 := by
  induction p with
  | nil a => simp
  | @cons a b c k ks good rest ih =>
    intro ha hc
    have hb : b=true := by
      cases h : b
      · have hcf := (low_path rest h).1
        simp [hc] at hcf
      · rfl
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with h | h
    · subst j; exact good.2.1 ha hb
    · exact ih hb hc j h

def rankAction (k i : Nat) : Nat :=
 if k=0 then i
 else if k=1 then
   if i=1 then 2 else if i=2 then 1 else if i=3 then 4 else if i=4 then 3 else i
 else if i=0 then 1 else if i=1 then 0 else if i=2 then 3 else if i=3 then 2 else i
def rankWord : List Nat → Nat → Nat
 | [],i => i
 | k::ks,i => rankWord ks (rankAction k i)
theorem rank_fix {ks : List Nat} (h : ∀ k, k∈ks → k=0 ∨ k=1) :
    rankWord ks 0=0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk := h k (by simp)
    have ht : ∀ j, j∈ks → j=0 ∨ j=1 := by
      intro j hj; exact h j (by simp [hj])
    rcases hk with hk | hk
    · subst k; simpa [rankWord,rankAction] using ih ht
    · subst k; simpa [rankWord,rankAction] using ih ht
theorem neutral_closed_fixes_rank0 {a : Bool} {ks : List Nat}
    (p : NeutralPath a a ks) : rankWord ks 0=0 := by
  apply rank_fix
  intro k hk
  cases h:a
  · exact Or.inr ((low_path p h).2 k hk)
  · exact Or.inl (high_path p h h k hk)
theorem S_forces_drop {a b : Bool} (g : Good a b 2) :
    a=true ∧ b=false := by
  cases a <;> cases b <;> simp [Good] at *
theorem neutral_path_at_most_one_S {a b : Bool} {ks : List Nat}
    (p : NeutralPath a b ks) : (ks.filter (fun k => k==2)).length ≤ 1 := by
  induction p with
  | nil a => simp
  | @cons a b c k ks good rest ih =>
    by_cases hk : k=2
    · subst k
      have hb := (S_forces_drop good).2
      have htail := (low_path rest hb).2
      have hempty : ks.filter (fun j => j==2) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j hj
        have hh := (List.mem_filter.mp hj)
        have hj1 := htail j hh.1
        simp [hj1] at hh
      simp [hempty]
    · simp [hk,ih]

#print axioms bool_good
#print axioms low_path
#print axioms high_path
#print axioms neutral_closed_fixes_rank0
#print axioms S_forces_drop
#print axioms neutral_path_at_most_one_S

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

theorem table_check : allTypes.all checkType = true := by decide
theorem catalog_good (K : Corner) (c x y : Nat)
    (hK : K∈allTypes) (hc : c∈List.range 4)
    (hx : x∈List.range 4) (hy : y∈List.range 4)
    (ht : (x+y+c)%2=0) :
    Good (phaseIn K c (x,y)) (phaseOut K c (x,y)) K.kind := by
  have h0 : checkType K=true := List.all_eq_true.mp table_check K hK
  unfold checkType at h0
  have h1 := List.all_eq_true.mp h0 c hc
  have h2 := List.all_eq_true.mp h1 x hx
  have h3 := List.all_eq_true.mp h2 y hy
  simp only [checkCorner,ht,if_pos] at h3
  exact bool_good _ _ _ h3
theorem port_even_add (p : Pos) :
  (add p (2,2)).1%2=p.1%2 ∧ (add p (2,2)).2%2=p.2%2 := by
  unfold add
  simp
  omega
#print axioms table_check
#print axioms catalog_good
#print axioms port_even_add

def ybit (P : List Pos) (i : Nat) : Nat :=
  ((P.get? i).getD (0,0)).2%2
def seamCheck (K : Corner) (c : Nat) (t : Pos) : Bool :=
  if (t.1+t.2+c)%2=0 then
    let P := K.P.map (fun p => add (rot p c) t)
    let Q := K.Q.map (fun p => add (rot p c) t)
    decide (ybit P 3 ≠ ybit P 4 ∧ ybit Q (rankAction K.kind 3) = ybit Q (rankAction K.kind 4))
  else true
def seamType (K : Corner) : Bool :=
 (List.range 4).all (fun c =>
  (List.range 4).all (fun x => (List.range 4).all (fun y => seamCheck K c (x,y))))
theorem seam_table : allTypes.all seamType = true := by decide
theorem catalog_seam (K : Corner) (c x y : Nat)
    (hK : K∈allTypes) (hc : c∈List.range 4)
    (hx : x∈List.range 4) (hy : y∈List.range 4)
    (ht : (x+y+c)%2=0) :
    let P := K.P.map (fun p => add (rot p c) (x,y))
    let Q := K.Q.map (fun p => add (rot p c) (x,y))
    ybit P 3 ≠ ybit P 4 ∧ ybit Q (rankAction K.kind 3) = ybit Q (rankAction K.kind 4) := by
  have h0 : seamType K=true := List.all_eq_true.mp seam_table K hK
  unfold seamType at h0
  have h1 := List.all_eq_true.mp h0 c hc
  have h2 := List.all_eq_true.mp h1 x hx
  have h3 := List.all_eq_true.mp h2 y hy
  simpa [seamCheck,ht] using h3

abbrev Bits := Bool × Bool × Bool × Bool × Bool
def bit (b : Bool) : Nat := if b then 1 else 0
def flip (a b : Bool) : Nat := bit (a != b)
def fl (a b : Bits) : Nat :=
 flip a.1 b.1 + flip a.2.1 b.2.1 + flip a.2.2.1 b.2.2.1 +
 flip a.2.2.2.1 b.2.2.2.1 + flip a.2.2.2.2 b.2.2.2.2
def wt (a : Bits) : Nat :=
 bit a.1 + bit a.2.1 + bit a.2.2.1 + bit a.2.2.2.1 + bit a.2.2.2.2
def pairDiff (a : Bits) : Bool := a.2.2.2.1 != a.2.2.2.2
theorem flip_parity (a b : Bool) : (flip a b)%2=(bit a+bit b)%2 := by cases a <;> cases b <;> decide
theorem fl_parity (a b : Bits) : (fl a b)%2=(wt a+wt b)%2 := by
  simp only [fl,wt]
  have h1:=flip_parity a.1 b.1
  have h2:=flip_parity a.2.1 b.2.1
  have h3:=flip_parity a.2.2.1 b.2.2.1
  have h4:=flip_parity a.2.2.2.1 b.2.2.2.1
  have h5:=flip_parity a.2.2.2.2 b.2.2.2.2
  omega
theorem flip_two (a b c d : Bool) (h : (a != b) ≠ (c != d)) :
    1≤flip a c+flip b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [flip,bit] at *
theorem seam_one (a b : Bits) (h : pairDiff a ≠ pairDiff b) :
    1≤fl a b := by
  have h1 := flip_two a.2.2.2.1 a.2.2.2.2 b.2.2.2.1 b.2.2.2.2 h
  unfold fl
  omega
theorem seam_neutral_two (a b : Bits) (h : pairDiff a ≠ pairDiff b)
    (hn : wt a %4=wt b%4) : 2≤fl a b := by
  have h1:=seam_one a b h
  have h2:=fl_parity a b
  omega
theorem eight_corners (l r s : Nat)
    (hw : (l:Int)-(r:Int)-(s:Int)=4) (hr : 1≤r) (hs : 1≤s) : 8≤l+r+s := by omega
theorem normal_flip_budget (k m F : Nat) (hm : m≤k) (h : 2*(k-m)+m≤F) :
    2*k-m≤F := by omega
theorem one_nonneutral_minimal (k F : Nat) (hk : 8≤k)
    (h : 2*(k-1)+1≤F) : 15≤F := by omega
#print axioms seam_table
#print axioms catalog_seam
#print axioms seam_one
#print axioms seam_neutral_two
#print axioms eight_corners
#print axioms one_nonneutral_minimal

-- Codes of five normal-parity bits (rank 1 is the most significant).
def normalBit (h : Nat) (p : Pos) : Nat := (if h%2=0 then p.2 else p.1)%2
def normalCode (h : Nat) (P : List Pos) : Nat :=
  P.foldl (fun n p => 2*n + normalBit h p) 0
def outCode (h : Nat) (K : Corner) (Q : List Pos) : Nat :=
  normalCode h ((List.range 5).map (fun i => (Q.get? (rankAction K.kind i)).getD (0,0)))
def HLin : List Nat := [6,9,22,25] -- 00110 01001 10110 11001
def HLout : List Nat := [24,7]    -- 11000 00111
def LRin : List Nat := [2,29]     -- 00010 11101
def LRout : List Nat := [15,16]   -- 01111 10000
def Sin : List Nat := [5,26]      -- 00101 11010
def Sout : List Nat := [31,0]     -- 11111 00000
def normalTableEntry (K : Corner) (c : Nat) (t : Pos) : Bool :=
  if (t.1+t.2+c)%2≠0 then true else
    let P:=K.P.map (fun p => add (rot p c) t)
    let Q:=K.Q.map (fun p => add (rot p c) t)
    let a:=phaseIn K c t
    let b:=phaseOut K c t
    let i:=normalCode (hIn K.kind c) P
    let j:=outCode (hOut K.kind c) K Q
    if K.kind=0 ∧ a=true ∧ b=true then decide (i∈HLin ∧ j∈HLout)
    else if K.kind=1 ∧ a=false ∧ b=false then decide (i∈LRin ∧ j∈LRout)
    else if K.kind=2 then decide (i∈Sin ∧ j∈Sout)
    else true
def normalTableType (K : Corner) : Bool :=
 (List.range 4).all (fun c =>
  (List.range 4).all (fun x => (List.range 4).all (fun y => normalTableEntry K c (x,y))))
theorem normal_table_check : allTypes.all normalTableType = true := by decide
def codeWeight (a : Nat) : Nat :=
  (List.range 5).foldl (fun n i => n+a/2^i%2) 0
def codeDist (a b : Nat) : Nat :=
  (List.range 5).foldl (fun n i => n+(if a/2^i%2=b/2^i%2 then 0 else 1)) 0
def checkPair (A B : List Nat) (neutral : Bool) (lower : Nat) : Bool :=
 A.all (fun a => B.all (fun b =>
   if neutral && (codeWeight a%4 != codeWeight b%4) then true
   else decide (lower≤codeDist a b)))
theorem LL_two : checkPair HLout HLin true 2=true := by decide
theorem LS_four : checkPair HLout Sin true 4=true := by decide
theorem SR_four : checkPair Sout LRin true 4=true := by decide
theorem RR_two : checkPair LRout LRin true 2=true := by decide
theorem RL_two : checkPair LRout HLin false 2=true := by decide
theorem pair_bound (A B : List Nat) (n : Bool) (lower a b : Nat)
    (h : checkPair A B n lower=true) (ha : a∈A) (hb : b∈B)
    (hc : n=true → codeWeight a%4=codeWeight b%4) : lower≤codeDist a b := by
  unfold checkPair at h
  have h1 := List.all_eq_true.mp h a ha
  have h2 := List.all_eq_true.mp h1 b hb
  cases n
  · simpa using h2
  · have he:=hc rfl
    simpa [he] using h2
theorem replicate_of_all (ks : List Nat) (v : Nat)
    (h : ∀ j, j∈ks → j=v) : ks=List.replicate ks.length v := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk := h k (by simp)
    have htail : ∀ j, j∈ks → j=v := by
      intro j hj; exact h j (by simp [hj])
    rw [hk]
    change v::ks = v::List.replicate ks.length v
    exact congrArg (List.cons v) (ih htail)
theorem one_drop_word {a b : Bool} {ks : List Nat} (p : NeutralPath a b ks) :
    a=true → b=false →
    ∃ l r k, ks=List.replicate l 0 ++ [k] ++ List.replicate r 1 := by
  induction p with
  | nil a =>
    intro ha hb
    simp [ha] at hb
  | @cons a b c k ks good rest ih =>
    intro ha hc
    cases hb : b
    · have hh := (low_path rest hb).2
      have hp := replicate_of_all ks 1 hh
      refine ⟨0,ks.length,k,?_⟩
      change k::ks = k::List.replicate ks.length 1
      exact congrArg (List.cons k) hp
    · obtain ⟨l,r,j,hj⟩ := ih hb hc
      have hk : k=0 := good.2.1 ha hb
      refine ⟨l+1,r,j,?_⟩
      simp [hk,hj,List.replicate_succ]
theorem one_nonneutral_twenty (l r F : Nat) (hw : l=r+5) (hr : 1≤r)
    (h : 2*(l-1)+4+4+2*(r-1)+2≤F) :
    20≤F ∧ 2*(l+r+1)+4≤F := by omega
#print axioms normal_table_check
#print axioms LS_four
#print axioms SR_four
#print axioms RL_two
#print axioms pair_bound
#print axioms one_drop_word
#print axioms one_nonneutral_twenty
end R5NeutralMonotone
