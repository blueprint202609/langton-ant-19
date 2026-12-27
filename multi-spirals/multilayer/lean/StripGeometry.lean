import StripCertificate
import Charge
namespace StripGeom
open StripCert AntCharge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- false is R (white), true is L (black). -/
def V : List Bool := [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false]

abbrev XY := Int × Int
abbrev Read := XY × Bool
/-- Headings N,E,S,W are 0,1,2,3. A turn is followed by a unit step. -/
def unit (d : Nat) : XY :=
  if d = 0 then (0,1) else if d = 1 then (1,0) else if d = 2 then (0,-1) else (-1,0)
def moved (p : XY) (d : Nat) : XY := (p.1 + (unit d).1, p.2 + (unit d).2)
def turns (p : XY) (d : Nat) : List Bool → List Read × (XY × Nat)
 | [] => ([], p,d)
 | c::cs =>
    let e := (d + (if c then 3 else 1))%4
    let tail := turns (moved p e) e cs
    ((p,c)::tail.1, tail.2)

def trace : List Read := (turns (0,0) 0 V).1

theorem wall_displacement : (turns (0,0) 0 V).2 = ((-4,0),0) := by decide

theorem wall_xy_bounds : trace.all (fun r =>
 (decide (-4 ≤ r.1.1 ∧ r.1.1 ≤ 1 ∧ -4 ≤ r.1.2 ∧ r.1.2 ≤ 0))) = true := by decide

/-- Lexicographic order by x, then by original reading position. 
    In a fixed row and residue class, j increases with the template x-coordinate. -/
def geomWord (age phase h : Nat) : List Bool :=
  (List.range 6).flatMap fun x => (trace.filter fun r =>
    decide (r.1.1 = (Int.ofNat x - 4) ∧ r.1.2 = -(Int.ofNat age) ∧
      (Int.ofNat phase + r.1.1-r.1.2)%4 = Int.ofNat h)).map Prod.snd

def geomTab : List (List Bool) :=
  (List.range 5).flatMap fun a =>
  (List.range 4).flatMap fun p =>
  (List.range 4).map (geomWord a p)

theorem certificate_table_is_actual_wall : StripCert.tab = geomTab := by decide +kernel

/-- The two top readings are both white and the entire row charge is 2. -/
theorem top_row_supply :
    (List.range 4).all (fun p => decide (
      (List.range 4).foldl (fun n h => n+charge (geomWord 0 p h)) (0:Int) = 2)) = true := by decide

/-- Each full layer contributes balanced charge separately to the 8 residue
    classes. This also guarantees an even total number of readings in each. -/
theorem balanced_layer :
    (List.range 4).all (fun p =>
      (List.range 2).all (fun b =>
        (List.range 4).all (fun h =>
          decide (charge (((List.range 5).filter (fun a => a%2==b)).flatMap (fun a => geomWord a p h)) = 0)))) = true := by decide +kernel

/-- Equality of positions implies the two advertised congruences. -/
theorem residue_necessary (x y xi Yi g j px py : Int)
    (hx : x = xi+2*g-4*j+px) (hy : y = Yi+2*g+py) :
    y%2 = (Yi+py)%2 ∧ (x-y)%4 = ((xi-Yi)+px-py)%4 := by omega

/-- These congruences suffice for the unique unrestricted integer lift.
    Any finite wall repetition bounds are separate geometric obligations. -/
theorem residue_sufficient (x y xi Yi px py : Int)
    (hy : y%2 = (Yi+py)%2) (hx : (x-y)%4 = ((xi-Yi)+px-py)%4) :
    ∃ g j : Int, x = xi+2*g-4*j+px ∧ y = Yi+2*g+py := by
  refine ⟨(y-Yi-py)/2, ((xi-Yi)+y-py+px-x)/4, ?_⟩
  constructor <;> omega

theorem lift_unique (x y u v g j g' j' : Int)
    (a : x = u+2*g-4*j) (b : y = v+2*g)
    (a' : x = u+2*g'-4*j') (b' : y = v+2*g') :
    g = g' ∧ j = j' := by omega

theorem group_order (y Yi py Yj qy gi gj : Int)
    (a : y = Yi+2*gi+py) (b : y = Yj+2*gj+qy) :
    gi < gj ↔ -(Yi+py) < -(Yj+qy) := by omega

theorem repeat_order (x xi g j j' u u' : Int)
    (a : x = xi+2*g-4*j+u) (b : x = xi+2*g-4*j'+u') :
    j < j' ↔ u < u' := by omega

/-- Inserting all age-zero layers in any chronological order without
    disturbing the relative order of the previously active layers. -/
inductive Mix : List (Nat × Nat) → Nat → List (Nat × Nat) → Prop
 | done : Mix [] 0 []
 | old {x A n Z} : Mix A n Z → Mix (x::A) n (x::Z)
 | new {p A n Z} : p < 4 → Mix A n Z → Mix A (n+1) ((0,p)::Z)

theorem insert_complete {A n Z} (h : Mix A n Z) :
    Z ∈ StripCert.insert (A.length+n) A n := by
  induction h with
  | done => decide
  | @old x A n Z h ih =>
    simp only [List.length_cons, Nat.succ_add, StripCert.insert]
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩))
  | @new p A n Z hp h ih =>
    simp only [Nat.add_succ, StripCert.insert, Nat.add_one_ne_zero, ite_false]
    exact List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr
        ⟨_, List.mem_range.mpr hp, List.mem_map.mpr ⟨_,ih,rfl⟩⟩))


/-- Offset transport through an integer additive fold. -/
theorem fold_add {α : Type} (f : α → Int) (L : List α) (z : Int) :
    L.foldl (fun n a => n + f a) z = z + L.foldl (fun n a => n + f a) 0 := by
  induction L generalizing z with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl]
    rw [ih (z + f a), ih (0 + f a)]
    omega

theorem bias_charge (w : List Bool) : StripCert.bias w = charge w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    unfold StripCert.bias
    simp only [List.foldl, Int.zero_add]
    rw [fold_add]
    change (if c then -1 else 1) + StripCert.bias cs = _
    rw [ih]
    rfl

def rb (ap : Nat × Nat) : Int :=
  (List.range 4).foldl (fun n h => n + StripCert.bias (StripCert.word ap.1 ap.2 h)) 0
def tb (A : List (Nat × Nat)) : Int := A.foldl (fun n a => n + rb a) 0
def colCharge (A : List (Nat × Nat)) (h : Nat) : Int :=
  charge (A.flatMap fun ap => StripCert.word ap.1 ap.2 h)

theorem tb_cons (ap : Nat × Nat) (A : List (Nat × Nat)) :
    tb (ap::A) = rb ap + tb A := by
  unfold tb
  simp only [List.foldl, Int.zero_add]
  exact fold_add rb A (rb ap)

theorem range4 : List.range 4 = [0,1,2,3] := by decide

theorem rb_top_all : (List.range 4).all (fun p => decide (rb (0,p)=2)) = true := by decide

theorem rb_top (p : Nat) (hp : p<4) : rb (0,p)=2 :=
  of_decide_eq_true (List.all_eq_true.mp rb_top_all _ (List.mem_range.mpr hp))

theorem mix_bias {A n Z} (h : Mix A n Z) :
    tb Z = tb A + 2*(Int.ofNat n) := by
  induction h with
  | done => decide
  | @old x A n Z h ih => rw [tb_cons, tb_cons, ih]; omega
  | @new p A n Z hp h ih =>
    rw [tb_cons,rb_top p hp,ih]
    change 2 + (tb A + 2 * (n:Int)) = tb A + 2 * ((n+1:Nat):Int)
    omega

theorem rb_eq (ap : Nat × Nat) : rb ap =
    charge (word ap.1 ap.2 0) + charge (word ap.1 ap.2 1) +
      charge (word ap.1 ap.2 2) + charge (word ap.1 ap.2 3) := by
  rw [rb,range4]
  simp [List.foldl,bias_charge]

theorem total_bias_eq (A : List (Nat × Nat)) :
    tb A = colCharge A 0 + colCharge A 1 + colCharge A 2 + colCharge A 3 := by
  induction A with
  | nil => decide
  | cons x xs ih =>
    rw [tb_cons,rb_eq,ih]
    unfold colCharge
    simp only [List.flatMap_cons, charge_append]
    omega

def initial (s : St) (h : Nat) : Bool := s.expected.testBit (4*s.par+h)

/-- A necessary bound on any number of simultaneously newly arriving layers;
    the proof does not impose a bound or truncate the search. -/
theorem ceiling_admits (s : St) {n Z} (hm : Mix s.old n Z)
    (alts : ∀ h, h<4 → Alt (initial s h) (Z.flatMap (fun ap => word ap.1 ap.2 h))) :
    (Int.ofNat n) ≤ ceiling s := by
  have a0 := (charge_alternating _ _ (alts 0 (by decide))).2
  have a1 := (charge_alternating _ _ (alts 1 (by decide))).2
  have a2 := (charge_alternating _ _ (alts 2 (by decide))).2
  have a3 := (charge_alternating _ _ (alts 3 (by decide))).2
  have hsum := mix_bias hm
  rw [total_bias_eq] at hsum
  unfold colCharge at hsum
  change (Int.ofNat n) ≤ (((List.range 4).foldl (fun n h => n + if initial s h then 0 else 1) (0:Int) - tb s.old)/2)
  rw [range4]
  simp only [List.foldl, Int.zero_add]
  omega


theorem flip_self (e q : Nat) :
    (e ^^^ (1 <<< q)).testBit q = !(e.testBit q) := by
  rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow]
  simp

theorem flip_other (e q k : Nat) (hk : k ≠ q) :
    (e ^^^ (1 <<< q)).testBit k = e.testBit k := by
  rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow]
  simp [Ne.symm hk]

/-- If a column is genuinely alternating from its current color, the
    machine reading that column accepts, and leaves the other colors alone. -/
theorem readBits_complete (q e : Nat) (w : List Bool) (ha : Alt (e.testBit q) w) :
    ∃ e', readBits q e w = some e' ∧
      ∀ k, k ≠ q → e'.testBit k = e.testBit k := by
  induction w generalizing e with
  | nil => exact ⟨e,rfl,fun _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨hc,hr⟩ := ha
    have hr' : Alt ((e ^^^ (1 <<< q)).testBit q) cs := by rw [flip_self]; exact hr
    obtain ⟨e',hs,ho⟩ := ih _ hr'
    refine ⟨e',?_,?_⟩
    · unfold readBits
      simp [hc,hs]
    · intro k hk
      exact (ho k hk).trans (flip_other _ _ _ hk)

theorem row_accept (s : St) (Z : List (Nat × Nat))
    (alts : ∀ h, h<4 → Alt (initial s h) (Z.flatMap (fun ap => word ap.1 ap.2 h))) :
    ∃ e, stepWords s Z = some e := by
  let q := fun h => 4*s.par+h
  let w := fun h => Z.flatMap (fun ap => word ap.1 ap.2 h)
  obtain ⟨e0,h0,t0⟩ := readBits_complete (q 0) s.expected (w 0) (alts 0 (by decide))
  have a1 : Alt (e0.testBit (q 1)) (w 1) := by
    rw [t0 _ (by simp [q])]
    exact alts 1 (by decide)
  obtain ⟨e1,h1,t1⟩ := readBits_complete (q 1) e0 (w 1) a1
  have a2 : Alt (e1.testBit (q 2)) (w 2) := by
    rw [t1 _ (by simp [q]), t0 _ (by simp [q])]
    exact alts 2 (by decide)
  obtain ⟨e2,h2,t2⟩ := readBits_complete (q 2) e1 (w 2) a2
  have a3 : Alt (e2.testBit (q 3)) (w 3) := by
    rw [t2 _ (by simp [q]), t1 _ (by simp [q]), t0 _ (by simp [q])]
    exact alts 3 (by decide)
  obtain ⟨e3,h3,t3⟩ := readBits_complete (q 3) e2 (w 3) a3
  refine ⟨e3,?_⟩
  unfold stepWords
  rw [range4]
  simp only [List.foldl, Option.bind_some]
  change (((readBits (q 0) s.expected (w 0)).bind
    (fun e => readBits (q 1) e (w 1))).bind
    (fun e => readBits (q 2) e (w 2))).bind
    (fun e => readBits (q 3) e (w 3)) = some e3
  simp [h0,h1,h2,h3]

def nextEdge (s : St) (Z : List (Nat × Nat)) (n e : Nat) : Option St × Bool :=
  let dense := s.dense || n>=2 || (n>=1 && s.old.any (fun ap => ap.1==1))
  let X := (Z.filter (fun ap => ap.1<4)).map (fun ap => (ap.1+1,ap.2))
  if X.isEmpty then (none, e==0 && dense)
  else (some ⟨1-s.par,e,X,dense⟩,false)

/-- Every non-idle geometric row satisfying the alternating color
    constraint and the chronological insertion relation occurs among the
    certificate's transitions. -/
theorem valid_row_edge (s : St) {n Z} (hm : Mix s.old n Z)
    (hbusy : ¬ (s.old.isEmpty && n==0) = true)
    (alts : ∀ h, h<4 → Alt (initial s h) (Z.flatMap (fun ap => word ap.1 ap.2 h))) :
    ∃ e, stepWords s Z = some e ∧ nextEdge s Z n e ∈ transitions s := by
  have hb := ceiling_admits s hm alts
  have hn0 : 0 ≤ Int.ofNat n := Int.natCast_nonneg n
  have h0 : 0 ≤ ceiling s := Int.le_trans hn0 hb
  have hn : n ≤ (ceiling s).toNat := (Int.le_toNat h0).mpr (by exact hb)
  have hnr : n ∈ List.range (ceiling s).toNat.succ := List.mem_range.mpr (by omega)
  obtain ⟨e,he⟩ := row_accept s Z alts
  refine ⟨e,he,?_⟩
  unfold transitions
  apply List.mem_flatMap.mpr
  refine ⟨n,hnr,?_⟩
  rw [if_neg hbusy]
  apply List.mem_filterMap.mpr
  refine ⟨Z, insert_complete hm, ?_⟩
  rw [he]
  rfl

/-- A reachable state with a valid chronological row is extended by
    another reachable state, or terminates without dense acceptance. -/
theorem valid_row_closed (s : St) {n Z} (hr : Reachable s)
    (hm : Mix s.old n Z)
    (hbusy : ¬ (s.old.isEmpty && n==0) = true)
    (alts : ∀ h, h<4 → Alt (initial s h) (Z.flatMap (fun ap => word ap.1 ap.2 h))) :
    ∃ e, stepWords s Z = some e ∧ (nextEdge s Z n e).2 = false ∧
      ∀ q, (nextEdge s Z n e).1 = some q → Reachable q := by
  obtain ⟨e,hw,he⟩ := valid_row_edge s hm hbusy alts
  have h := no_bad_edge s (reachable_mem hr) (nextEdge s Z n e) he
  refine ⟨e,hw,h,?_⟩
  intro q hq
  have heq : nextEdge s Z n e = (some q,false) := Prod.ext hq h
  exact Reachable.next hr (heq ▸ he)

#print axioms valid_row_closed
#print axioms readBits_complete
#print axioms row_accept
#print axioms valid_row_edge
#print axioms rb_top
#print axioms mix_bias
#print axioms total_bias_eq
#print axioms ceiling_admits
#print axioms certificate_table_is_actual_wall
#print axioms balanced_layer
#print axioms residue_sufficient
#print axioms lift_unique
#print axioms insert_complete
end StripGeom
