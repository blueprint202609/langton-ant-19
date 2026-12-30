import OddLayer
namespace PhaseLaw
open OddLayer

def dcode : Dir→Int
  | .N => 0 | .E => 1 | .S => 2 | .W => 3
def dx : Dir→Int | .E=>1 | .W=>-1 | _=>0
def dy : Dir→Int | .N=>1 | .S=>-1 | _=>0

def nth : List Int→Nat→Int
  | [],_=>0 | a::_,0=>a | _::t,n+1=>nth t n

structure Certificate where
  stride : Nat
  modulus : Int
  weights : List Int
  potential : List Int

def coeff (c : Certificate) (i : Nat) : Int := nth c.weights i
def wx (c : Certificate) := coeff c (2*c.stride)
def wy (c : Certificate) := coeff c (2*c.stride+1)

def idx (c : Certificate) (a h : Int) : Nat := c.stride * a.toNat + h.toNat
def pot (c : Certificate) (a h : Int) (d : Dir) : Int :=
  nth c.potential (4*idx c a h+(dcode d).toNat)

/-- A directed quotient transition, with signed charge and lifted displacement. -/
def LocalLaw (c : Certificate) (a h : Int) (d : Dir) (b : Bool) : Prop :=
  let e := turnDir d b
  (pot c ((a+dy e)%2) ((h+dx e-dy e)%(c.stride:Int)) e -
   pot c a h d - coeff c (idx c a h)*sign b -
   wx c*dx e - wy c*dy e)%c.modulus=0

def checkLocal (c : Certificate) (a h : Nat) (d : Dir) (b : Bool) : Bool :=
  if ((h:Int)+dcode d)%2=0 then
    decide ((pot c (((a:Int)+dy (turnDir d b))%2)
      (((h:Int)+dx (turnDir d b)-dy (turnDir d b))%(c.stride:Int)) (turnDir d b) -
      pot c a h d - coeff c (idx c a h)*sign b -
      wx c*dx (turnDir d b) - wy c*dy (turnDir d b))%c.modulus=0)
  else true

def allBelow : Nat → (Nat→Bool) → Bool
  | 0,_ => true
  | n+1,p => p n && allBelow n p

theorem allBelow_sound (p : Nat→Bool) (n : Nat) (h : allBelow n p=true)
    (i : Nat) (hi : i<n) : p i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp [allBelow] at h
    by_cases he : i=n
    · simpa [he] using h.1
    · exact ih h.2 (by omega)

def check (c : Certificate) : Bool :=
  allBelow 2 (fun a => allBelow c.stride (fun h =>
    [Dir.N,Dir.E,Dir.S,Dir.W].all (fun d =>
      checkLocal c a h d false && checkLocal c a h d true)))

theorem checked_local (c : Certificate) (hc : check c=true)
    (a h : Int) (ha0 : 0≤a) (ha1 : a<2)
    (hh0 : 0≤h) (hh1 : h<(c.stride:Int)) (d : Dir) (b : Bool)
    (hp : (h+dcode d)%2=0) : LocalLaw c a h d b := by
  have haN : a.toNat<2 := (Int.toNat_lt ha0).2 ha1
  have hhN : h.toNat<c.stride := (Int.toNat_lt hh0).2 hh1
  unfold check at hc
  have hrow := allBelow_sound _ 2 hc a.toNat haN
  have hphase := allBelow_sound _ c.stride hrow h.toNat hhN
  have hd := List.all_eq_true.mp hphase d (by cases d <;> simp)
  have hturn : checkLocal c a.toNat h.toNat d b=true := by
    simp at hd
    cases b
    · exact hd.1
    · exact hd.2
  unfold checkLocal at hturn
  rw [Int.toNat_of_nonneg ha0,Int.toNat_of_nonneg hh0] at hturn
  simp [hp] at hturn
  exact hturn

def physical (p : Pose) : Prop := (p.x-p.y+dcode p.dir)%2=0

theorem physical_step (p : Pose) (b : Bool) (hp : physical p) :
    physical (geoStep p b) := by
  rcases p with ⟨x,y,d⟩
  cases d <;> cases b <;> simp [physical,geoStep,turnDir,dcode] at * <;> omega

theorem actual_step (p : Pose) (b : Bool) :
    (geoStep p b).dir=turnDir p.dir b ∧
    (geoStep p b).x=p.x+dx (turnDir p.dir b) ∧
    (geoStep p b).y=p.y+dy (turnDir p.dir b) := by
  rcases p with ⟨x,y,d⟩
  cases d <;> cases b <;> simp [geoStep,turnDir,dx,dy] <;> omega

def posePot (c : Certificate) (p : Pose) : Int :=
  pot c (p.y%2) ((p.x-p.y)%(c.stride:Int)) p.dir

def eventIdx (c : Certificate) (e : Event) := idx c (e.y%2) ((e.x-e.y)%(c.stride:Int))
def readWeight (c : Certificate) (e : Event) := coeff c (eventIdx c e)*sign e.right

theorem phase_parity (c : Certificate) (hs : c.stride%2=0) (p : Pose) (hp : physical p) :
    (((p.x-p.y)%(c.stride:Int))+dcode p.dir)%2=0 := by
  have hd : (2:Int) ∣ (c.stride:Int) := by
    refine ⟨(c.stride/2:Int),?_⟩
    omega
  have hq := Int.emod_emod_of_dvd (p.x-p.y) hd
  unfold physical at hp
  rw [Int.add_emod, hq, ← Int.add_emod]
  exact hp

theorem step_law (c : Certificate) (hc : check c=true)
    (hs : 0<c.stride) (he : c.stride%2=0) (p : Pose) (b : Bool)
    (hp : physical p) :
    (posePot c (geoStep p b)-posePot c p-readWeight c ⟨p.x,p.y,b⟩ -
      wx c*((geoStep p b).x-p.x)-wy c*((geoStep p b).y-p.y))%c.modulus=0 := by
  have ha0 := Int.emod_nonneg p.y (show (2:Int)≠0 by decide)
  have ha1 := Int.emod_lt_of_pos p.y (show (0:Int)<2 by decide)
  have hh0 := Int.emod_nonneg (p.x-p.y) (show (c.stride:Int)≠0 by omega)
  have hh1 := Int.emod_lt_of_pos (p.x-p.y) (show (0:Int)<c.stride by omega)
  have hh := checked_local c hc (p.y%2) ((p.x-p.y)%(c.stride:Int))
    ha0 ha1 hh0 hh1 p.dir b (phase_parity c he p hp)
  rcases actual_step p b with ⟨hd,hx,hy⟩
  have hrow : (geoStep p b).y%2 = (p.y%2+dy (turnDir p.dir b))%2 := by
    rw [hy,Int.emod_add_emod]
  have hphase : ((geoStep p b).x-(geoStep p b).y)%(c.stride:Int) =
    (((p.x-p.y)%(c.stride:Int))+dx (turnDir p.dir b)-dy (turnDir p.dir b))%(c.stride:Int) := by
    rw [hx,hy]
    have h1 : p.x+dx (turnDir p.dir b)-(p.y+dy (turnDir p.dir b)) =
      p.x-p.y+(dx (turnDir p.dir b)-dy (turnDir p.dir b)) := by omega
    have h2 : ((p.x-p.y)%(c.stride:Int))+dx (turnDir p.dir b)-dy (turnDir p.dir b) =
      ((p.x-p.y)%(c.stride:Int))+(dx (turnDir p.dir b)-dy (turnDir p.dir b)) := by omega
    rw [h1,h2,Int.emod_add_emod]
  have hx' : (geoStep p b).x-p.x=dx (turnDir p.dir b) := by omega
  have hy' : (geoStep p b).y-p.y=dy (turnDir p.dir b) := by omega
  unfold posePot readWeight eventIdx
  rw [hrow,hphase,hd,hx',hy']
  exact hh

def readSum (c : Certificate) : List Event→Int
  | []=>0
  | e::t=>readWeight c e+readSum c t

theorem add_mod_zero (m a b : Int) (ha : a%m=0) (hb : b%m=0) : (a+b)%m=0 := by
  rw [Int.add_emod,ha,hb]; simp

theorem path_law (c : Certificate) (hc : check c=true)
    (hs : 0<c.stride) (he : c.stride%2=0) (p : Pose) (hp : physical p)
    (w : List Bool) :
    (posePot c (geoWalk p w)-posePot c p-readSum c (geoEvents p w) -
      wx c*((geoWalk p w).x-p.x)-wy c*((geoWalk p w).y-p.y))%c.modulus=0 := by
  induction w generalizing p with
  | nil => simp [geoWalk,geoEvents,readSum]
  | cons b t ih =>
    have h0 := step_law c hc hs he p b hp
    have h1 := ih (geoStep p b) (physical_step p b hp)
    simp only [geoWalk,geoEvents,readSum]
    have h2 := add_mod_zero _ _ _ h0 h1
    simp only [Int.mul_sub] at h2 ⊢
    -- Only rearrangement of lifted displacements remains.
    have hEq :
      posePot c (geoWalk (geoStep p b) t)-posePot c p -
      (readWeight c ⟨p.x,p.y,b⟩+readSum c (geoEvents (geoStep p b) t)) -
      (wx c*(geoWalk (geoStep p b) t).x-wx c*p.x) -
      (wy c*(geoWalk (geoStep p b) t).y-wy c*p.y) =
      (posePot c (geoStep p b)-posePot c p-readWeight c ⟨p.x,p.y,b⟩ -
        (wx c*(geoStep p b).x-wx c*p.x)-(wy c*(geoStep p b).y-wy c*p.y)) +
      (posePot c (geoWalk (geoStep p b) t)-posePot c (geoStep p b) -
        readSum c (geoEvents (geoStep p b) t) -
        (wx c*(geoWalk (geoStep p b) t).x-wx c*(geoStep p b).x) -
        (wy c*(geoWalk (geoStep p b) t).y-wy c*(geoStep p b).y)) := by omega
    rw [hEq]
    exact h2


/-! ### Arbitrary-stride bulk aggregation -/
structure Wall where
  start : Pose
  word : List Bool

def validWall (c : Certificate) (l : Wall) : Prop :=
  l.start.dir=.N ∧ physical l.start ∧
  geoWalk l.start l.word = ⟨l.start.x-(c.stride:Int),l.start.y,.N⟩

/-- The quotient potential returns for a longitudinal stride. -/
theorem wall_law (c : Certificate) (hc : check c=true)
    (hs : 0<c.stride) (hes : c.stride%2=0) (l : Wall) (hl : validWall c l) :
    (-readSum c (geoEvents l.start l.word) + wx c*(c.stride:Int))%c.modulus=0 := by
  rcases hl with ⟨hd,hp,he⟩
  have hh := path_law c hc hs hes l.start hp l.word
  have hp0 : posePot c (geoWalk l.start l.word)=posePot c l.start := by
    rw [he]
    unfold posePot
    simp [hd]
    have hm :
      (l.start.x-(c.stride:Int)-l.start.y)%(c.stride:Int) =
      (l.start.x-l.start.y)%(c.stride:Int) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      have hq : l.start.x-(c.stride:Int)-l.start.y-(l.start.x-l.start.y)= -(c.stride:Int) := by omega
      rw [hq,Int.neg_emod]
      simp
    rw [hm]
  rw [hp0,he] at hh
  have hx : l.start.x-(c.stride:Int)-l.start.x = -(c.stride:Int) := by omega
  have hy : l.start.y-l.start.y=0 := by omega
  simp only [hx,hy,Int.mul_neg,Int.mul_zero,Int.sub_zero,Int.sub_neg] at hh
  simpa using hh

def eventsAll : List Wall → List Event
  | [] => []
  | l::t => geoEvents l.start l.word ++ eventsAll t

theorem readSum_append (c : Certificate) (u v : List Event) :
    readSum c (u++v)=readSum c u+readSum c v := by
  induction u with
  | nil => simp [readSum]
  | cons e t ih => simp [readSum,ih]; omega

theorem aggregate_law (c : Certificate) (hc : check c=true) (hs : 0<c.stride)
    (hes : c.stride%2=0) (ls : List Wall) (hw : ∀ l∈ls, validWall c l) :
    (-readSum c (eventsAll ls) + (ls.length:Int)*(wx c*(c.stride:Int)))%c.modulus=0 := by
  induction ls with
  | nil => simp [eventsAll,readSum]
  | cons l t ih =>
    have h0 := wall_law c hc hs hes l (hw l (by simp))
    have h1 := ih (fun x hx => hw x (by simp [hx]))
    have h2 := add_mod_zero _ _ _ h0 h1
    simp [eventsAll,readSum_append]
    have hEq :
      -(readSum c (geoEvents l.start l.word)+readSum c (eventsAll t))+
      ((t.length:Int)+1)*(wx c*(c.stride:Int)) =
      (-readSum c (geoEvents l.start l.word)+wx c*(c.stride:Int))+
      (-readSum c (eventsAll t)+(t.length:Int)*(wx c*(c.stride:Int))) := by
      rw [Int.add_mul]
      simp
      omega
    rw [hEq]
    exact h2

def rayReads (c : Certificate) : List Event→Nat→List Bool
  | [],_=>[]
  | e::t,i => if eventIdx c e=i then e.right::rayReads c t i else rayReads c t i

def charge (c : Certificate) (es : List Event) (i : Nat) := signedSum (rayReads c es i)

def dot : Nat→(Nat→Int)→(Nat→Int)→Int
  | 0,_,_=>0
  | n+1,w,q=>dot n w q+w n*q n

theorem dot_add (n : Nat) (w a b : Nat→Int) :
    dot n w (fun i=>a i+b i)=dot n w a+dot n w b := by
  induction n with
  | zero=>rfl
  | succ n ih => simp [dot,ih,Int.mul_add]; omega

theorem dot_unit (n : Nat) (w : Nat→Int) (i : Nat) (v : Int) :
    dot n w (fun j=>if j=i then v else 0) = if i<n then w i*v else 0 := by
  induction n with
  | zero=>have h : ¬i<0 := by omega
          simp [dot,h]
  | succ n ih =>
    simp [dot,ih]
    by_cases h : i<n
    · have hn : n≠i := by omega
      have hs : i<n+1 := by omega
      simp [h,hn,hs]
    · by_cases he : n=i
      · subst i; simp
      · have ht : ¬i<n+1 := by omega
        simp [h,he,ht]

theorem eventIdx_bound (c : Certificate) (hs : 0<c.stride) (e : Event) :
    eventIdx c e<2*c.stride := by
  unfold eventIdx idx
  have h0 : (e.y%2).toNat<2 :=
    (Int.toNat_lt (Int.emod_nonneg _ (by decide))).2 (Int.emod_lt_of_pos _ (by decide))
  have h1 : ((e.x-e.y)%(c.stride:Int)).toNat<c.stride :=
    (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))
  have he : (e.y%2).toNat=0 ∨ (e.y%2).toNat=1 := by omega
  rcases he with h|h <;> rw [h] <;> simp <;> omega

theorem charge_step (c : Certificate) (e : Event) (t : List Event) :
    charge c (e::t) = fun i => (if eventIdx c e=i then sign e.right else 0)+charge c t i := by
  funext i
  unfold charge
  by_cases hi : eventIdx c e=i <;> simp [rayReads,hi,signedSum]

theorem dot_zero (n : Nat) (w : Nat→Int) :
    dot n w (fun _=>0)=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [dot,ih]

theorem dot_charge (c : Certificate) (hs : 0<c.stride) (es : List Event) :
    readSum c es = dot (2*c.stride) (coeff c) (charge c es) := by
  induction es with
  | nil =>
    simp [readSum,charge,rayReads,signedSum]
    exact (dot_zero (2*c.stride) (coeff c)).symm
  | cons e t ih =>
    rw [charge_step]
    -- align the equality test in dot_unit
    have he : (fun i => if eventIdx c e=i then sign e.right else 0) =
        (fun i => if i=eventIdx c e then sign e.right else 0) := by
      funext i
      by_cases hi : i=eventIdx c e
      · simp [hi]
      · have hn : eventIdx c e≠i := Ne.symm hi
        simp [hi,hn]
    rw [dot_add]
    rw [he,dot_unit]
    simp [eventIdx_bound c hs e,readSum,readWeight,ih]

/-- The exact universal consequence of a checked certificate. It applies
to every number of layers and every word length at this stride. -/
theorem aggregate_charge_law (c : Certificate) (hc : check c=true)
    (hs : 0<c.stride) (hes : c.stride%2=0) (ls : List Wall)
    (hw : ∀ l∈ls, validWall c l) :
    (-dot (2*c.stride) (coeff c) (charge c (eventsAll ls)) +
      (ls.length:Int)*(wx c*(c.stride:Int)))%c.modulus=0 := by
  rw [← dot_charge c hs]
  exact aggregate_law c hc hs hes ls hw

/-- A longitudinal multiple of the certificate quotient. There is no
bound on the stride multiplier or on the length of the turn word. -/
def validMultipleWall (c : Certificate) (k : Int) (l : Wall) : Prop :=
  l.start.dir=.N ∧ physical l.start ∧
  geoWalk l.start l.word = ⟨l.start.x-k*(c.stride:Int),l.start.y,.N⟩

theorem multiple_wall_law (c : Certificate) (hc : check c=true)
    (hs : 0<c.stride) (hes : c.stride%2=0) (k : Int) (l : Wall)
    (hl : validMultipleWall c k l) :
    (-readSum c (geoEvents l.start l.word) + wx c*(k*(c.stride:Int)))%c.modulus=0 := by
  rcases hl with ⟨hd,hp,he⟩
  have hh := path_law c hc hs hes l.start hp l.word
  have hp0 : posePot c (geoWalk l.start l.word)=posePot c l.start := by
    rw [he]
    unfold posePot
    simp [hd]
    have hm :
      (l.start.x-k*(c.stride:Int)-l.start.y)%(c.stride:Int) =
      (l.start.x-l.start.y)%(c.stride:Int) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      have hq : l.start.x-k*(c.stride:Int)-l.start.y-(l.start.x-l.start.y)= -(k*(c.stride:Int)) := by omega
      rw [hq]
      apply Int.emod_eq_zero_of_dvd
      refine ⟨-k,?_⟩
      rw [Int.mul_neg,Int.mul_comm]
    rw [hm]
  rw [hp0,he] at hh
  have hx : l.start.x-k*(c.stride:Int)-l.start.x = -(k*(c.stride:Int)) := by omega
  have hy : l.start.y-l.start.y=0 := by omega
  simp only [hx,hy,Int.mul_neg,Int.mul_zero,Int.sub_zero,Int.sub_neg] at hh
  simpa using hh

/-- All fixed-stride laws are valid at all multiples of that stride,
using the coarsened read charges, including arbitrary wall counts. -/
theorem multiple_aggregate_charge_law (c : Certificate) (hc : check c=true)
    (hs : 0<c.stride) (hes : c.stride%2=0) (k : Int) (ls : List Wall)
    (hw : ∀ l∈ls, validMultipleWall c k l) :
    (-dot (2*c.stride) (coeff c) (charge c (eventsAll ls)) +
      (ls.length:Int)*(wx c*(k*(c.stride:Int))))%c.modulus=0 := by
  rw [← dot_charge c hs]
  induction ls with
  | nil => simp [eventsAll,readSum]
  | cons l t ih =>
    have h0 := multiple_wall_law c hc hs hes k l (hw l (by simp))
    have h1 := ih (fun x hx => hw x (by simp [hx]))
    have h2 := add_mod_zero _ _ _ h0 h1
    simp [eventsAll,readSum_append]
    have hEq :
      -(readSum c (geoEvents l.start l.word)+readSum c (eventsAll t))+
      ((t.length:Int)+1)*(wx c*(k*(c.stride:Int))) =
      (-readSum c (geoEvents l.start l.word)+wx c*(k*(c.stride:Int)))+
      (-readSum c (eventsAll t)+(t.length:Int)*(wx c*(k*(c.stride:Int)))) := by
      rw [Int.add_mul]
      simp
      omega
    rw [hEq]
    exact h2

#print axioms multiple_aggregate_charge_law

/-- A complete read history for each residue, with all geometric reads
used exactly once and the actual chronological sequence starting white. -/
def LegalStrip (c : Certificate) (ls : List Wall) (rays : Nat → List Bool) : Prop :=
  (∀ l∈ls, validWall c l) ∧
  ∀ i, i<2*c.stride → Alternates true (rays i) ∧
    ReadPermutation (rayReads c (eventsAll ls) i) (rays i)

theorem legal_charge_bounds (c : Certificate) (ls : List Wall)
    (rays : Nat → List Bool) (h : LegalStrip c ls rays)
    (i : Nat) (hi : i<2*c.stride) :
    0 ≤ charge c (eventsAll ls) i ∧ charge c (eventsAll ls) i ≤ 1 := by
  rcases h.2 i hi with ⟨ha,hp⟩
  have hb := alternates_sign_bound (rays i) true ha
  unfold charge
  rw [permutation_preserves_charge hp]
  exact hb

/-- Soundness for arbitrary lengths and arbitrary numbers of layers,
with binary residue charges obtained from the chronological histories. -/
theorem legal_strip_obstruction (c : Certificate) (hc : check c=true)
    (hs : 0<c.stride) (hes : c.stride%2=0) (ls : List Wall)
    (rays : Nat → List Bool) (h : LegalStrip c ls rays) :
    (∀ i, i<2*c.stride → 0 ≤ charge c (eventsAll ls) i ∧
      charge c (eventsAll ls) i ≤ 1) ∧
    (-dot (2*c.stride) (coeff c) (charge c (eventsAll ls)) +
      (ls.length:Int)*(wx c*(c.stride:Int)))%c.modulus=0 := by
  exact ⟨legal_charge_bounds c ls rays h, aggregate_charge_law c hc hs hes ls h.1⟩

#print axioms legal_strip_obstruction

#print axioms checked_local
#print axioms path_law
#print axioms aggregate_charge_law

end PhaseLaw
