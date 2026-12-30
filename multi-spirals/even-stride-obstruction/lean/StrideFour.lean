import OddLayer
namespace StrideFour
open OddLayer
def dcode : Dir → Int
  | .N => 0 | .E => 1 | .S => 2 | .W => 3

def dx : Dir → Int
  | .E => 1 | .W => -1 | _ => 0

def dy : Dir → Int
  | .N => 1 | .S => -1 | _ => 0

def nth : List Int → Nat → Int
  | [],_ => 0
  | x::_,0 => x
  | _::t,n+1 => nth t n

def weights : Nat → List Int
  | 0 => [-1,0,-1,0,1,0,1,0,0,0]
  | 1 => [0,-1,0,-1,0,1,0,1,0,0]
  | 2 => [-1,0,-1,0,0,1,0,1,-1,0]
  | 3 => [-1,-1,1,1,-1,1,1,-1,-1,0]
  | _ => []

def potentials : Nat → List Int
  | 0 => [0,0,2,0,0,3,0,3,2,0,0,0,0,1,0,1,3,0,1,0,0,0,0,0,1,0,3,0,0,2,0,2]
  | 1 => [0,0,0,0,0,0,0,2,2,0,2,0,0,2,0,0,1,0,1,0,0,1,0,3,3,0,3,0,0,3,0,1]
  | 2 => [0,0,2,0,0,2,0,2,0,0,2,0,0,2,0,2,2,0,2,0,0,1,0,3,2,0,2,0,0,1,0,3]
  | 3 => [0,0,2,0,0,2,0,0,0,0,2,0,0,0,0,2,3,0,1,0,0,1,0,3,3,0,1,0,0,3,0,1]
  | _ => []

def coeff (k : Nat) (i : Nat) : Int := nth (weights k) i
def xCoeff (k : Nat) : Int := coeff k 8
def yCoeff (k : Nat) : Int := coeff k 9

def potential (k : Nat) (a h : Int) (d : Dir) : Int :=
  nth (potentials k) (16*a.toNat+4*h.toNat+(dcode d).toNat)

def phaseIndex (a h : Int) : Nat := 4*a.toNat+h.toNat

def PhaseOK (a h : Int) (d : Dir) : Prop :=
  0 ≤ a ∧ a < 2 ∧ 0 ≤ h ∧ h < 4 ∧ (h+dcode d)%2 = 0

/-- 16 states, two directed turns per state, s=4 quotient. The weights
are not assumed conservation laws: the finite verification below proves
the local potential identity for each of the four weights. -/
theorem phase_step_law (k : Nat) (hk : k<4) (a h : Int) (d : Dir) (b : Bool)
    (ok : PhaseOK a h d) :
    let e := turnDir d b
    (potential k ((a+dy e)%2) ((h+dx e-dy e)%4) e -
     potential k a h d - coeff k (phaseIndex a h)*sign b -
     xCoeff k*dx e - yCoeff k*dy e) %4=0 := by
  rcases ok with ⟨ha0,ha1,hh0,hh1,hp⟩
  have hka : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  have hra : a=0 ∨ a=1 := by omega
  have hha : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases hka with rfl|rfl|rfl|rfl <;>
    rcases hra with rfl|rfl <;> rcases hha with rfl|rfl|rfl|rfl <;>
    cases d <;> cases b <;>
    first | contradiction | (simp [dcode] at hp; contradiction) | decide

def row4 (p : Pose) : Int := p.y%2
def diag4 (p : Pose) : Int := (p.x-p.y)%4

def potPose (k : Nat) (p : Pose) := potential k (row4 p) (diag4 p) p.dir

def physical (p : Pose) : Prop := (p.x-p.y+dcode p.dir)%2=0

theorem physical_step (p : Pose) (b : Bool) (hp : physical p) :
    physical (geoStep p b) := by
  rcases p with ⟨x,y,d⟩
  cases d <;> cases b <;> simp [physical, geoStep,turnDir,dcode] at * <;> omega

theorem actual_phase_step (p : Pose) (b : Bool) :
    row4 (geoStep p b) = (row4 p+dy (turnDir p.dir b))%2 ∧
    diag4 (geoStep p b) = (diag4 p+dx (turnDir p.dir b)-dy (turnDir p.dir b))%4 ∧
    (geoStep p b).dir=turnDir p.dir b ∧
    (geoStep p b).x-p.x=dx (turnDir p.dir b) ∧
    (geoStep p b).y-p.y=dy (turnDir p.dir b) := by
  rcases p with ⟨x,y,d⟩
  cases d <;> cases b <;> simp [row4,diag4,geoStep,turnDir,dx,dy] <;> omega

def eventIndex (e : Event) : Nat := phaseIndex (e.y%2) ((e.x-e.y)%4)
def weightedRead (k : Nat) (e : Event) : Int := coeff k (eventIndex e)*sign e.right

theorem pose_step_law (k : Nat) (hk : k<4) (p : Pose) (b : Bool)
    (hp : physical p) :
    (potPose k (geoStep p b) - potPose k p - weightedRead k ⟨p.x,p.y,b⟩ -
      xCoeff k*((geoStep p b).x-p.x) -
      yCoeff k*((geoStep p b).y-p.y))%4=0 := by
  have hOK : PhaseOK (row4 p) (diag4 p) p.dir := by
    unfold PhaseOK row4 diag4
    unfold physical at hp
    omega
  have h := phase_step_law k hk (row4 p) (diag4 p) p.dir b hOK
  rcases actual_phase_step p b with ⟨h1,h2,h3,h4,h5⟩
  unfold potPose weightedRead eventIndex row4 diag4 at *
  rw [h1,h2,h3,h4,h5]
  exact h

def weightedSum (k : Nat) : List Event → Int
  | [] => 0
  | e::t => weightedRead k e + weightedSum k t

theorem walk_law (k : Nat) (hk : k<4) (w : List Bool) (p : Pose)
    (hp : physical p) :
    (potPose k (geoWalk p w) - potPose k p - weightedSum k (geoEvents p w) -
      xCoeff k*((geoWalk p w).x-p.x) -
      yCoeff k*((geoWalk p w).y-p.y))%4=0 := by
  induction w generalizing p with
  | nil => simp [geoWalk,geoEvents,weightedSum]
  | cons b t ih =>
    have h0 := pose_step_law k hk p b hp
    have h1 := ih (geoStep p b) (physical_step p b hp)
    simp only [geoWalk,geoEvents,weightedSum]
    -- coefficients are constants after selecting the index
    have he : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases he with rfl|rfl|rfl|rfl <;> simp [xCoeff,yCoeff,coeff,weights,nth] at * <;> omega


/-! ### Aggregate charge laws for all stride-four layers -/
structure Wall4 where
  start : Pose
  word : List Bool

def ValidWall4 (l : Wall4) : Prop :=
  l.start.dir = .N ∧ physical l.start ∧
  geoWalk l.start l.word = ⟨l.start.x-4,l.start.y,.N⟩

def wallEvents (l : Wall4) : List Event := geoEvents l.start l.word

theorem wall_weight_zero (k : Nat) (hk : k<4) (l : Wall4) (hl : ValidWall4 l) :
    weightedSum k (wallEvents l) %4=0 := by
  rcases hl with ⟨hd,hp,he⟩
  have hlaw := walk_law k hk l.word l.start hp
  have hpot : potPose k (geoWalk l.start l.word) = potPose k l.start := by
    rw [he]
    unfold potPose row4 diag4
    simp [hd]
    congr 1
    omega
  rw [hpot,he] at hlaw
  unfold wallEvents
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [xCoeff,yCoeff,coeff,weights,nth] at hlaw <;> omega

theorem weightedSum_append (k : Nat) (u v : List Event) :
    weightedSum k (u++v) = weightedSum k u + weightedSum k v := by
  induction u with
  | nil => simp [weightedSum]
  | cons e t ih => simp [weightedSum,ih]; omega

def allEvents : List Wall4 → List Event
  | [] => []
  | l::t => wallEvents l ++ allEvents t

theorem total_weight_zero (k : Nat) (hk : k<4) (ls : List Wall4)
    (hs : ∀ l ∈ ls, ValidWall4 l) :
    weightedSum k (allEvents ls)%4=0 := by
  induction ls with
  | nil => rfl
  | cons l t ih =>
    have h0 := wall_weight_zero k hk l (hs l (by simp))
    have h1 := ih (fun x hx => hs x (by simp [hx]))
    simp [allEvents,weightedSum_append]
    omega

def rayReads4 : List Event → Nat → List Bool
  | [],_ => []
  | e::t,i => if eventIndex e=i then e.right::rayReads4 t i else rayReads4 t i

def chargeAt (es : List Event) (i : Nat) : Int := signedSum (rayReads4 es i)

def dot8 (k : Nat) (q : Nat→Int) : Int :=
    coeff k 0*q 0 + coeff k 1*q 1 + coeff k 2*q 2 + coeff k 3*q 3 +
    coeff k 4*q 4 + coeff k 5*q 5 + coeff k 6*q 6 + coeff k 7*q 7

theorem eventIndex_lt (e : Event) : eventIndex e < 8 := by
  unfold eventIndex phaseIndex
  have h0 : (e.y % 2).toNat < 2 :=
    (Int.toNat_lt (Int.emod_nonneg _ (by decide))).2 (Int.emod_lt_of_pos _ (by decide))
  have h1 : ((e.x-e.y)%4).toNat < 4 :=
    (Int.toNat_lt (Int.emod_nonneg _ (by decide))).2 (Int.emod_lt_of_pos _ (by decide))
  omega

theorem weighted_eq_dot (k : Nat) (hk : k<4) (es : List Event) :
    weightedSum k es = dot8 k (chargeAt es) := by
  induction es with
  | nil =>
    simp [weightedSum,dot8,chargeAt,rayReads4,signedSum]
  | cons e t ih =>
    have hh := eventIndex_lt e
    have hi : eventIndex e=0 ∨ eventIndex e=1 ∨ eventIndex e=2 ∨ eventIndex e=3 ∨
      eventIndex e=4 ∨ eventIndex e=5 ∨ eventIndex e=6 ∨ eventIndex e=7 := by omega
    have kk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases kk with rfl|rfl|rfl|rfl <;>
      rcases hi with h0|h0|h0|h0|h0|h0|h0|h0 <;>
      simp [weightedSum,dot8,chargeAt,rayReads4,signedSum,weightedRead,coeff,weights,nth,h0] at ih ⊢ <;> omega

/-- Any legal chronology of the complete read multiset, not just geometric
sorting. All words have the same physical parity. -/
def LegalStrip4 (ls : List Wall4) (rays : Nat→List Bool) : Prop :=
    ∀ i<8, Alternates true (rays i) ∧ ReadPermutation (rayReads4 (allEvents ls) i) (rays i)

theorem legal_charge4_bounds (ls : List Wall4) (rays : Nat→List Bool)
    (hl : LegalStrip4 ls rays) (i : Nat) (hi : i<8) :
    0 ≤ chargeAt (allEvents ls) i ∧ chargeAt (allEvents ls) i ≤ 1 := by
  have hp := hl i hi
  have he := permutation_preserves_charge hp.2
  have hh := alternates_sign_bound (rays i) true hp.1
  simp at hh
  unfold chargeAt
  rw [he]
  exact hh

/-- Necessary four independent mod-four laws of all legal stripe-four
collections, with no bound on word length or number of layers. -/
theorem aggregate_four_laws (ls : List Wall4)
    (hs : ∀ l ∈ ls, ValidWall4 l) (k : Nat) (hk : k<4) :
    dot8 k (chargeAt (allEvents ls))%4=0 := by
  rw [← weighted_eq_dot k hk]
  exact total_weight_zero k hk ls hs

def profile8 (ls : List Wall4) : List Int :=
  let q := chargeAt (allEvents ls)
  [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7]

def bitLists : Nat→List (List Int)
  | 0 => [[]]
  | n+1 => (bitLists n).map (0::·) ++ (bitLists n).map (1::·)

def profileCheck (q : List Int) : Bool :=
  decide (dot8 0 (nth q)%4=0 ∧ dot8 1 (nth q)%4=0 ∧
    dot8 2 (nth q)%4=0 ∧ dot8 3 (nth q)%4=0)

def allowedProfiles : List (List Int) :=
  [[0,0,0,0,0,0,0,0],
   [0,0,1,1,0,1,1,0],
   [0,0,1,1,1,0,0,1],
   [0,1,1,0,0,0,1,1],
   [0,1,1,0,1,1,0,0],
   [1,0,0,1,0,0,1,1],
   [1,0,0,1,1,1,0,0],
   [1,1,0,0,0,1,1,0],
   [1,1,0,0,1,0,0,1],
   [1,1,1,1,1,1,1,1]]

theorem profile_census : (bitLists 8).filter profileCheck = allowedProfiles := by decide

theorem mem_bitLists (q : List Int) (h : ∀ x ∈ q, x=0 ∨ x=1) :
    q ∈ bitLists q.length := by
  induction q with
  | nil => simp [bitLists]
  | cons a t ih =>
    have ht := ih (fun x hx => h x (by simp [hx]))
    rcases h a (by simp) with rfl|rfl <;> simp [bitLists,ht]

theorem legal_profile10 (ls : List Wall4) (rays : Nat→List Bool)
    (hs : ∀ l ∈ ls, ValidWall4 l) (hl : LegalStrip4 ls rays) :
    profile8 ls ∈ allowedProfiles := by
  have hq : ∀ i<8, chargeAt (allEvents ls) i = 0 ∨ chargeAt (allEvents ls) i = 1 := by
    intro i hi
    have h := legal_charge4_bounds ls rays hl i hi
    omega
  have hb : profile8 ls ∈ bitLists (profile8 ls).length := by
    apply mem_bitLists
    intro x hx
    simp [profile8] at hx
    rcases hx with hx|hx|hx|hx|hx|hx|hx|hx <;>
      rw [hx] <;> apply hq <;> decide
  have h0 := aggregate_four_laws ls hs 0 (by decide)
  have h1 := aggregate_four_laws ls hs 1 (by decide)
  have h2 := aggregate_four_laws ls hs 2 (by decide)
  have h3 := aggregate_four_laws ls hs 3 (by decide)
  have hc : profileCheck (profile8 ls) = true := by
    simp [profileCheck,profile8,dot8,nth]
    exact ⟨h0,h1,h2,h3⟩
  rw [← profile_census]
  simp only [List.mem_filter]
  exact ⟨by simpa [profile8] using hb,hc⟩

#print axioms phase_step_law
#print axioms walk_law
#print axioms aggregate_four_laws
#print axioms profile_census
#print axioms legal_profile10

end StrideFour
