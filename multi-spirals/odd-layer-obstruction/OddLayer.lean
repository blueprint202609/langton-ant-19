import Lean

namespace OddLayer

/-- Right / north / east are true; left / south / west are false. -/
def sign (b : Bool) : Int := if b then 1 else -1

def rowPotential (y : Int) : Int := if y % 2 = 0 then 0 else -1

/-- Coordinates, vertical heading, and signed reads by (row parity, diagonal parity).
    q00 = (even row, even x-y), q01 = (even row, odd x-y),
    q10 = (odd row, even x-y), q11 = (odd row, odd x-y). -/
structure WallState where
  x : Int
  y : Int
  north : Bool
  q00 : Int
  q01 : Int
  q10 : Int
  q11 : Int
  deriving Repr, DecidableEq

def origin : WallState := ⟨0, 0, true, 0, 0, 0, 0⟩

/-- One pair of ordinary 90 degree turns, first horizontal then vertical.
The phase labels are valid when x-y is even at entry. -/
def pairStep (s : WallState) (a b : Bool) : WallState :=
  let east := s.north == a
  let up := Bool.xor east b
  let dx := sign east
  let dy := sign up
  let e := s.y % 2 = 0
  ⟨s.x + dx, s.y + dy, up,
   s.q00 + (if e then sign a else 0),
   s.q01 + (if e then sign b else 0),
   s.q10 + (if e then 0 else sign a),
   s.q11 + (if e then 0 else sign b)⟩

def Inv (s : WallState) : Prop :=
  (s.q00 - s.q10 - s.x - s.y - (1 - sign s.north) - rowPotential s.y) % 4 = 0 ∧
  (s.q01 - s.q11 - s.x - s.y + rowPotential s.y) % 4 = 0 ∧
  (s.x - s.y) % 2 = 0

theorem origin_inv : Inv origin := by simp [Inv, origin, sign, rowPotential]

theorem pairStep_inv (s : WallState) (a b : Bool) (h : Inv s) :
    Inv (pairStep s a b) := by
  rcases s with ⟨x,y,n,q00,q01,q10,q11⟩
  unfold Inv at h ⊢
  rcases h with ⟨h0,h1,hp⟩
  cases n <;> cases a <;> cases b <;>
    by_cases hy : y % 2 = 0 <;>
    simp [pairStep, sign, rowPotential, hy] at h0 h1 hp ⊢ <;>
    split <;> omega

def runFrom : WallState → List (Bool × Bool) → WallState
  | s, [] => s
  | s, (a,b)::t => runFrom (pairStep s a b) t

def run (w : List (Bool × Bool)) := runFrom origin w

theorem runFrom_inv (w : List (Bool × Bool)) (s : WallState) (h : Inv s) :
    Inv (runFrom s w) := by
  induction w generalizing s with
  | nil => exact h
  | cons p _ ih => exact ih (pairStep s p.1 p.2) (pairStep_inv s p.1 p.2 h)

theorem run_inv (w : List (Bool × Bool)) : Inv (run w) :=
  runFrom_inv w origin origin_inv

/-- Joint row/diagonal parity conservation law for an arbitrary-length word,
    with restoring heading and even endpoint coordinates. -/
theorem even_displacement_charge (w : List (Bool × Bool))
    (hn : (run w).north = true) (hy : (run w).y % 2 = 0) :
    ((run w).q00 - (run w).q10 - (run w).x - (run w).y) % 4 = 0 ∧
    ((run w).q01 - (run w).q11 - (run w).x - (run w).y) % 4 = 0 := by
  have h := run_inv w
  unfold Inv at h
  simp [hn, hy, sign, rowPotential] at h
  exact ⟨h.1, h.2.1⟩

/-- No bound on word length and no assumption of locally consistent colours. -/
theorem strideTwo_charge (w : List (Bool × Bool))
    (hn : (run w).north = true) (hx : (run w).x = -2) (hy : (run w).y = 0) :
    ((run w).q00 - (run w).q10) % 4 = 2 ∧
    ((run w).q01 - (run w).q11) % 4 = 2 := by
  have h := even_displacement_charge w hn (by omega)
  rcases h with ⟨h0,h1⟩
  constructor <;> omega


/-- Four ray charges, with false = even and true = odd. -/
def charge (s : WallState) (a h : Bool) : Int :=
  match a,h with
  | false,false => s.q00
  | false,true => s.q01
  | true,false => s.q10
  | true,true => s.q11

structure Layer where
  turns : List (Bool × Bool)
  offsetX : Int
  offsetY : Int
  deriving Repr

def StrideTwo (l : Layer) : Prop :=
  (run l.turns).north = true ∧
  (run l.turns).x = -2 ∧ (run l.turns).y = 0

/-- Actual translation swaps the row and diagonal parity bits independently. -/
def rowShift (l : Layer) : Bool := decide (l.offsetY % 2 = 1)
def diagShift (l : Layer) : Bool := decide ((l.offsetX-l.offsetY) % 2 = 1)

def shiftedCharge (l : Layer) (a h : Bool) : Int :=
  charge (run l.turns) (Bool.xor a (rowShift l)) (Bool.xor h (diagShift l))

theorem shifted_charge (l : Layer) (hs : StrideTwo l) (h : Bool) :
    (shiftedCharge l false h - shiftedCharge l true h) % 4 = 2 := by
  rcases hs with ⟨hn,hx,hy⟩
  have hs := strideTwo_charge l.turns hn hx hy
  unfold shiftedCharge
  generalize hr : rowShift l = r
  generalize hd : diagShift l = d
  cases r <;> cases d <;> cases h <;> simp [charge, Bool.xor] at * <;> omega

def totalCharge (ls : List Layer) (a h : Bool) : Int :=
  match ls with
  | [] => 0
  | l::t => shiftedCharge l a h + totalCharge t a h

theorem total_mod_four (ls : List Layer) (h : Bool)
    (hs : ∀ l ∈ ls, StrideTwo l) :
    (totalCharge ls false h - totalCharge ls true h - 2 * (ls.length : Int)) % 4 = 0 := by
  induction ls with
  | nil => simp [totalCharge]
  | cons l t ih =>
    have hL := shifted_charge l (hs l (by simp)) h
    have hT := ih (fun x hx => hs x (by simp [hx]))
    simp [totalCharge]
    omega

/-- A finite ray read sequence is legal when it starts white and alternates.
The numerical condition below is implied by that property. -/
def LegalCharge (ls : List Layer) : Prop :=
  ∀ a h : Bool, 0 ≤ totalCharge ls a h ∧ totalCharge ls a h ≤ 1

/-- No odd number of stride-two layers can have a legal aggregate ray profile.
Offsets, words, lengths and number of layers are unrestricted. -/
theorem even_layers_of_charge (ls : List Layer)
    (hs : ∀ l ∈ ls, StrideTwo l) (hl : LegalCharge ls) :
    ls.length % 2 = 0 := by
  have hm := total_mod_four ls false hs
  have h0 := hl false false
  have h1 := hl true false
  omega

def Alternates : Bool → List Bool → Prop
  | _, [] => True
  | b, c::t => c = b ∧ Alternates (!b) t

def signedSum : List Bool → Int
  | [] => 0
  | b::t => sign b + signedSum t

theorem alternates_sign_bound (w : List Bool) (b : Bool) (h : Alternates b w) :
    if b then 0 ≤ signedSum w ∧ signedSum w ≤ 1
    else -1 ≤ signedSum w ∧ signedSum w ≤ 0 := by
  induction w generalizing b with
  | nil => cases b <;> decide
  | cons c t ih =>
    rcases h with ⟨he,ht⟩
    subst c
    have hh := ih (!b) ht
    cases b <;> simp [signedSum, sign] at hh ⊢ <;> omega

/-- All four actual chronological ray lists start white and alternate,
    and have exactly the aggregate charge from the translated wall words.
    This is the read-event model; no claim that all spirals have this model. -/
def LegalReads (ls : List Layer) (rays : Bool → Bool → List Bool) : Prop :=
  ∀ a h : Bool, Alternates true (rays a h) ∧
    signedSum (rays a h) = totalCharge ls a h

theorem even_layers_of_reads (ls : List Layer) (rays : Bool → Bool → List Bool)
    (hs : ∀ l ∈ ls, StrideTwo l) (hr : LegalReads ls rays) :
    ls.length % 2 = 0 := by
  apply even_layers_of_charge ls hs
  intro a h
  have hh := alternates_sign_bound (rays a h) true (hr a h).1
  simp at hh
  rw [(hr a h).2] at hh
  exact hh

theorem no_odd_strideTwo_strip (ls : List Layer) (rays : Bool → Bool → List Bool)
    (hs : ∀ l ∈ ls, StrideTwo l) (hr : LegalReads ls rays)
    (ho : ls.length % 2 = 1) : False := by
  have h := even_layers_of_reads ls rays hs hr
  omega


/-! ### Exact per-ray event accounting -/
structure Event where
  x : Int
  y : Int
  right : Bool
  deriving Repr

def pairEvents (s : WallState) (a b : Bool) : List Event :=
  [⟨s.x,s.y,a⟩, ⟨s.x + sign (s.north == a),s.y,b⟩]

def eventsFrom : WallState → List (Bool × Bool) → List Event
  | _, [] => []
  | s,(a,b)::t => pairEvents s a b ++ eventsFrom (pairStep s a b) t

def events (w : List (Bool × Bool)) := eventsFrom origin w

def rowBit (e : Event) : Bool := decide (e.y % 2 = 1)
def diagBit (e : Event) : Bool := decide ((e.x-e.y) % 2 = 1)

def rayReads : List Event → Bool → Bool → List Bool
  | [],_,_ => []
  | e::t,a,h =>
    if rowBit e = a ∧ diagBit e = h then e.right :: rayReads t a h
    else rayReads t a h

theorem rayReads_append (u v : List Event) (a h : Bool) :
    rayReads (u++v) a h = rayReads u a h ++ rayReads v a h := by
  induction u with
  | nil => rfl
  | cons e t ih => simp [rayReads, ih]; split <;> rfl

theorem signedSum_append (u v : List Bool) :
    signedSum (u++v) = signedSum u + signedSum v := by
  induction u with
  | nil => simp [signedSum]
  | cons c t ih => simp [signedSum, ih]; omega

theorem pair_charge_events (s : WallState) (a b r h : Bool)
    (hp : (s.x-s.y) % 2 = 0) :
    charge (pairStep s a b) r h =
      charge s r h + signedSum (rayReads (pairEvents s a b) r h) := by
  rcases s with ⟨x,y,n,q00,q01,q10,q11⟩
  simp at hp
  have hp1 : (x+1-y)%2=1 := by omega
  have hm1 : (x+(-1)-y)%2=1 := by omega
  have hy1 : y%2=1 ↔ ¬ y%2=0 := by omega
  cases n <;> cases a <;> cases r <;> cases h <;>
    by_cases hy : y%2=0 <;>
    simp [pairStep, charge, pairEvents, rayReads, rowBit, diagBit, signedSum,
      sign, hy, hy1, hp, hp1, hm1] <;> omega

theorem runFrom_charge_events (w : List (Bool × Bool)) (s : WallState)
    (a h : Bool) (hs : Inv s) :
    charge (runFrom s w) a h =
      charge s a h + signedSum (rayReads (eventsFrom s w) a h) := by
  induction w generalizing s with
  | nil => simp [runFrom, eventsFrom, rayReads, signedSum]
  | cons p t ih =>
    rcases p with ⟨u,v⟩
    have hp := pair_charge_events s u v a h hs.2.2
    have ht := ih (pairStep s u v) (pairStep_inv s u v hs)
    simp [runFrom, eventsFrom, rayReads_append, signedSum_append]
    omega

theorem run_charge_events (w : List (Bool × Bool)) (a h : Bool) :
    charge (run w) a h = signedSum (rayReads (events w) a h) := by
  have hh := runFrom_charge_events w origin a h origin_inv
  cases a <;> cases h <;> simpa [run, events, charge, origin] using hh

def translate (l : Layer) (e : Event) : Event :=
  ⟨e.x+l.offsetX,e.y+l.offsetY,e.right⟩

theorem bit_add (x y : Int) :
    decide ((x+y)%2=1) = Bool.xor (decide (x%2=1)) (decide (y%2=1)) := by
  by_cases hx : x%2=1 <;> by_cases hy : y%2=1 <;>
    simp [hx,hy,Bool.xor] <;> omega

theorem translated_row (l : Layer) (e : Event) :
    rowBit (translate l e) = Bool.xor (rowBit e) (rowShift l) := by
  exact bit_add e.y l.offsetY

theorem translated_diag (l : Layer) (e : Event) :
    diagBit (translate l e) = Bool.xor (diagBit e) (diagShift l) := by
  unfold diagBit translate diagShift
  have he : e.x + l.offsetX - (e.y + l.offsetY) =
    (e.x-e.y)+(l.offsetX-l.offsetY) := by omega
  rw [he]
  exact bit_add (e.x-e.y) (l.offsetX-l.offsetY)

theorem xor_eq_iff (x y z : Bool) :
    Bool.xor x y = z ↔ x = Bool.xor z y := by
  cases x <;> cases y <;> cases z <;> decide

theorem translated_reads (l : Layer) (es : List Event) (a h : Bool) :
    rayReads (es.map (translate l)) a h =
      rayReads es (Bool.xor a (rowShift l)) (Bool.xor h (diagShift l)) := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [List.map, rayReads, translated_row, translated_diag, xor_eq_iff, ih]
    rfl

def layerReads (l : Layer) (a h : Bool) : List Bool :=
  rayReads ((events l.turns).map (translate l)) a h

theorem shifted_charge_reads (l : Layer) (a h : Bool) :
    shiftedCharge l a h = signedSum (layerReads l a h) := by
  unfold shiftedCharge layerReads
  rw [translated_reads, run_charge_events]

def allReads (ls : List Layer) (a h : Bool) : List Bool :=
  match ls with
  | [] => []
  | l::t => layerReads l a h ++ allReads t a h

theorem total_charge_reads (ls : List Layer) (a h : Bool) :
    totalCharge ls a h = signedSum (allReads ls a h) := by
  induction ls with
  | nil => rfl
  | cons l t ih =>
    simp [totalCharge, allReads, shifted_charge_reads, signedSum_append, ih]

/-- A genuine finite permutation: adjacent swaps generate arbitrary reorderings.
This core-only definition avoids a dependency on Mathlib. -/
inductive ReadPermutation : List Bool → List Bool → Prop where
  | nil : ReadPermutation [] []
  | cons (b : Bool) {u v} : ReadPermutation u v → ReadPermutation (b::u) (b::v)
  | swap (b c : Bool) (t : List Bool) : ReadPermutation (b::c::t) (c::b::t)
  | trans {u v w} : ReadPermutation u v → ReadPermutation v w → ReadPermutation u w

theorem permutation_preserves_charge {u v : List Bool} (h : ReadPermutation u v) :
    signedSum u = signedSum v := by
  induction h with
  | nil => rfl
  | cons b _ ih => simp [signedSum, ih]
  | swap b c t => simp [signedSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- A ray history consists of precisely the translated read events, in some
    order, and is initially white and alternating. We even allow any permutation,
    not just the actual geometric chronological order (a stronger obstruction). -/
def LegalStrip (ls : List Layer) (rays : Bool → Bool → List Bool) : Prop :=
  ∀ a h, Alternates true (rays a h) ∧
    ReadPermutation (allReads ls a h) (rays a h)

/-- Main geometric read-event theorem: no odd number of arbitrary stride-two
    words, with arbitrary integer offsets, can satisfy even this relaxation of
    the ordered strip model. -/
theorem no_odd_strideTwo_geometric_strip (ls : List Layer)
    (rays : Bool → Bool → List Bool) (hs : ∀ l ∈ ls, StrideTwo l)
    (hr : LegalStrip ls rays) (ho : ls.length % 2 = 1) : False := by
  apply no_odd_strideTwo_strip ls rays hs _ ho
  intro a h
  have hh := permutation_preserves_charge (hr a h).2
  exact ⟨(hr a h).1, hh.symm.trans (total_charge_reads ls a h).symm⟩


/-! ### Why these four ray classes are the bulk lattice classes -/

/-- For longitudinal generator (-2,0) and group generator (-2,2),
    equality of the two parity labels is exactly equality of lattice cosets. -/
theorem bulk_coset_iff (x y X Y : Int) :
    (y%2=Y%2 ∧ (x-y)%2=(X-Y)%2) ↔
    ∃ m n : Int, X=x-2*m-2*n ∧ Y=y+2*n := by
  constructor
  · intro h
    refine ⟨(x-X)/2 - (Y-y)/2, (Y-y)/2, ?_, ?_⟩ <;> omega
  · rintro ⟨m,n,hx,hy⟩
    constructor <;> omega

theorem bulk_copy_unique (x y X Y m n m' n' : Int)
    (hx : X=x-2*m-2*n) (hy : Y=y+2*n)
    (hx' : X=x-2*m'-2*n') (hy' : Y=y+2*n') :
    m=m' ∧ n=n' := by omega

/-! ### Connection to ordinary, unpaired compass turn words -/
inductive Dir where
  | N | E | S | W
  deriving Repr, DecidableEq

def turnDir : Dir → Bool → Dir
  | .N,true => .E | .N,false => .W
  | .E,true => .S | .E,false => .N
  | .S,true => .W | .S,false => .E
  | .W,true => .N | .W,false => .S

def vertical : Dir → Bool
  | .N | .S => true
  | .E | .W => false

structure Pose where
  x : Int
  y : Int
  dir : Dir
  deriving Repr, DecidableEq

def geoStep (p : Pose) (right : Bool) : Pose :=
  let d := turnDir p.dir right
  match d with
  | .N => ⟨p.x,p.y+1,d⟩
  | .E => ⟨p.x+1,p.y,d⟩
  | .S => ⟨p.x,p.y-1,d⟩
  | .W => ⟨p.x-1,p.y,d⟩

def geoWalk : Pose → List Bool → Pose
  | p,[] => p
  | p,b::t => geoWalk (geoStep p b) t

def geoEvents : Pose → List Bool → List Event
  | _,[] => []
  | p,b::t => ⟨p.x,p.y,b⟩ :: geoEvents (geoStep p b) t

def toPose (s : WallState) : Pose := ⟨s.x,s.y,if s.north then .N else .S⟩
def geoOrigin : Pose := ⟨0,0,.N⟩

def flatten : List (Bool × Bool) → List Bool
  | [] => []
  | (a,b)::t => a::b::flatten t

def pairify : List Bool → List (Bool × Bool)
  | [] => []
  | [_] => []
  | a::b::t => (a,b)::pairify t

theorem pair_pose (s : WallState) (a b : Bool) :
    toPose (pairStep s a b) = geoStep (geoStep (toPose s) a) b := by
  rcases s with ⟨x,y,n,q00,q01,q10,q11⟩
  cases n <;> cases a <;> cases b <;>
    simp [toPose, pairStep, geoStep, turnDir, sign, Bool.xor] <;> omega

theorem walk_pose (w : List (Bool × Bool)) (s : WallState) :
    toPose (runFrom s w) = geoWalk (toPose s) (flatten w) := by
  induction w generalizing s with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    simp only [runFrom, flatten, geoWalk]
    rw [ih, pair_pose]

theorem pair_geo_events (s : WallState) (a b : Bool) :
    pairEvents s a b = [⟨(toPose s).x,(toPose s).y,a⟩,
      ⟨(geoStep (toPose s) a).x,(geoStep (toPose s) a).y,b⟩] := by
  rcases s with ⟨x,y,n,q00,q01,q10,q11⟩
  cases n <;> cases a <;> simp [pairEvents,toPose,geoStep,turnDir,sign] <;> omega

theorem walk_events (w : List (Bool × Bool)) (s : WallState) :
    eventsFrom s w = geoEvents (toPose s) (flatten w) := by
  induction w generalizing s with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    simp only [eventsFrom, flatten, geoEvents, ih, pair_pose, pair_geo_events]
    rfl

def headingAfter : Dir → List Bool → Dir
  | d,[] => d
  | d,b::t => headingAfter (turnDir d b) t

theorem geo_heading (w : List Bool) (p : Pose) :
    (geoWalk p w).dir = headingAfter p.dir w := by
  induction w generalizing p with
  | nil => rfl
  | cons b t ih =>
    simp only [geoWalk, headingAfter, ih]
    rcases p with ⟨x,y,d⟩
    cases d <;> cases b <;> rfl

theorem axis_two_turns (d : Dir) (a b : Bool) :
    vertical (turnDir (turnDir d a) b) = vertical d := by
  cases d <;> cases a <;> cases b <;> decide

/-- Restoring the heading in particular restores the axis; hence no word
    has been excluded by representing the turns in pairs. -/
theorem flatten_pairify (w : List Bool) (d : Dir)
    (h : vertical (headingAfter d w) = vertical d) :
    flatten (pairify w) = w := by
  cases w with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil =>
      cases d <;> cases a <;> simp [headingAfter,turnDir,vertical] at h
    | cons b t =>
      have h' : vertical (headingAfter (turnDir (turnDir d a) b) t) =
          vertical (turnDir (turnDir d a) b) := by
        rw [axis_two_turns]
        exact h
      have ht := flatten_pairify t (turnDir (turnDir d a) b) h'
      simp [pairify,flatten,ht]
termination_by w.length

structure RawLayer where
  turns : List Bool
  offsetX : Int
  offsetY : Int

def rawEndpoint (l : RawLayer) := geoWalk geoOrigin l.turns

def RawStrideTwo (l : RawLayer) : Prop :=
  rawEndpoint l = ⟨-2,0,.N⟩

def convert (l : RawLayer) : Layer :=
  ⟨pairify l.turns,l.offsetX,l.offsetY⟩

theorem raw_pairs (l : RawLayer) (h : RawStrideTwo l) :
    flatten (pairify l.turns) = l.turns := by
  apply flatten_pairify l.turns .N
  have hh := geo_heading l.turns geoOrigin
  unfold RawStrideTwo rawEndpoint at h
  rw [h] at hh
  simp [geoOrigin] at hh
  rw [← hh]

theorem raw_stride (l : RawLayer) (h : RawStrideTwo l) : StrideTwo (convert l) := by
  have hp := walk_pose (pairify l.turns) origin
  rw [raw_pairs l h] at hp
  change toPose (run (pairify l.turns)) = rawEndpoint l at hp
  rw [h] at hp
  unfold StrideTwo convert
  simp only [toPose, Pose.mk.injEq] at hp
  rcases hp with ⟨hx,hy,hd⟩
  have hn : (run (pairify l.turns)).north = true := by
    cases he : (run (pairify l.turns)).north <;> simp [he] at hd ⊢
  exact ⟨hn,hx,hy⟩

def rawLayerReads (l : RawLayer) (a h : Bool) : List Bool :=
  rayReads ((geoEvents geoOrigin l.turns).map (translate (convert l))) a h

theorem raw_layer_reads (l : RawLayer) (hs : RawStrideTwo l) (a h : Bool) :
    layerReads (convert l) a h = rawLayerReads l a h := by
  have he := walk_events (pairify l.turns) origin
  rw [raw_pairs l hs] at he
  unfold layerReads rawLayerReads events convert
  change rayReads ((eventsFrom origin (pairify l.turns)).map (translate (convert l))) a h =
    rayReads ((geoEvents geoOrigin l.turns).map (translate (convert l))) a h
  rw [he]
  rfl

def rawAllReads (ls : List RawLayer) (a h : Bool) : List Bool :=
  match ls with
  | [] => []
  | l::t => rawLayerReads l a h ++ rawAllReads t a h

theorem raw_all_reads (ls : List RawLayer) (a h : Bool)
    (hs : ∀ l ∈ ls, RawStrideTwo l) :
    allReads (ls.map convert) a h = rawAllReads ls a h := by
  induction ls with
  | nil => rfl
  | cons l t ih =>
    simp only [List.map, allReads, rawAllReads]
    rw [raw_layer_reads l (hs l (by simp)), ih (fun x hx => hs x (by simp [hx]))]

/-- Final theorem on ordinary turn words, not a restricted word datatype. -/
theorem no_odd_strideTwo_raw_strip (ls : List RawLayer)
    (rays : Bool → Bool → List Bool)
    (hs : ∀ l ∈ ls, RawStrideTwo l)
    (hr : ∀ a h, Alternates true (rays a h) ∧
      ReadPermutation (rawAllReads ls a h) (rays a h))
    (ho : ls.length % 2 = 1) : False := by
  have hl : ∀ l ∈ ls.map convert, StrideTwo l := by
    intro l hm
    have he := List.mem_map.mp hm
    rcases he with ⟨raw,hm',he⟩
    rw [← he]
    exact raw_stride raw (hs raw hm')
  have hlegal : LegalStrip (ls.map convert) rays := by
    intro a h
    rw [raw_all_reads ls a h hs]
    exact hr a h
  apply no_odd_strideTwo_geometric_strip (ls.map convert) rays hl hlegal
  simpa using ho


/-! ### Mixed-displacement refinement (same four-ray accounting) -/
def RestoringEven (l : Layer) : Prop :=
  (run l.turns).north = true ∧ (run l.turns).y % 2 = 0

def displacementClass (l : Layer) : Int := (run l.turns).x + (run l.turns).y

theorem displacement_even (l : Layer) (h : RestoringEven l) :
    displacementClass l % 2 = 0 := by
  have hp := (run_inv l.turns).2.2
  unfold displacementClass
  rcases h with ⟨_,hy⟩
  omega

theorem shifted_general_charge (l : Layer) (hs : RestoringEven l) (h : Bool) :
    (shiftedCharge l false h - shiftedCharge l true h - displacementClass l) % 4 = 0 := by
  have he := displacement_even l hs
  have hc := even_displacement_charge l.turns hs.1 hs.2
  unfold shiftedCharge displacementClass
  unfold displacementClass at he
  generalize hr : rowShift l = r
  generalize hd : diagShift l = d
  cases r <;> cases d <;> cases h <;> simp [charge, Bool.xor] at * <;> omega

def totalDisplacement : List Layer → Int
  | [] => 0
  | l::t => displacementClass l + totalDisplacement t

def classTwoCount : List Layer → Nat
  | [] => 0
  | l::t => (if displacementClass l % 4 = 2 then 1 else 0) + classTwoCount t

theorem total_general_mod (ls : List Layer) (h : Bool)
    (hs : ∀ l ∈ ls, RestoringEven l) :
    (totalCharge ls false h - totalCharge ls true h - totalDisplacement ls) % 4 = 0 := by
  induction ls with
  | nil => simp [totalCharge, totalDisplacement]
  | cons l t ih =>
    have hL := shifted_general_charge l (hs l (by simp)) h
    have hT := ih (fun x hx => hs x (by simp [hx]))
    simp [totalCharge, totalDisplacement]
    omega

theorem total_class_mod (ls : List Layer) (hs : ∀ l ∈ ls, RestoringEven l) :
    (totalDisplacement ls - 2 * (classTwoCount ls : Int)) % 4 = 0 := by
  induction ls with
  | nil => simp [totalDisplacement, classTwoCount]
  | cons l t ih =>
    have he := displacement_even l (hs l (by simp))
    have ht := ih (fun x hx => hs x (by simp [hx]))
    by_cases h : displacementClass l % 4 = 2 <;>
      simp [totalDisplacement, classTwoCount, h] <;> omega

/-- In a four-ray bulk model, even the class-2 layers of a heterogeneous
    collection must occur in an even number. This is not a claim that walls
    of different physical strides automatically share that bulk lattice. -/
theorem even_classTwo_layers (ls : List Layer) (hs : ∀ l ∈ ls, RestoringEven l)
    (hl : LegalCharge ls) : classTwoCount ls % 2 = 0 := by
  have hm := total_general_mod ls false hs
  have hc := total_class_mod ls hs
  have h0 := hl false false
  have h1 := hl true false
  omega

#print axioms pairStep_inv
#print axioms strideTwo_charge
#print axioms even_layers_of_charge
#print axioms no_odd_strideTwo_strip
#print axioms no_odd_strideTwo_geometric_strip
#print axioms bulk_coset_iff
#print axioms bulk_copy_unique
#print axioms no_odd_strideTwo_raw_strip
#print axioms even_classTwo_layers

end OddLayer
