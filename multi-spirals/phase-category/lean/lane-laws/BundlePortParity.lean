import Init
namespace BundlePortParity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bx (a b : Bool) : Bool := a != b
def ok (x y h : Bool) : Prop := bx x y = h
def nxt (x y h : Bool) : Bool × Bool × Bool :=
  if h then (x, !y, false) else (!x, y, true)
def potA (x y : Bool) : Bool := x && !y
def potB (x : Bool) : Bool := x
def readA (y : Bool) : Bool := !y
def readB (x y : Bool) : Bool := !(bx x y)
-- h is orientation parity: false=N/S, true=E/W.
-- A step first turns, then moves in the new axis.
theorem step_preserves (x y h : Bool) :
    ok x y h → let q := nxt x y h; ok q.1 q.2.1 q.2.2 := by
  cases x <;> cases y <;> cases h <;> simp [ok, bx, nxt, potA, potB, readA, readB]
theorem step_A (x y h : Bool) :
    ok x y h → let q := nxt x y h
    readA y = bx (potA x y) (potA q.1 q.2.1) := by
  cases x <;> cases y <;> cases h <;> simp [ok, bx, nxt, potA, potB, readA, readB]
theorem step_B (x y h : Bool) :
    ok x y h → let q := nxt x y h
    readB x y = bx (potB x) (potB q.1) := by
  cases x <;> cases y <;> cases h <;> simp [ok, bx, nxt, potA, potB, readA, readB]

def run : Nat → Bool × Bool × Bool → Bool × Bool × Bool
  | 0, p => p
  | Nat.succ n, p => run n (nxt p.1 p.2.1 p.2.2)
def accA : Nat → Bool × Bool × Bool → Bool
  | 0, _ => false
  | Nat.succ n, p => bx (readA p.2.1) (accA n (nxt p.1 p.2.1 p.2.2))
def accB : Nat → Bool × Bool × Bool → Bool
  | 0, _ => false
  | Nat.succ n, p => bx (readB p.1 p.2.1) (accB n (nxt p.1 p.2.1 p.2.2))
theorem bx_cancel (a b c : Bool) :
    bx (bx a b) (bx b c) = bx a c := by
  cases a <;> cases b <;> cases c <;> decide
theorem bx_self (a : Bool) : bx a a = false := by cases a <;> decide
theorem path_A (n : Nat) (p : Bool × Bool × Bool) (hp : ok p.1 p.2.1 p.2.2) :
    accA n p = bx (potA p.1 p.2.1) (potA (run n p).1 (run n p).2.1) := by
  induction n generalizing p with
  | zero => simp [accA, run, bx_self]
  | succ n ih =>
    simp only [accA, run]
    rw [step_A p.1 p.2.1 p.2.2 hp]
    rw [ih _ (step_preserves p.1 p.2.1 p.2.2 hp)]
    exact bx_cancel _ _ _
theorem path_B (n : Nat) (p : Bool × Bool × Bool) (hp : ok p.1 p.2.1 p.2.2) :
    accB n p = bx (potB p.1) (potB (run n p).1) := by
  induction n generalizing p with
  | zero => simp [accB, run, bx_self]
  | succ n ih =>
    simp only [accB, run]
    rw [step_B p.1 p.2.1 p.2.2 hp]
    rw [ih _ (step_preserves p.1 p.2.1 p.2.2 hp)]
    exact bx_cancel _ _ _

-- Exact V-tail checks provide these boundary bits (derivation in report):
-- W incoming: A=not y, B=0. N outgoing: A=not x, B=1.
def laneA (iy ox : Bool) : Bool := bx (bx (!iy) ox) (!ox)
def laneB (iy ox : Bool) : Bool := bx (bx false (bx iy ox)) true
theorem laneA_eq (iy ox : Bool) : laneA iy ox = iy := by
  cases iy <;> cases ox <;> decide
theorem laneB_eq (iy ox : Bool) : laneB iy ox = bx (bx iy ox) true := by
  cases iy <;> cases ox <;> decide
def sumXor : List Bool → Bool
  | [] => false
  | a::as => bx a (sumXor as)
def sumIn (ps : List (Bool × Bool)) := sumXor (ps.map Prod.fst)
def sumOut (ps : List (Bool × Bool)) := sumXor (ps.map Prod.snd)
def chargeA (ps : List (Bool × Bool)) := sumXor (ps.map fun p => laneA p.1 p.2)
def chargeB (ps : List (Bool × Bool)) := sumXor (ps.map fun p => laneB p.1 p.2)
def countParity : List α → Bool
  | [] => false
  | _::xs => !(countParity xs)
theorem bundle_A (ps : List (Bool × Bool)) : chargeA ps = sumIn ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [chargeA, sumIn, List.map, sumXor] at *
    rw [laneA_eq, ih]
theorem xor_identity (a b c d e : Bool) :
    bx (bx (bx a b) true) (bx (bx c d) e) =
    bx (bx (bx a c) (bx b d)) (!e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
theorem bundle_B (ps : List (Bool × Bool)) :
    chargeB ps = bx (bx (sumIn ps) (sumOut ps)) (countParity ps) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [chargeB, sumIn, sumOut, List.map, sumXor, countParity] at *
    rw [laneB_eq, ih]
    exact xor_identity _ _ _ _ _
theorem solve_out (a b c d : Bool) :
    b = bx (bx a c) d → c = bx (bx a b) d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
-- B's two parity counts: a = even-y count, b = even-u count.
theorem residualDeterminesPorts (ps : List (Bool × Bool)) (a b : Bool)
    (ha : chargeA ps = a) (hb : chargeB ps = b) :
    sumIn ps = a ∧ sumOut ps = bx (bx a b) (countParity ps) := by
  have h1 := bundle_A ps
  have h2 := bundle_B ps
  rw [ha] at h1
  rw [hb, ← h1] at h2
  exact ⟨h1.symm, solve_out a b (sumOut ps) (countParity ps) h2⟩

-- Finite exact wall certificate in integer coordinates. The signed-charge
-- parity is the read-count parity, irrespective of L/R sign.
structure Pose where
  x : Int
  y : Int
  h : Nat
def turnStep (p : Pose) (left : Bool) : Pose :=
  let h := (p.h + (if left then 3 else 1)) % 4
  ⟨p.x + (if h == 1 then 1 else if h == 3 then -1 else 0),
   p.y + (if h == 0 then 1 else if h == 2 then -1 else 0), h⟩
def V : List Bool := [false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, false, true, false]
def trace : Pose → List Bool → List (Int × Int)
  | _, [] => []
  | p, c::cs => (p.x-p.y,p.y%2)::trace (turnStep p c) cs
def rays : List Int := (List.range 41).map fun i => (Int.ofNat i)-20
def countOn (T : List (Int × Int)) (u : Int) (r : Int) (post : Bool) : Nat :=
  (T.filter fun z => ((z.1-u)%4 == 0) && (z.2 == r) &&
    (if post then decide (u ≤ z.1) else decide (u > z.1))).length
def evenYCharge (T : List (Int × Int)) (post : Bool) : Bool :=
  sumXor (rays.map fun u => countOn T u 0 post % 2 == 1)
def evenUCharge (T : List (Int × Int)) (post : Bool) : Bool :=
  sumXor ((rays.filter fun u => u%2 == 0).map fun u =>
    (countOn T u 0 post + countOn T u 1 post)%2 == 1)
def periodicEven (T : List (Int × Int)) : Bool :=
  ([0,1,2,3] : List Int).all fun u => ([0,1] : List Int).all fun r =>
    ((T.filter fun z => z.1%4==u && z.2==r).length)%2 == 0
def bounded (T : List (Int × Int)) : Bool :=
  T.all fun z => decide (-20 ≤ z.1 ∧ z.1 ≤ 20)
def traceW0 := trace ⟨0,0,0⟩ V
theorem wall_W0 : periodicEven traceW0 = true ∧ bounded traceW0 = true ∧ evenYCharge traceW0 false = true ∧ evenUCharge traceW0 false = false := by decide
def traceW1 := trace ⟨1,1,0⟩ V
theorem wall_W1 : periodicEven traceW1 = true ∧ bounded traceW1 = true ∧ evenYCharge traceW1 false = false ∧ evenUCharge traceW1 false = false := by decide
def traceN0 := trace ⟨1,0,1⟩ V
theorem wall_N0 : periodicEven traceN0 = true ∧ bounded traceN0 = true ∧ evenYCharge traceN0 true = false ∧ evenUCharge traceN0 true = true := by decide
def traceN1 := trace ⟨0,1,1⟩ V
theorem wall_N1 : periodicEven traceN1 = true ∧ bounded traceN1 = true ∧ evenYCharge traceN1 true = true ∧ evenUCharge traceN1 true = true := by decide
#print axioms wall_W0
#print axioms wall_N1

#print axioms path_A
#print axioms path_B
#print axioms residualDeterminesPorts
-- General mixed W/N ports, encoded by (axis, y parity).
abbrev Port := Bool × Bool
abbrev Lane := Port × Port
def px (p : Port) : Bool := bx p.1 p.2
def effectiveA (p : Port) : Bool :=
  bx (if p.1 then !(px p) else !p.2) (potA (px p) p.2)
def effectiveB (p : Port) : Bool := bx p.1 (px p)
def wNormal (p : Port) : Bool := if p.1 then false else p.2
def nNormal (p : Port) : Bool := if p.1 then px p else false
def laneMixedA (l : Lane) := bx (effectiveA l.1) (effectiveA l.2)
def laneMixedB (l : Lane) := bx (effectiveB l.1) (effectiveB l.2)
def laneMixedW (l : Lane) := bx (wNormal l.1) (wNormal l.2)
def laneMixedN (l : Lane) := bx (nNormal l.1) (nNormal l.2)
def laneMixedNCount (l : Lane) := bx l.1.1 l.2.1
theorem mixed_lane_A (l : Lane) : laneMixedA l = laneMixedW l := by
  rcases l with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem mixed_lane_N (l : Lane) :
    bx (bx (laneMixedA l) (laneMixedB l)) (laneMixedNCount l) = laneMixedN l := by
  rcases l with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide
def mixA (ls : List Lane) := sumXor (ls.map laneMixedA)
def mixB (ls : List Lane) := sumXor (ls.map laneMixedB)
def mixW (ls : List Lane) := sumXor (ls.map laneMixedW)
def mixN (ls : List Lane) := sumXor (ls.map laneMixedN)
def mixNCount (ls : List Lane) := sumXor (ls.map laneMixedNCount)
theorem xor_six (a b c d e f : Bool) :
  bx (bx (bx a b) (bx c d)) (bx e f) =
  bx (bx (bx a c) e) (bx (bx b d) f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
theorem mixed_bundle_A (ls : List Lane) : mixA ls = mixW ls := by
  induction ls with
  | nil => decide
  | cons l ls ih =>
    simp only [mixA, mixW, List.map, sumXor] at *
    rw [mixed_lane_A, ih]
theorem mixed_bundle_N (ls : List Lane) :
    bx (bx (mixA ls) (mixB ls)) (mixNCount ls) = mixN ls := by
  induction ls with
  | nil => decide
  | cons l ls ih =>
    simp only [mixA, mixB, mixN, mixNCount, List.map, sumXor] at *
    rw [xor_six, mixed_lane_N, ih]
theorem mixedResidualDeterminesPorts (ls : List Lane) (a b : Bool)
    (ha : mixA ls = a) (hb : mixB ls = b) :
    mixW ls = a ∧ mixN ls = bx (bx a b) (mixNCount ls) := by
  have h1 := mixed_bundle_A ls
  have h2 := mixed_bundle_N ls
  rw [ha] at h1
  rw [ha,hb] at h2
  exact ⟨h1.symm,h2.symm⟩
#print axioms mixedResidualDeterminesPorts


-- Four canonical corners, common (1,1) translations permitted. For odd
-- layer count either aggregate normal-port parity can be toggled.
def parityStep (b s : Bool) : Bool := bx s (!b)
def parityReturn (b0 b1 b2 b3 s : Bool) :=
  parityStep b3 (parityStep b2 (parityStep b1 (parityStep b0 s)))
def evenUFour (b0 b1 b2 b3 : Bool) := bx (bx b0 b1) (bx b2 b3)
theorem four_corner_aggregate_necessary_sufficient (b0 b1 b2 b3 s : Bool) :
    (parityReturn b0 b1 b2 b3 s = s) ↔ evenUFour b0 b1 b2 b3 = false := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases s <;> decide
#print axioms four_corner_aggregate_necessary_sufficient

end BundlePortParity
