/-
Langton's ant: definitions used by the statements.  Lean 4 core library only.
`State`, `step`, `run` are word for word those of offroad-ant's Langton97.lean (MIT, see LICENSE).
-/
namespace Langton

/-- colours (`true` = black), position and heading of the ant -/
structure State where
  black : Int → Int → Bool
  x : Int
  y : Int
  dx : Int
  dy : Int

/-- White: turn right.  Black: turn left.  Flip the square, then move one square forward. -/
def step (s : State) : State :=
  let b := s.black s.x s.y
  let dx' := if b then -s.dy else s.dy
  let dy' := if b then s.dx else -s.dx
  { black := fun a c => if a = s.x ∧ c = s.y then !b else s.black a c
    x := s.x + dx'
    y := s.y + dy'
    dx := dx'
    dy := dy' }

def run : Nat → State → State
  | 0, s => s
  | n + 1, s => run n (step s)

/-- The turn made at time `t`: `true` is left (black square), `false` is right (white square). -/
def turnAt (s : State) (t : Nat) : Bool := (run t s).black (run t s).x (run t s).y

/-- the ant at the origin facing north, the listed squares black -/
def startOf (l : List (Int × Int)) : State :=
  { black := fun a c => l.contains (a, c), x := 0, y := 0, dx := 0, dy := 1 }

/-! ## The reverse orbit -/

/-- One step backwards.  The square behind the ant was black before the step if it is white now. -/
def back (s : State) : State :=
  let px := s.x - s.dx
  let py := s.y - s.dy
  let b := !(s.black px py)
  { black := fun a c => if a = px ∧ c = py then b else s.black a c
    x := px
    y := py
    dx := if b then s.dy else -s.dy
    dy := if b then -s.dx else s.dx }

/-- the state `n` steps before `s` -/
def rev : Nat → State → State
  | 0, s => s
  | n + 1, s => back (rev n s)

/-! ## The standard highway -/

abbrev L : Bool := true
abbrev R : Bool := false

/-- the 104 turns of the standard highway (`L` = black square) -/
def hwy : List Bool :=
  [L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L,
   L, R, L, L, R, L, R, L, L, R, R, R, R, L, L, R, L, L, R, R, R, R, L, L, R, R, R, R, L, L, R, L,
   R, R, R, R, L, R, L, L]

/-- From some time on the turns repeat the 104 turns of the standard highway for ever. -/
def Highway (s : State) : Prop := ∃ N, ∀ t, turnAt s (N + t) = hwy.getD (t % 104) false

/-! ## Deletion-critical boards -/

/-- make the square `(u, v)` white -/
def erase (s : State) (u v : Int) : State :=
  { s with black := fun a c => if a = u ∧ c = v then false else s.black a c }

/-- Erasing any single black square leads to the standard highway. -/
def Critical (s : State) : Prop := ∀ u v, s.black u v = true → Highway (erase s u v)

/-- There are exactly `k` black squares. -/
def HasBlack (k : Nat) (s : State) : Prop :=
  ∃ l : List (Int × Int), l.Nodup ∧ l.length = k ∧ ∀ a c, s.black a c = true ↔ (a, c) ∈ l

end Langton
