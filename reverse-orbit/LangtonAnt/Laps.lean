import LangtonAnt.Sym
/-! # The double laps of a spiral as words: runs of the wall word `V` and fixed words -/
namespace Langton

/-- the wall word (32 turns) -/
def V : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def rep : Nat → List Bool
  | 0 => []
  | n + 1 => V ++ rep n

/-- double lap `m`: every run of `V` is one copy longer than in the lap before -/
def lapS (S : List (Nat × List Bool)) (m : Nat) : List Bool := S.flatMap fun g => rep (g.1 + m) ++ g.2

end Langton
