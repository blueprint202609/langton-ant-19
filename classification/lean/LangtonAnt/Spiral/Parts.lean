import LangtonAnt.Spiral.Growth
/-!
# The wall and the parts of the spirals

The words are those of `programs/classify.py`.  The pieces of the wall were first listed by offroad-ant (README of langton-ant-97, "Shared pieces").
Every word is cut at phase 0 of the wall word `V`: it begins with the first `ent` letters of `V` and ends with
`V` without its first `ext` letters.
-/
set_option maxRecDepth 100000
namespace Langton

/-- the wall: 32 turns that carry the ant 4 squares to the left of its heading -/
def V : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

/-- A part: two words that alternate from lap to lap (`false`: the first one).  `corner`: the ant leaves with its
heading turned to the left once.  `sh f`: how far the starting point has moved along the wall one lap after the
word `f` was used; outwards it always moves 2 squares. -/
structure Part where
  w : Bool → List Bool
  ent : Bool → Nat
  ext : Bool → Nat
  corner : Bool
  sh : Bool → Int

/-- corner α, words of 69 and 181 turns -/
def alpha : Part where
  w := fun
    | false => [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
                R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L,
                L, L, R, L, R]
    | true => [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
               L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L,
               L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
               R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
               R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L,
               L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]
  ent := fun | false => 6 | true => 15
  ext := fun | false => 18 | true => 18
  corner := true
  sh := fun | false => -2 | true => 6

/-- joint J, words of 44 and 76 turns -/
def J : Part where
  w := fun
    | false => [R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R,
                L, R, R, R, R, L, L, L, L, R, L, R]
    | true => [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
               R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
               R, L, L, R, R, R, R, L, L, R, L, R]
  ent := fun | false => 6 | true => 15
  ext := fun | false => 8 | true => 27
  corner := false
  sh := fun | false => -2 | true => 2

/-- joint N, words of 62 and 134 turns -/
def N : Part where
  w := fun
    | false => [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
                R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]
    | true => [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
               L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
               R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
               R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
               L, L, L, R, L, R]
  ent := fun | false => 6 | true => 15
  ext := fun | false => 2 | true => 2
  corner := false
  sh := fun | false => -2 | true => 6

/-- corner β, words of 209 and 241 turns -/
def beta : Part where
  w := fun
    | false => [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
                R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, L, R, R, R, R,
                L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, L, L, R, R,
                R, R, L, L, R, R, L, R, R, L, R, R, R, R, L, R, L, R, L, L, R, L, L, L, L, R, R, R, R, L, R, R,
                L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
                L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R,
                L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]
    | true => [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
               L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L,
               L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
               R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
               R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L,
               L, L, R, R, L, L, R, L, R, L, L, L, L, R, L, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R,
               R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R,
               L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]
  ent := fun | false => 6 | true => 15
  ext := fun | false => 18 | true => 18
  corner := true
  sh := fun | false => -2 | true => 6

/-- corner γ, words of 133 and 205 turns -/
def gamma : Part where
  w := fun
    | false => [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
                R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
                R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, R, R, R, L, R,
                L, L, R, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, R, L, L, R, L, R, R, R, R, L, L,
                L, L, R, L, R]
    | true => [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
               L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
               R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
               R, R, R, R, L, L, L, L, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
               R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L,
               R, L, R, R, R, R, L, R, L, L, R, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, R, L, L,
               R, L, R, R, R, R, L, L, L, L, R, L, R]
  ent := fun | false => 6 | true => 15
  ext := fun | false => 17 | true => 17
  corner := true
  sh := fun | false => -2 | true => 6

/-- corner δ, words of 129 and 321 turns -/
def delta : Part where
  w := fun
    | false => [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
                R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, L, L, L, R, L, L,
                R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
                R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L,
                R]
    | true => [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
               L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L,
               L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
               R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
               R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L,
               L, L, R, R, L, L, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R,
               L, L, R, R, L, R, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, R, L, R, R, R, R, L, R,
               L, R, L, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
               R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R,
               L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L,
               R]
  ent := fun | false => 6 | true => 15
  ext := fun | false => 18 | true => 18
  corner := true
  sh := fun | false => -2 | true => 6

/-- joint P, words of 92 and 164 turns -/
def P : Part where
  w := fun
    | false => [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
                R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
                R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]
    | true => [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
               L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
               R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
               R, R, R, R, L, L, L, L, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
               R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
               L, R, L, R]
  ent := fun | false => 6 | true => 15
  ext := fun | false => 2 | true => 2
  corner := false
  sh := fun | false => -2 | true => 6

/-- joint Q, words of 86 and 198 turns -/
def Q : Part where
  w := fun
    | false => [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
                R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, L, L, L, L, R,
                R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]
    | true => [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
               L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L,
               L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
               R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
               R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L,
               L, L, R, R, L, L, R, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
               L, L, L, R, L, R]
  ent := fun | false => 6 | true => 15
  ext := fun | false => 2 | true => 2
  corner := false
  sh := fun | false => -2 | true => 6

/-- joint X, words of 120 and 120 turns -/
def X : Part where
  w := fun
    | false => [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, L, R, R, L, R, R, R, R, L, L,
                L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L,
                L, R, R, L, L, L, L, R, R, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, R, R, L, R, L, L, R,
                R, R, R, L, L, R, L, R, R, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]
    | true => [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, L, R, R, L, R, R, R, R, L, L,
               L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L,
               L, R, R, L, L, L, L, R, R, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, R, R, L, R, L, L, R,
               R, R, R, L, L, R, L, R, R, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]
  ent := fun | false => 22 | true => 22
  ext := fun | false => 17 | true => 17
  corner := false
  sh := fun | false => -2 | true => -2

/-- the nine parts of the table -/
def table : List Part := [alpha, beta, gamma, delta, X, J, N, P, Q]

end Langton
