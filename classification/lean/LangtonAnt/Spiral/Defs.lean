import LangtonAnt.Spiral.Walk
/-!
# Spirals made of parts: the definition

`Spiral s P`: from some time on the ant that starts in the state `s` goes round and round.  Every lap passes the parts
of the list `P` (four of them corners) in the same order; between two parts there is a piece of the wall
(any number of letters of `V V V …`, possibly less than one copy of `V`); every part uses its two words alternately;
and one lap later every part has moved as the table says: 2 squares outwards and `sh` squares along the wall.
Nothing is said about how the pieces of the wall change, whether the laps close up, or which order of parts is possible.
-/
namespace Langton

namespace Part
/-- the word without the pieces of the wall at both ends -/
def core (p : Part) (f : Bool) : List Bool :=
  ((p.w f).drop (p.ent f)).take ((p.w f).length - p.ent f - (32 - p.ext f))
/-- blocks (4 squares) that the part moves along the wall in two laps -/
def speed (p : Part) : Int := (p.sh false + p.sh true) / 4
/-- black squares gained in two laps -/
def gain (p : Part) : Int := net (p.w false) + net (p.w true)
end Part

def nCorners (P : List Part) : Nat := (P.filter (·.corner)).length

/-- the part number `n`, counted through all laps -/
def nth (P : List Part) (n : Nat) : Part := P.getD (n % P.length) alpha

/-- Starting point and heading of the word of part `n`, computed back from the pose at the time `t` when its core begins.
(The word begins with the first `ent` letters of `V`, which are part of the wall.) -/
def origin (s : State) (t e : Nat) : Pt := posBefore (V.take e) (pos (run t s)) (hdg (run t s))
def dirAt (s : State) (t e : Nat) : Pt := headBefore (V.take e) (hdg (run t s))

/-- `t n`: the time at which the core of part `n` begins; `len n`: length of the wall behind it; `f n`: which of the two words -/
structure Follows (s : State) (P : List Part) (t len : Nat → Nat) (f : Nat → Bool) : Prop where
  next : ∀ n, t (n + 1) = t n + (((nth P n).core (f n)).length + len n)
  word : ∀ n, turns s (t n) (((nth P n).core (f n)).length + len n) = (nth P n).core (f n) ++ wall ((nth P n).ext (f n)) (len n)
  phase : ∀ n, ((nth P n).ext (f n) + len n) % 32 = (nth P (n + 1)).ent (f (n + 1))
  alt : ∀ n, f (n + P.length) = !f n
  move : ∀ n, origin s (t (n + P.length)) ((nth P n).ent (!f n)) = (origin s (t n) ((nth P n).ent (f n))).add
    ((dirAt s (t n) ((nth P n).ent (f n))).mul ⟨2, (nth P n).sh (f n)⟩)

def Spiral (s : State) (P : List Part) : Prop :=
  (∀ p ∈ P, p ∈ table) ∧ nCorners P = 4 ∧ ∃ t len f, Follows s P t len f

/-! ## Conditions 2 and 3 for a ring of parts -/

/-- sum of the displacements of the parts of one lap, turned at every corner; `(a, b)` is `a` outwards and `b` along
the wall of the first side -/
def charge : List Part → Pt → Pt
  | [], _ => ⟨0, 0⟩
  | p :: P, h => (h.mul (disp (p.w false))).add (charge P (h.mul (rotn (p.w false))))

/-- condition 2: the sum of the displacements is `(2, 2)` modulo 4 -/
def Closes (P : List Part) : Prop := (charge P ⟨1, 0⟩).x % 4 = 2 ∧ (charge P ⟨1, 0⟩).y % 4 = 2

/-- condition 3: along every side the joints stand in the order of their speeds, the slow ones first
(`i + 1` is the part after `i`, cyclically) -/
def Ordered (P : List Part) : Prop :=
  ∀ i, (nth P i).corner = false → (nth P i).speed ≤ (nth P (i + 1)).speed

end Langton
