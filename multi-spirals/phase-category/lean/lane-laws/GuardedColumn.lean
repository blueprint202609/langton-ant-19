import Lean

namespace GuardedColumn

inductive Heading
  | N | E | S | W
  deriving DecidableEq, Repr

open Heading

def turn : Heading → Bool → Heading
  | N, false => E
  | E, false => S
  | S, false => W
  | W, false => N
  | N, true => W
  | W, true => S
  | S, true => E
  | E, true => N

def du : Heading → Int
  | N => 0
  | E => -1
  | S => 0
  | W => 1

def parityWeight : Heading → Int
  | N => 1
  | E => -1
  | S => 1
  | W => -1

def sign (left : Bool) : Int := if left then -1 else 1

def charge (u col : Int) (h : Heading) (left : Bool) : Int :=
  if u = col then sign left * parityWeight h else 0

def mid : Heading → Int
  | N => 3
  | E => 2
  | S => 1
  | W => 0

def potential (u col : Int) (h : Heading) : Int :=
  if u < col then 0 else if u > col then 2 else mid h

theorem step_charge (u col : Int) (h : Heading) (left : Bool) :
    (potential (u + du (turn h left)) col (turn h left) -
     potential u col h - charge u col h left) % 4 = 0 := by
  cases h <;> cases left <;>
    simp [potential, charge, turn, du, sign, parityWeight, mid] <;>
    repeat' first | split | omega

def endU (u : Int) (h : Heading) : List Bool → Int
  | [] => u
  | l :: w => endU (u + du (turn h l)) (turn h l) w

def endH (h : Heading) : List Bool → Heading
  | [] => h
  | l :: w => endH (turn h l) w

def total (u col : Int) (h : Heading) : List Bool → Int
  | [] => 0
  | l :: w => charge u col h l + total (u + du (turn h l)) col (turn h l) w

theorem walk_charge (u col : Int) (h : Heading) (w : List Bool) :
    (potential (endU u h w) col (endH h w) -
     potential u col h - total u col h w) % 4 = 0 := by
  induction w generalizing u h with
  | nil => simp [endU, endH, total]
  | cons l w ih =>
    simp only [endU, endH, total]
    have a := step_charge u col h l
    have b := ih (u + du (turn h l)) (turn h l)
    omega

theorem crossing_charge (u col : Int) (h : Heading) (w : List Bool)
    (startSide : u < col) (endSide : col < endU u h w) :
    total u col h w % 4 = 2 := by
  have z := walk_charge u col h w
  have hn : ¬ endU u h w < col := by omega
  simp [potential, startSide, endSide, hn] at z
  omega

theorem reverse_crossing_charge (u col : Int) (h : Heading) (w : List Bool)
    (startSide : col < u) (endSide : endU u h w < col) :
    total u col h w % 4 = 2 := by
  have z := walk_charge u col h w
  have hn : ¬ u < col := by omega
  simp [potential, endSide, startSide, hn] at z
  omega

def iSum : List Int → Int
  | [] => 0
  | x :: xs => x + iSum xs

theorem sumCrossing (xs : List Int) (h : ∀ x ∈ xs, x % 4 = 2) :
    (iSum xs - 2 * (xs.length : Int)) % 4 = 0 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx : x % 4 = 2 := h x (by simp)
    have ht : ∀ y ∈ xs, y % 4 = 2 := by
      intro y hy
      exact h y (by simp [hy])
    have hz := ih ht
    simp only [iSum, List.length_cons, Int.ofNat_succ]
    omega

theorem odd_component_obstruction (xs : List Int)
    (h : ∀ x ∈ xs, x % 4 = 2)
    (odd : xs.length % 2 = 1) :
    iSum xs ≠ 0 := by
  have z := sumCrossing xs h
  intro he
  rw [he] at z
  have oddI := congrArg (fun n : Nat => (n : Int)) odd
  change (↑(xs.length % 2) : Int) = 1 at oddI
  rw [Int.ofNat_mod] at oddI
  omega

def colorInt (b : Bool) : Int := if b then 1 else 0

def colorWord : Bool → List Bool → Bool → Prop
  | s, [], t => s = t
  | s, b :: w, t => s = b ∧ colorWord (!b) w t

def signed : List Bool → Int
  | [] => 0
  | b :: w => sign b + signed w

theorem gap_charge (s t : Bool) (w : List Bool)
    (h : colorWord s w t) : signed w = colorInt t - colorInt s := by
  induction w generalizing s with
  | nil =>
    simp [colorWord] at h
    subst t
    simp [signed]
  | cons b w ih =>
    simp only [colorWord] at h
    rcases h with ⟨h1, h2⟩
    subst s
    have z := ih (!b) h2
    cases b <;> simp [signed, sign, colorInt] at z ⊢ <;> omega

theorem balanced_gap (s : Bool) (w : List Bool) (h : colorWord s w s) :
    signed w = 0 := by
  rw [gap_charge s s w h]
  omega

#print axioms step_charge
#print axioms walk_charge
#print axioms crossing_charge
#print axioms reverse_crossing_charge
#print axioms odd_component_obstruction
#print axioms balanced_gap

end GuardedColumn
