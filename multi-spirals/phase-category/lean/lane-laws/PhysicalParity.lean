import GuardedColumn
namespace PhysicalParity
open GuardedColumn
open GuardedColumn.Heading

def hval : Heading → Int
  | N => 0
  | E => 1
  | S => 2
  | W => 3

def dk : Heading → Int
  | N => -1
  | E => -1
  | S => 1
  | W => 1

def rowWeight (k : Int) : Int := if k % 2 = 0 then 1 else -1

theorem stance (k : Int) (h : Heading) (l : Bool) :
    (k + dk (turn h l) + hval (turn h l)) % 2 = (k + hval h) % 2 := by
  cases h <;> cases l <;> simp [turn, dk, hval] <;> omega

theorem matchingWeight (k : Int) (h : Heading)
    (hp : (k + hval h) % 2 = 0) :
    rowWeight k = parityWeight h := by
  cases h <;> simp [hval, rowWeight, parityWeight] at hp ⊢ <;> omega

def physicalTotal (u k col : Int) (h : Heading) : List Bool → Int
  | [] => 0
  | l :: w =>
    (if u == col then rowWeight k * sign l else 0) +
      physicalTotal (u + du (turn h l)) (k + dk (turn h l)) col (turn h l) w

theorem physicalCharge (u k col : Int) (h : Heading) (w : List Bool)
    (hp : (k + hval h) % 2 = 0) :
    physicalTotal u k col h w = total u col h w := by
  induction w generalizing u k h with
  | nil => rfl
  | cons l w ih =>
    have hnext : (k + dk (turn h l) + hval (turn h l)) % 2 = 0 := by
      rw [stance, hp]
    have a := ih (u + du (turn h l)) (k + dk (turn h l)) (turn h l) hnext
    simp [physicalTotal, total, charge, a, matchingWeight k h hp, Int.mul_comm]

theorem physical_crossing (u k col : Int) (h : Heading) (w : List Bool)
    (hp : (k + hval h) % 2 = 0)
    (startSide : u < col) (endSide : col < endU u h w) :
    physicalTotal u k col h w % 4 = 2 := by
  rw [physicalCharge _ _ _ _ _ hp]
  exact crossing_charge u col h w startSide endSide

#print axioms stance
#print axioms physicalCharge
#print axioms physical_crossing

end PhysicalParity
