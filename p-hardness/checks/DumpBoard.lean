import Size
/-! Not part of the proof: prints the inside of `compile C x` (gates, inputs, wiring) for `check_board.py`. -/
open AntCircuit Switch12
def show_ (name : String) (C : Circuit) (x : List Bool) : IO Unit := do
  let r := 28+4*(C.size:Int)
  let n := (2*r+1).toNat
  let mut out := #[]
  for i in [0:n] do
    for k in [0:n] do
      let a := (i:Int)-r; let b := (k:Int)-r
      if Switch12.draw C.size C.out 0 5 false (C.draw x) a b then out := out.push s!"{a},{b}"
  IO.println s!"{name} {C.size} {C.gates.length} {C.value x} {" ".intercalate out.toList}"
def bits (n k : Nat) : List Bool := (List.range n).map fun i => k.testBit i
def main : IO Unit := do
  for k in [0:4] do show_ "nand" ⟨2,[[0,1]]⟩ (bits 2 k)
  for k in [0:4] do show_ "xor" ⟨2,[[0,1],[0,2],[1,2],[3,4]]⟩ (bits 2 k)
  for k in [0:8] do show_ "maj" ⟨3,[[0,1],[1,2],[0,2],[3,4,5]]⟩ (bits 3 k)
