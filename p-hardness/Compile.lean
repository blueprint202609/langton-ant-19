import Gates
import Circuit
/-! From a circuit and its input to a finite board, and the main theorems. -/
namespace AntCircuit
open Langton Switch12

/-- A Boolean circuit of NAND gates.  Wires `0 … inputs-1` are the inputs; gate `i` of the list writes
wire `inputs+i`.  A gate may read any number of wires (`[i,j]` is the usual NAND, `[i]` is NOT,
`[]` is the constant false). -/
structure Circuit where
  inputs : Nat
  gates : List Gate

/-- gates only read wires written before them; the first gate writes wire `k` -/
def Ordered : Nat → List Gate → Prop
  | _,[] => True
  | k,g::rest => (∀ i ∈ g, i < k) ∧ Ordered (k+1) rest

/-- all wire values after the gates `gs`, the first of which writes wire `k` -/
def eval : Nat → List Gate → (Nat → Bool) → Nat → Bool
  | _,[],val => val
  | k,g::rest,val => eval (k+1) rest (upd val k (nand val g))

structure Circuit.Valid (C : Circuit) : Prop where
  ordered : Ordered C.inputs C.gates
  output : C.gates ≠ []

def Circuit.wires (C : Circuit) : Nat := C.inputs+C.gates.length
/-- the value of the circuit: the value of its last gate -/
def Circuit.value (C : Circuit) (x : List Bool) : Bool :=
  eval C.inputs C.gates (fun i => x.getD i false) (C.wires-1)

/-- **All gates**, one after the other: the ant ends at `(0,5)` and leaves every value in row 0. -/
theorem circuit_walk (N : Nat) : ∀ (gs : List Gate) (k : Nat) (val : Nat → Bool) (s : State),
    k+gs.length = N → Ordered k gs → Ready N k gs val s →
    ∃ n, Walk s n (0,5,-1,0) (fun x y => ∃ r, r < gs.length ∧ Zone N r x y) ∧
      ∀ x, RegCol N x → (run n s).black x 0 = !eval k gs val (col x) := by
  intro gs
  induction gs with
  | nil =>
    intro k val s _ _ h
    exact ⟨0,Walk.nil (h.pose.trans (pose_eq rfl (by simp))),fun x hx => by simpa [run,eval] using h.reg x hx⟩
  | cons g rest ih =>
    intro k val s hN ho h
    simp only [List.length_cons] at hN
    obtain ⟨n,h1,h2⟩ := gate_ready (by omega) (fun i hi => by have := ho.1 i hi; omega) h
    obtain ⟨m,h3,h4⟩ := ih (k+1) _ _ (by omega) ho.2 h2
    refine ⟨n+m,(h1.mono fun x y h => ⟨_,by simp,h⟩).trans (h3.mono fun x y ⟨r,hr,h⟩ =>
      ⟨r,by simp only [List.length_cons]; omega,h⟩),fun x hx => ?_⟩
    rw [run_add]; exact h4 x hx

/-! ### The board -/

/-- size parameter of the 12-cell exterior; the square has radius `28+4j` -/
def Circuit.size (C : Circuit) : Nat := 5*C.wires+9*C.gates.length+3
/-- left cell of the register of the output wire -/
def Circuit.out (C : Circuit) : Int := 18*(C.wires:Int)-9
instance (N x) : Decidable (RegCol N x) := by unfold RegCol; infer_instance
/-- the gates and the input values -/
def Circuit.draw (C : Circuit) (x : List Bool) (a b : Int) : Bool :=
  if b = 34*(C.gates.length:Int) ∧ RegCol C.wires a then !x.getD (col a) false
  else pic C.wires C.inputs C.gates a b

/-- **The compiled instance**: outside the square the 12-cell exterior, inside it the wiring to the two
exits and the gates.  The ant starts above the gates, at the left end, facing west. -/
def compile (C : Circuit) (x : List Bool) : State :=
  ⟨board C.size (Switch12.draw C.size C.out 0 5 false (C.draw x)),0,34*(C.gates.length:Int)+5,-1,0⟩

theorem pic_zero (N : Nat) (x y : Int) (hy : y ≤ 0) : ∀ (gs : List Gate) (k : Nat), pic N k gs x y = false := by
  intro gs
  induction gs with
  | nil => intro k; rfl
  | cons g rest ih => intro k; rw [pic, if_neg (by unfold Band; omega)]; exact ih _

theorem Circuit.room (C : Circuit) (hC : C.Valid) : Room C.size C.out 0 5 := by
  have h1 := List.length_pos_iff.2 hC.output
  have h2 : radius C.size = 28+4*(C.size:Int) := rfl
  have h3 : C.wires = C.inputs+C.gates.length := rfl
  have h4 : C.size = 5*C.wires+9*C.gates.length+3 := rfl
  have h5 : C.out = 18*(C.wires:Int)-9 := rfl
  constructor <;> omega

/-- inside the square and off the wiring one sees the gates -/
theorem compile_black {C : Circuit} (hC : C.Valid) (x : List Bool) {a b : Int}
    (h1 : -1 ≤ a) (h2 : a ≤ 18*(C.wires:Int)+4) (h3 : 0 ≤ b) (h4 : b ≤ 34*(C.gates.length:Int)+5)
    (h5 : 1 ≤ a ∨ 28 ≤ b) (h6 : b = 0 → RegCol C.wires a) :
    (compile C x).black a b = C.draw x a b ∧ ¬ Far (radius C.size) a b ∧ ¬ road C.size C.out 0 5 a b := by
  have hr := C.room hC
  have h7 : radius C.size = 28+4*(C.size:Int) := rfl
  have h8 : C.size = 5*C.wires+9*C.gates.length+3 := rfl
  have h9 : C.out = 18*(C.wires:Int)-9 := rfl
  have h10 := List.length_pos_iff.2 hC.output
  have h11 : C.wires = C.inputs+C.gates.length := rfl
  have hf : ¬ Far (radius C.size) a b := by unfold Far; omega
  have hn : ¬ road C.size C.out 0 5 a b := by
    intro h
    by_cases hb : b = 0
    · subst hb
      have h12 := road_row0 hr h
      have h13 := h6 rfl
      unfold RegCol at h13
      omega
    · have := road_above h (by omega); omega
  refine ⟨?_,hf,hn⟩
  simp only [compile, board, if_neg hf, Switch12.draw, if_neg hn]
  split
  · rename_i h
    rw [Circuit.draw, if_neg (by omega), pic_zero _ _ _ (by omega)]
  · rfl

theorem compile_ready {C : Circuit} (hC : C.Valid) (x : List Bool) :
    Ready C.wires C.inputs C.gates (fun i => x.getD i false) (compile C x) := by
  have h10 := List.length_pos_iff.2 hC.output
  refine ⟨rfl,fun a b ⟨h1,h2⟩ => ?_,fun a ha => ?_,fun _ a ha => ?_⟩
  · rw [(compile_black hC x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1,
      Circuit.draw, if_neg h2]
  · have ha' := ha
    unfold RegCol at ha'
    rw [(compile_black hC x (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => ha)).1,
      Circuit.draw, if_pos ⟨rfl,ha⟩]
  · have ha' := ha
    unfold RegCol at ha'
    rw [(compile_black hC x (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => ha)).1,
      Circuit.draw, if_neg (by omega), pic_zero _ _ _ (by omega)]

/-- **Main theorem.**  For every circuit and every input, the ant started on the finite board
`compile C x` ends in the 104-step highway exactly when the circuit has the value true;
otherwise its turns never become periodic. -/
theorem highway_iff_value (C : Circuit) (hC : C.Valid) (x : List Bool) :
    (Highway (compile C x) ↔ C.value x = true) ∧
    (EventuallyPeriodic (compile C x) ↔ C.value x = true) := by
  have hr := C.room hC
  have h10 := List.length_pos_iff.2 hC.output
  have h11 : C.wires = C.inputs+C.gates.length := rfl
  have h9 : C.out = 18*(C.wires:Int)-9 := rfl
  obtain ⟨n,h1,h2⟩ := circuit_walk C.wires C.gates C.inputs _ (compile C x) rfl hC.ordered
    (compile_ready hC x)
  have hcol : ∀ d : Int, (d = 0 ∨ d = 1) → (run n (compile C x)).black (C.out+d) 0 = !C.value x := by
    intro d hd
    rw [h2 _ ⟨by omega,by omega,by omega⟩]
    unfold Circuit.value
    rw [show col (C.out+d) = C.wires-1 by unfold col; omega]
  have hmain := circuit_switch hr (!C.value x) (compile C x) n
    (fun a b h => by simp only [compile, board, if_pos h])
    (fun a b h => by simp only [compile, board, if_neg (road_inside hr h), Switch12.draw, if_pos h])
    (fun i hi => by
      obtain ⟨r,hr',hz⟩ := h1.2 i hi
      have : (compile C x).black _ _ = _ ∧ _ := compile_black hC x
        (a := (run i (compile C x)).x) (b := (run i (compile C x)).y)
        (by unfold Zone RegCol at hz; omega) (by unfold Zone RegCol at hz; omega)
        (by unfold Zone RegCol at hz; omega) (by unfold Zone RegCol at hz; omega)
        (by unfold Zone RegCol at hz; omega) (by
          intro h0
          rcases hz with hz|hz|hz
          · omega
          · omega
          · exact hz.2)
      exact this.2)
    h1.1 ⟨by simpa using hcol 0 (Or.inl rfl),hcol 1 (Or.inr rfl)⟩
  simpa using hmain

/-- the board is finite -/
theorem compile_finite (C : Circuit) (x : List Bool) : Supported (compile C x) := board_supported ..

end AntCircuit
