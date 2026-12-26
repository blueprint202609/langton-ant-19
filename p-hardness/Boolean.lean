import Compile
/-! What `eval` means, and circuits with AND, OR, NOT and constants. -/
namespace AntCircuit
open Langton Switch12

/-- `Ordered`, read gate by gate -/
theorem ordered_iff : ∀ (gs : List Gate) (k : Nat),
    Ordered k gs ↔ ∀ i, ∀ h : i < gs.length, ∀ w ∈ gs[i], w < k+i := by
  intro gs
  induction gs with
  | nil => intro k; simp [Ordered]
  | cons g rest ih =>
    intro k
    rw [Ordered, ih]
    constructor
    · rintro ⟨h1,h2⟩ i hi w hw
      cases i with
      | zero => exact h1 w hw
      | succ i => have := h2 i (by simpa using hi) w (by simpa using hw); omega
    · intro h
      refine ⟨fun w hw => h 0 (by simp) w (by simpa using hw),fun i hi w hw => ?_⟩
      have := h (i+1) (by simpa using hi) w (by simpa using hw); omega

/-- wires written before keep their value -/
theorem eval_old : ∀ (gs : List Gate) (k : Nat) (val : Nat → Bool) (i : Nat), i < k →
    eval k gs val i = val i := by
  intro gs
  induction gs with
  | nil => intro k val i _; rfl
  | cons g rest ih => intro k val i h; rw [eval, ih _ _ _ (by omega), upd, if_neg (by omega)]

/-- the value of a gate is the NAND of the final values of its wires -/
theorem eval_gate : ∀ (gs : List Gate) (k : Nat) (val : Nat → Bool), Ordered k gs →
    ∀ i, ∀ h : i < gs.length, eval k gs val (k+i) = nand (eval k gs val) gs[i] := by
  intro gs
  induction gs with
  | nil => intro k val _ i h; simp at h
  | cons g rest ih =>
    intro k val ho i hi
    cases i with
    | zero =>
      rw [Nat.add_zero, eval, eval_old _ _ _ _ (by omega), upd, if_pos rfl]
      simp only [nand, List.getElem_cons_zero]
      congr 1
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      have : ∀ w ∈ g, eval (k+1) rest (upd val k (!g.all val)) w = val w := fun w hw => by
        have := ho.1 w hw
        rw [eval_old _ _ _ _ (by omega), upd, if_neg (by omega)]
      exact ⟨fun h w hw => (this w hw).trans (h w hw),fun h w hw => (this w hw).symm.trans (h w hw)⟩
    | succ i =>
      have := ih (k+1) (upd val k (nand val g)) ho.2 i (by simpa using hi)
      rw [show k+1+i = k+(i+1) by omega] at this
      simpa [eval] using this

/-! ### AND, OR, NOT -/

inductive Op | and (i j : Nat) | or (i j : Nat) | not (i : Nat) | const (b : Bool)

def Op.val (v : Nat → Bool) : Op → Bool
  | .and i j => v i && v j | .or i j => v i || v j | .not i => !v i | .const b => b
def Op.below (k : Nat) : Op → Prop
  | .and i j => i < k ∧ j < k | .or i j => i < k ∧ j < k | .not i => i < k | .const _ => True

/-- A circuit in the usual sense: gate `q` writes wire `inputs+q` and reads earlier wires. -/
structure BoolCircuit where
  inputs : Nat
  ops : List Op

def OrderedB : Nat → List Op → Prop
  | _,[] => True
  | k,o::rest => o.below k ∧ OrderedB (k+1) rest
def evalB : Nat → List Op → (Nat → Bool) → Nat → Bool
  | _,[],val => val
  | k,o::rest,val => evalB (k+1) rest (upd val k (o.val val))

structure BoolCircuit.Valid (C : BoolCircuit) : Prop where
  ordered : OrderedB C.inputs C.ops
  output : C.ops ≠ []
def BoolCircuit.value (C : BoolCircuit) (x : List Bool) : Bool :=
  evalB C.inputs C.ops (fun i => x.getD i false) (C.inputs+C.ops.length-1)

/-- wire `w` after the translation, with `m` inputs: every gate becomes three -/
def newWire (m w : Nat) : Nat := if w < m then w else m+3*(w-m)+2
def Op.nands (m k : Nat) : Op → List Gate
  | .and i j => [[newWire m i,newWire m j],[],[k]]
  | .or i j => [[newWire m i],[newWire m j],[k,k+1]]
  | .not i => [[],[],[newWire m i]]
  | .const b => [[],[],if b then [k] else []]
def nands (m : Nat) : Nat → List Op → List Gate
  | _,[] => []
  | q,o::rest => o.nands m (m+3*q) ++ nands m (q+1) rest
def BoolCircuit.toNand (C : BoolCircuit) : Circuit := ⟨C.inputs,nands C.inputs 0 C.ops⟩

theorem Op.nands_shape (m k : Nat) (o : Op) : ∃ a b c, o.nands m k = [a,b,c] := by
  cases o <;> exact ⟨_,_,_,rfl⟩

theorem nands_length (m : Nat) : ∀ ops q, (nands m q ops).length = 3*ops.length := by
  intro ops
  induction ops with
  | nil => intro q; rfl
  | cons o rest ih =>
    intro q
    obtain ⟨a,b,c,h⟩ := o.nands_shape m (m+3*q)
    rw [nands, h, List.length_append, ih]; simp only [List.length_cons, List.length_nil]; omega

theorem newWire_lt {m q w : Nat} (h : w < m+q) : newWire m w < m+3*q := by
  unfold newWire; split <;> omega

theorem nands_ordered (m : Nat) : ∀ ops q, OrderedB (m+q) ops → Ordered (m+3*q) (nands m q ops) := by
  intro ops
  induction ops with
  | nil => intro q _; trivial
  | cons o rest ih =>
    intro q ⟨h1,h2⟩
    have h3 := ih (q+1) h2
    rw [show m+3*(q+1) = m+3*q+1+1+1 by omega] at h3
    cases o with
    | and i j =>
      have hi := newWire_lt h1.1; have hj := newWire_lt h1.2
      refine ⟨?_,?_,?_,h3⟩ <;> simp <;> omega
    | or i j =>
      have hi := newWire_lt h1.1; have hj := newWire_lt h1.2
      refine ⟨?_,?_,?_,h3⟩ <;> simp <;> omega
    | not i =>
      have hi := newWire_lt h1
      refine ⟨?_,?_,?_,h3⟩ <;> simp <;> omega
    | const b => cases b <;> refine ⟨?_,?_,?_,h3⟩ <;> simp <;> omega

theorem nands_eval (m : Nat) : ∀ ops q (val val' : Nat → Bool), OrderedB (m+q) ops →
    (∀ w, w < m+q → val' (newWire m w) = val w) → ∀ w, w < m+q+ops.length →
    eval (m+3*q) (nands m q ops) val' (newWire m w) = evalB (m+q) ops val w := by
  intro ops
  induction ops with
  | nil => intro q val val' _ h w hw; exact h w (by simpa using hw)
  | cons o rest ih =>
    intro q val val' ⟨h1,h2⟩ h w hw
    simp only [List.length_cons] at hw
    have key : ∀ v3 : Nat → Bool, (∀ i, i < m+3*q → v3 i = val' i) → v3 (m+3*q+2) = o.val val →
        ∀ w, w < m+(q+1) → v3 (newWire m w) = upd val (m+q) (o.val val) w := by
      intro v3 ha hb w hw
      unfold upd
      by_cases hh : w = m+q
      · rw [if_pos hh, hh, newWire, if_neg (by omega), show m+3*(m+q-m)+2 = m+3*q+2 by omega]; exact hb
      · rw [if_neg hh, ha _ (newWire_lt (by omega))]; exact h w (by omega)
    have go : ∀ a b c, o.nands m (m+3*q) = [a,b,c] →
        nand (upd (upd val' (m+3*q) (nand val' a)) (m+3*q+1) (nand (upd val' (m+3*q) (nand val' a)) b)) c
          = o.val val →
        eval (m+3*q) (nands m q (o::rest)) val' (newWire m w) = evalB (m+q) (o::rest) val w := by
      intro a b c he hv
      rw [nands, he, evalB]
      simp only [List.cons_append, List.nil_append, eval]
      refine ih (q+1) _ _ h2 (key _ (fun i hi => ?_) ?_) w (by omega)
      · unfold upd; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [upd, if_pos rfl]; exact hv
    cases o with
    | and i j =>
      refine go _ _ _ rfl ?_
      simp [nand, upd, Op.val, h i h1.1, h j h1.2]
    | or i j =>
      have hj := newWire_lt h1.2
      refine go _ _ _ rfl ?_
      simp [nand, upd, Op.val, h i h1.1, h j h1.2, show newWire m j ≠ m+3*q by omega]
    | not i =>
      have hi := newWire_lt h1
      refine go _ _ _ rfl ?_
      simp [nand, upd, Op.val, h i h1, show newWire m i ≠ m+3*q by omega, show newWire m i ≠ m+3*q+1 by omega]
    | const b =>
      refine go _ _ _ rfl ?_
      cases b <;> simp [nand, upd, Op.val]

theorem toNand_valid {C : BoolCircuit} (hC : C.Valid) : C.toNand.Valid := by
  refine ⟨nands_ordered C.inputs C.ops 0 hC.ordered,fun h => ?_⟩
  have h1 := nands_length C.inputs C.ops 0
  have h2 := List.length_pos_iff.2 hC.output
  rw [show nands C.inputs 0 C.ops = [] from h] at h1
  simp at h1; omega

theorem toNand_value {C : BoolCircuit} (hC : C.Valid) (x : List Bool) : C.toNand.value x = C.value x := by
  have h2 := List.length_pos_iff.2 hC.output
  have := nands_eval C.inputs C.ops 0 (fun i => x.getD i false) (fun i => x.getD i false) hC.ordered
    (fun w hw => by rw [newWire, if_pos (by omega)]) (C.inputs+C.ops.length-1) (by omega)
  unfold Circuit.value BoolCircuit.value Circuit.wires BoolCircuit.toNand
  rw [nands_length]
  rw [show newWire C.inputs (C.inputs+C.ops.length-1) = C.inputs+3*C.ops.length-1 by
    unfold newWire; rw [if_neg (by omega)]; omega] at this
  exact this

/-- **Main theorem for AND/OR/NOT circuits.** -/
theorem highway_iff_bool (C : BoolCircuit) (hC : C.Valid) (x : List Bool) :
    (Highway (compile C.toNand x) ↔ C.value x = true) ∧
    (EventuallyPeriodic (compile C.toNand x) ↔ C.value x = true) := by
  have := highway_iff_value C.toNand (toNand_valid hC) x
  rwa [toNand_value hC] at this

end AntCircuit
