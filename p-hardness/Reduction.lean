import Cells
import Boolean
/-! **The reduction**: a function computed in logarithmic space that turns a word describing a circuit and its
input into a word describing a finite board, such that the ant on that board ends in the highway exactly
when the circuit has the value true.  Every word describes a circuit and every word describes a board, so
there are no malformed words. -/
namespace AntCircuit
open Langton Switch12 LogSpaceModel

/-! ### Boards as words -/

/-- heading from two bits: the first says "along x", the second "in the positive direction" -/
def aimX (b d : Bool) : Int := if b then (if d then 1 else -1) else 0
def aimY (b d : Bool) : Int := if b then 0 else (if d then 1 else -1)

/-- **The board described by a word.**  The word starts with three numbers `r`, `p`, `q` in unary (ones,
then a zero), then two bits for the heading, then the colours (1 = black) of the square `|x| ≤ r`, `|y| ≤ r`,
column after column.  All cells outside the square are white; the ant stands at `(p-r, q-r)`.
Missing bits count as 0. -/
def boardOf (v : List Bool) : State :=
  let r := ones v 0
  let p := ones v (r+1)
  let q := ones v (r+p+2)
  let s := r+p+q+3
  ⟨fun a c => !decide (Far r a c) && v.getD (s+2+((a+r).toNat*(2*r+1)+(c+r).toNat)) false,
    (p:Int)-(r:Int),(q:Int)-(r:Int),
    aimX (v.getD s false) (v.getD (s+1) false),aimY (v.getD s false) (v.getD (s+1) false)⟩

theorem boardOf_supported (v : List Bool) : Supported (boardOf v) := by
  refine ⟨squarePoints (ones v 0),fun a c h => mem_squarePoints _ _ _ fun hf => ?_⟩
  simp [boardOf, hf] at h

theorem boardOf_eq {v : List Bool} {r p q : Nat} (h1 : ones v 0 = r) (h2 : ones v (r+1) = p)
    (h3 : ones v (r+p+2) = q) : boardOf v =
    ⟨fun a c => !decide (Far r a c) &&
        v.getD (r+p+q+3+2+((a+r).toNat*(2*r+1)+(c+r).toNat)) false,
      (p:Int)-(r:Int),(q:Int)-(r:Int),
      aimX (v.getD (r+p+q+3) false) (v.getD (r+p+q+3+1) false),
      aimY (v.getD (r+p+q+3) false) (v.getD (r+p+q+3+1) false)⟩ := by
  subst h1; subst h2; subst h3; rfl

/-- the five parts of a board word -/
def boardWord (r p q : Nat) (b d : Bool) (f : Nat → Bool) : List Bool :=
  un r++(un p++(un q++(tab 2 (fun i => if i = 0 then b else d)++tab ((2*r+1)*(2*r+1)) f)))

theorem boardWord_read (r p q : Nat) (b d : Bool) (f : Nat → Bool) :
    ones (boardWord r p q b d f) 0 = r ∧ ones (boardWord r p q b d f) (r+1) = p ∧
    ones (boardWord r p q b d f) (r+p+2) = q ∧ (boardWord r p q b d f).getD (r+p+q+3) false = b ∧
    (boardWord r p q b d f).getD (r+p+q+3+1) false = d ∧
    ∀ i, i < (2*r+1)*(2*r+1) → (boardWord r p q b d f).getD (r+p+q+3+2+i) false = f i := by
  have l2 : (un r++un p).length = r+p+2 := by rw [List.length_append, un_length, un_length]; omega
  have l3 : (un r++(un p++un q)).length = r+p+q+3 := by
    rw [List.length_append, List.length_append, un_length, un_length, un_length]; omega
  have g : ∀ i, (boardWord r p q b d f).getD (r+p+q+3+i) false =
      (tab 2 (fun i => if i = 0 then b else d)++tab ((2*r+1)*(2*r+1)) f).getD i false := by
    intro i
    have h := getD_right (un r++(un p++un q))
      (tab 2 (fun i => if i = 0 then b else d)++tab ((2*r+1)*(2*r+1)) f) i
    rw [l3, List.append_assoc, List.append_assoc] at h
    exact h
  refine ⟨?_,?_,?_,?_,?_,fun i hi => ?_⟩
  · have h := ones_un [] r (un p++(un q++(tab 2 (fun i => if i = 0 then b else d)++
      tab ((2*r+1)*(2*r+1)) f)))
    rw [List.nil_append, List.length_nil] at h
    exact h
  · have h := ones_un (un r) p (un q++(tab 2 (fun i => if i = 0 then b else d)++
      tab ((2*r+1)*(2*r+1)) f))
    rw [un_length] at h
    exact h
  · have h := ones_un (un r++un p) q (tab 2 (fun i => if i = 0 then b else d)++
      tab ((2*r+1)*(2*r+1)) f)
    rw [l2, List.append_assoc] at h
    exact h
  · exact (g 0).trans ((getD_left _ _ (by rw [tab_length]; omega)).trans
      ((tab_getD _ (by omega)).trans (if_pos rfl)))
  · exact (g 1).trans ((getD_left _ _ (by rw [tab_length]; omega)).trans
      ((tab_getD _ (by omega)).trans (if_neg (by decide))))
  · have h := getD_right (tab 2 (fun i => if i = 0 then b else d)) (tab ((2*r+1)*(2*r+1)) f) i
    rw [tab_length] at h
    rw [Nat.add_assoc (r+p+q+3), g]
    exact h.trans (tab_getD _ hi)

theorem index_lt {n a b : Nat} (ha : a < n) (hb : b < n) : a*n+b < n*n := by
  have h1 : (a+1)*n ≤ n*n := Nat.mul_le_mul_right n ha
  have h2 : (a+1)*n = a*n+n := Nat.succ_mul a n
  omega
theorem index_div {n a b : Nat} (hb : b < n) : (a*n+b)/n = a ∧ (a*n+b)%n = b := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb]
  exact ⟨Nat.zero_add a,rfl⟩

/-- the word of the board `s`, cut out along the square of radius `r` -/
def stateWord (r : Nat) (s : State) (b d : Bool) : List Bool :=
  boardWord r (s.x+(r:Int)).toNat (s.y+(r:Int)).toNat b d fun i =>
    s.black (((i/(2*r+1):Nat):Int)-(r:Int)) (((i%(2*r+1):Nat):Int)-(r:Int))

/-- **Writing a board and reading it back**: nothing is lost if `s` is white outside the square. -/
theorem boardOf_stateWord {r : Nat} {s : State} {b d : Bool}
    (hf : ∀ a c, Far r a c → s.black a c = false) (hx : 0 ≤ s.x+(r:Int)) (hy : 0 ≤ s.y+(r:Int))
    (hdx : s.dx = aimX b d) (hdy : s.dy = aimY b d) : boardOf (stateWord r s b d) = s := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := boardWord_read r (s.x+(r:Int)).toNat (s.y+(r:Int)).toNat b d
    fun i => s.black (((i/(2*r+1):Nat):Int)-(r:Int)) (((i%(2*r+1):Nat):Int)-(r:Int))
  rw [stateWord, boardOf_eq h1 h2 h3, h4, h5]
  refine state_ext (funext fun a => funext fun c => ?_) ?_
  · show (!decide (Far r a c) && List.getD _ _ false) = s.black a c
    by_cases h : Far r a c
    · rw [hf a c h]; simp [h]
    · have h' := h
      unfold Far at h'
      have hi := index_lt (n := 2*r+1) (a := (a+(r:Int)).toNat) (b := (c+(r:Int)).toNat)
        (by omega) (by omega)
      have hd := index_div (n := 2*r+1) (a := (a+(r:Int)).toNat) (b := (c+(r:Int)).toNat) (by omega)
      rw [h6 _ hi, hd.1, hd.2, decide_eq_false h, Bool.not_false, Bool.true_and]
      congr 1 <;> omega
  · show ((((s.x+(r:Int)).toNat:Int)-(r:Int),((s.y+(r:Int)).toNat:Int)-(r:Int),aimX b d,aimY b d) :
      Int × Int × Int × Int) = (s.x,s.y,s.dx,s.dy)
    rw [hdx, hdy]
    exact pose_eq (by omega) (by omega)

theorem bounded (l : List (Int × Int)) : ∃ r : Nat, ∀ e ∈ l,
    -(r:Int) ≤ e.1 ∧ e.1 ≤ r ∧ -(r:Int) ≤ e.2 ∧ e.2 ≤ r := by
  induction l with
  | nil => exact ⟨0,fun e he => absurd he (by simp)⟩
  | cons e l ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨r+e.1.natAbs+e.2.natAbs,fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with h1|h1
    · subst h1; omega
    · have := h f h1; omega

/-- **Every finite board has a word**: finitely many black cells, the ant anywhere, any of the four headings. -/
theorem every_board (s : State) (hs : Supported s)
    (hd : (s.dx = 0 ∧ (s.dy = 1 ∨ s.dy = -1)) ∨ ((s.dx = 1 ∨ s.dx = -1) ∧ s.dy = 0)) :
    ∃ v, boardOf v = s := by
  obtain ⟨b,d,h1,h2⟩ : ∃ b d, s.dx = aimX b d ∧ s.dy = aimY b d := by
    rcases hd with ⟨h1,h2|h2⟩|⟨h1|h1,h2⟩
    · exact ⟨false,true,h1,h2⟩
    · exact ⟨false,false,h1,h2⟩
    · exact ⟨true,true,h1,h2⟩
    · exact ⟨true,false,h1,h2⟩
  obtain ⟨l,hl⟩ := hs
  obtain ⟨r,hr⟩ := bounded l
  refine ⟨stateWord (r+s.x.natAbs+s.y.natAbs) s b d,
    boardOf_stateWord (fun a c h => ?_) (by omega) (by omega) h1 h2⟩
  rw [Bool.eq_false_iff]
  intro hb
  have h3 := hr _ (hl a c hb)
  unfold Far at h
  simp only at h3
  omega

/-! ### The word of a compiled board is computed in logarithmic space -/

/-- all black cells of `compile C x` lie in the square of this radius -/
def half (C : Circuit) : Nat := 4*C.size+37

theorem compile_white (C : Circuit) (x : List Bool) {a c : Int} (h : Far (half C) a c) :
    (compile C x).black a c = false := by
  have h0 : radius C.size = 28+4*(C.size:Int) := rfl
  have h1 : Far (radius C.size) a c := by unfold Far half at *; omega
  have h2 : (compile C x).black a c = (cutState C.size).black a c := by
    simp only [compile, board, if_pos h1]
  rw [h2, Bool.eq_false_iff]
  exact fun hb => cut_ring _ a c h1 hb (by unfold Far half at *; omega)

def compileWord (C : Circuit) (x : List Bool) : List Bool := stateWord (half C) (compile C x) true false

theorem boardOf_compileWord (C : Circuit) (x : List Bool) : boardOf (compileWord C x) = compile C x := by
  refine boardOf_stateWord (r := half C) (s := compile C x) (b := true) (d := false)
    (fun a c h => compile_white C x h) ?_ ?_ rfl rfl
  · show (0:Int) ≤ 0+(half C:Int); omega
  · show (0:Int) ≤ 34*(C.gates.length:Int)+5+(half C:Int); omega

/-- **The compiler runs in logarithmic space**, for every way of describing circuits by words in which the
four basic questions about a circuit are answered by expressions. -/
theorem compileWord_logspace {C : List Bool → Circuit} {x : List Bool → List Bool}
    (hi : Fn fun w _ => (C w).inputs) (hg : Fn fun w _ => (C w).gates.length)
    (hx : ∀ p, Fn p → Cond fun w v => (x w).getD (p w v) false = true)
    (hm : ∀ p q, Fn p → Fn q → Cond fun w v => p w v ∈ (C w).gates.getD (q w v) []) :
    LogSpace fun w => compileWord (C w) (x w) := by
  have hN : Fn fun w _ => (C w).wires := hi.add hg
  have hr : Fn fun w _ => half (C w) := by unfold half Circuit.size; is_expr
  have h2 : Fn fun w _ => 2*half (C w)+1 := by is_expr
  have hd : Fn fun w v => v/(2*half (C w)+1) := Fn.div Fn.var h2 fun _ _ => by omega
  have hq : Fn fun w v => v%(2*half (C w)+1) := Fn.mod Fn.var h2 fun _ _ => by omega
  have hp : Fn fun w _ => ((compile (C w) (x w)).x+(half (C w):Int)).toNat :=
    hr.congr fun w _ => by show ((0:Int)+(half (C w):Int)).toNat = half (C w); omega
  have hs : Fn fun w _ => ((compile (C w) (x w)).y+(half (C w):Int)).toNat := by
    show Fn fun w _ => (34*((C w).gates.length:Int)+5+(half (C w):Int)).toNat
    is_expr
  have hc : Cond fun w v => (compile (C w) (x w)).black
      (((v/(2*half (C w)+1):Nat):Int)-(half (C w):Int))
      (((v%(2*half (C w)+1):Nat):Int)-(half (C w):Int)) = true :=
    cond_compile hi hg hx hm (by is_expr) (by is_expr)
  have hb : Cond fun _ v => (if v = 0 then true else false) = true :=
    Cond.colour (Cond.eq Fn.var (Fn.const 0)) (Cond.const _) (Cond.const _)
  exact Writes.logspace (Writes.append (Writes.un hr) (Writes.append (Writes.un hp) (Writes.append
    (Writes.un hs) (Writes.append (Writes.tab (Fn.const 2) hb) (Writes.tab (h2.mul h2) hc)))))

/-! ### Circuits as words -/

/-- number of inputs, number of gates, and the place of the first input bit -/
def nIn (w : List Bool) : Nat := ones w 0
def nGate (w : List Bool) : Nat := ones w (nIn w+1)+1
def xPos (w : List Bool) : Nat := nIn w+nGate w+1

/-- gate `q` reads wire `i` when bit `i` of row `q` is 1; only earlier wires count -/
def gateOf (w : List Bool) (q : Nat) : Gate :=
  (List.range (nIn w+q)).filter fun i => w.getD (xPos w+nIn w+(q*(nIn w+nGate w)+i)) false

/-- **The circuit described by a word**, and its input.  The word starts with `m` and `g-1` in unary; then come
the `m` input bits; then a table of `g` rows with `m+g` bits each: bit `i` of row `q` says whether gate `q`
(a NAND gate that writes wire `m+q`) reads wire `i`.  Missing bits count as 0. -/
def circuitOf (w : List Bool) : Circuit := ⟨nIn w,(List.range (nGate w)).map (gateOf w)⟩
def inputOf (w : List Bool) : List Bool := tab (nIn w) fun i => w.getD (xPos w+i) false

theorem gates_length (w : List Bool) : (circuitOf w).gates.length = nGate w := by simp [circuitOf]

theorem circuitOf_valid (w : List Bool) : (circuitOf w).Valid := by
  constructor
  · show Ordered (nIn w) ((List.range (nGate w)).map (gateOf w))
    rw [ordered_iff]
    intro q hq u hu
    simp only [List.getElem_map, List.getElem_range] at hu
    exact List.mem_range.1 (List.mem_filter.1 hu).1
  · intro h
    have h1 := gates_length w
    rw [h] at h1
    simp [nGate] at h1

theorem mem_gate (w : List Bool) (p q : Nat) : p ∈ (circuitOf w).gates.getD q [] ↔
    q < nGate w ∧ p < nIn w+q ∧ w.getD (xPos w+nIn w+(q*(nIn w+nGate w)+p)) false = true := by
  show p ∈ ((List.range (nGate w)).map (gateOf w)).getD q [] ↔ _
  rw [getD_map_range]
  by_cases h : q < nGate w
  · rw [if_pos h, gateOf, List.mem_filter, List.mem_range]
    exact ⟨fun h1 => ⟨h,h1⟩,fun h1 => h1.2⟩
  · rw [if_neg h]; simp [h]

theorem mem_input (w : List Bool) (p : Nat) : (inputOf w).getD p false = true ↔
    p < nIn w ∧ w.getD (xPos w+p) false = true := by
  show ((List.range (nIn w)).map fun i => w.getD (xPos w+i) false).getD p false = true ↔ _
  rw [getD_map_range]
  by_cases h : p < nIn w
  · rw [if_pos h]; exact ⟨fun h1 => ⟨h,h1⟩,fun h1 => h1.2⟩
  · rw [if_neg h]; simp [h]

/-! ### The two problems and the reduction -/

/-- **The circuit value problem**: does the circuit described by the word have the value true? -/
def CVP (w : List Bool) : Prop := (circuitOf w).value (inputOf w) = true
/-- **The highway problem**: does the ant on the finite board described by the word end in the highway? -/
def HighwayProblem (v : List Bool) : Prop := Highway (boardOf v)
/-- the same question for turns of any period -/
def PeriodicProblem (v : List Bool) : Prop := EventuallyPeriodic (boardOf v)

/-- the transformation of words -/
def reduce (w : List Bool) : List Bool := compileWord (circuitOf w) (inputOf w)

/-- **The transformation is computed in logarithmic space.** -/
theorem reduce_logspace : LogSpace reduce := by
  have hi : Fn fun w _ => nIn w := (Fn.const 0).ones
  have hg : Fn fun w _ => nGate w := ((hi.add (Fn.const 1)).ones).add (Fn.const 1)
  have hx : Fn fun w _ => xPos w := (hi.add hg).add (Fn.const 1)
  exact compileWord_logspace (C := circuitOf) (x := inputOf) hi (hg.congr fun w _ => gates_length w)
    (fun p hp => ((Cond.lt hp hi).and (Cond.bit (hx.add hp))).congr fun w v => mem_input w (p w v))
    (fun p q hp hq => ((Cond.lt hq hg).and ((Cond.lt hp (hi.add hq)).and
      (Cond.bit ((hx.add hi).add ((hq.mul (hi.add hg)).add hp))))).congr fun w v =>
        mem_gate w (p w v) (q w v))

/-- the board described by the new word is the compiled board -/
theorem boardOf_reduce (w : List Bool) : boardOf (reduce w) = compile (circuitOf w) (inputOf w) :=
  boardOf_compileWord _ _

/-- **The transformation keeps the answer**, for every word. -/
theorem reduce_correct (w : List Bool) :
    (CVP w ↔ HighwayProblem (reduce w)) ∧ (CVP w ↔ PeriodicProblem (reduce w)) := by
  have h := highway_iff_value (circuitOf w) (circuitOf_valid w) (inputOf w)
  unfold HighwayProblem PeriodicProblem
  rw [boardOf_reduce]
  exact ⟨h.1.symm,h.2.symm⟩

/-- **Main theorem.**  The circuit value problem reduces to the highway problem of Langton's ant on finite
boards, by a function computed in logarithmic space. -/
theorem cvp_reduces_to_highway : Reduces CVP HighwayProblem :=
  ⟨reduce,reduce_logspace,fun w => (reduce_correct w).1⟩
theorem cvp_reduces_to_periodic : Reduces CVP PeriodicProblem :=
  ⟨reduce,reduce_logspace,fun w => (reduce_correct w).2⟩

/-! ### Every circuit has a word -/

/-- the value depends only on the sets of wires that the gates read -/
theorem eval_same {gs gs' : List Gate} {k : Nat} {val val' : Nat → Bool} (h1 : Ordered k gs)
    (h2 : Ordered k gs') (hl : gs.length = gs'.length) (hv : ∀ i, i < k → val i = val' i)
    (hm : ∀ q, q < gs.length → ∀ i, i ∈ gs.getD q [] ↔ i ∈ gs'.getD q []) :
    ∀ i, i < k+gs.length → eval k gs val i = eval k gs' val' i := by
  have get : ∀ (l : List Gate) (q : Nat) (h : q < l.length), l.getD q [] = l[q] := fun l q h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h : i < k
    · rw [eval_old _ _ _ _ h, eval_old _ _ _ _ h]; exact hv i h
    · obtain ⟨q,rfl⟩ : ∃ q, i = k+q := ⟨i-k,by omega⟩
      have hq : q < gs.length := by omega
      have hq' : q < gs'.length := by omega
      have hm := hm q hq
      rw [get gs q hq, get gs' q hq'] at hm
      have hs : ∀ u, u ∈ gs[q] → eval k gs val u = eval k gs' val' u := fun u hu => by
        have := (ordered_iff gs k).1 h1 q hq u hu
        exact ih u (by omega) (by omega)
      rw [eval_gate gs k val h1 q hq, eval_gate gs' k val' h2 q hq']
      unfold nand
      congr 1
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun h u hu => (hs u ((hm u).2 hu)).symm.trans (h u ((hm u).2 hu)),
        fun h u hu => (hs u hu).trans (h u ((hm u).1 hu))⟩

/-- the word of a circuit and an input -/
def circuitWord (C : Circuit) (x : List Bool) : List Bool :=
  un C.inputs++(un (C.gates.length-1)++(tab C.inputs (fun i => x.getD i false)++
    tab (C.gates.length*C.wires) fun i => decide (i%C.wires ∈ C.gates.getD (i/C.wires) [])))

theorem circuitWord_read {C : Circuit} (hC : C.gates ≠ []) (x : List Bool) :
    nIn (circuitWord C x) = C.inputs ∧ nGate (circuitWord C x) = C.gates.length ∧
    (∀ i, i < C.inputs → (circuitWord C x).getD (C.wires+1+i) false = x.getD i false) ∧
    ∀ q i, q < C.gates.length → i < C.wires →
      (circuitWord C x).getD (C.wires+1+C.inputs+(q*C.wires+i)) false =
        decide (i ∈ C.gates.getD q []) := by
  have h0 := List.length_pos_iff.2 hC
  have hw : C.wires = C.inputs+C.gates.length := rfl
  have l2 : (un C.inputs++un (C.gates.length-1)).length = C.wires+1 := by
    rw [List.length_append, un_length, un_length]; omega
  have g : ∀ i, (circuitWord C x).getD (C.wires+1+i) false =
      (tab C.inputs (fun i => x.getD i false)++tab (C.gates.length*C.wires) fun i =>
        decide (i%C.wires ∈ C.gates.getD (i/C.wires) [])).getD i false := by
    intro i
    have h := getD_right (un C.inputs++un (C.gates.length-1))
      (tab C.inputs (fun i => x.getD i false)++tab (C.gates.length*C.wires) fun i =>
        decide (i%C.wires ∈ C.gates.getD (i/C.wires) [])) i
    rw [l2, List.append_assoc] at h
    exact h
  have h1 : nIn (circuitWord C x) = C.inputs := by
    have h := ones_un [] C.inputs (un (C.gates.length-1)++(tab C.inputs (fun i => x.getD i false)++
      tab (C.gates.length*C.wires) fun i => decide (i%C.wires ∈ C.gates.getD (i/C.wires) [])))
    rw [List.nil_append, List.length_nil] at h
    exact h
  refine ⟨h1,?_,fun i hi => ?_,fun q i hq hi => ?_⟩
  · have h := ones_un (un C.inputs) (C.gates.length-1) (tab C.inputs (fun i => x.getD i false)++
      tab (C.gates.length*C.wires) fun i => decide (i%C.wires ∈ C.gates.getD (i/C.wires) []))
    rw [un_length] at h
    have h5 : ones (circuitWord C x) (C.inputs+1) = C.gates.length-1 := h
    unfold nGate
    rw [h1]
    omega
  · rw [g, getD_left _ _ (by rw [tab_length]; exact hi), tab_getD _ hi]
  · have h := getD_right (tab C.inputs (fun i => x.getD i false)) (tab (C.gates.length*C.wires) fun i =>
      decide (i%C.wires ∈ C.gates.getD (i/C.wires) [])) (q*C.wires+i)
    rw [tab_length] at h
    have hi2 : q*C.wires+i < C.gates.length*C.wires := by
      have h1 : (q+1)*C.wires ≤ C.gates.length*C.wires := Nat.mul_le_mul_right _ hq
      have h2 : (q+1)*C.wires = q*C.wires+C.wires := Nat.succ_mul _ _
      omega
    have hd := index_div (n := C.wires) (a := q) hi
    rw [Nat.add_assoc (C.wires+1), g, h, tab_getD _ hi2, hd.1, hd.2]

/-- **No circuit is missing**: every valid circuit with every input has a word, and `CVP` asks for its value. -/
theorem cvp_circuitWord {C : Circuit} (hC : C.Valid) (x : List Bool) :
    CVP (circuitWord C x) ↔ C.value x = true := by
  obtain ⟨h1,h2,h3,h4⟩ := circuitWord_read hC.output x
  generalize circuitWord C x = w at *
  have hv := circuitOf_valid w
  have h0 := List.length_pos_iff.2 hC.output
  have hw : C.wires = C.inputs+C.gates.length := rfl
  have hp : xPos w = C.wires+1 := by unfold xPos; omega
  have hn : (circuitOf w).inputs = C.inputs := h1
  have hl : (circuitOf w).gates.length = C.gates.length := (gates_length w).trans h2
  have hW : (circuitOf w).wires = C.wires := by unfold Circuit.wires; rw [hn, hl]
  have ho := hv.ordered
  rw [hn] at ho
  have key := eval_same (val := fun i => (inputOf w).getD i false) (val' := fun i => x.getD i false)
    ho hC.ordered hl
    (fun i hi => by
      show ((List.range (nIn w)).map fun i => w.getD (xPos w+i) false).getD i false = _
      rw [getD_map_range, h1, if_pos hi, hp, h3 i hi])
    (fun q hq i => by
      rw [hl] at hq
      rw [mem_gate, h1, h2, hp]
      constructor
      · rintro ⟨-,h5,h6⟩
        rw [← hw, h4 q i hq (by omega)] at h6
        exact of_decide_eq_true h6
      · intro h5
        have h6 := (ordered_iff C.gates C.inputs).1 hC.ordered q hq i
          (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at h5; exact h5)
        refine ⟨hq,h6,?_⟩
        rw [← hw, h4 q i hq (by omega)]
        exact decide_eq_true h5)
    (C.wires-1) (by omega)
  unfold CVP Circuit.value
  rw [hn, hW]
  rw [key]

/-- the same for circuits with AND, OR, NOT and constants, through their NAND form -/
theorem cvp_boolWord {C : BoolCircuit} (hC : C.Valid) (x : List Bool) :
    CVP (circuitWord C.toNand x) ↔ C.value x = true := by
  rw [cvp_circuitWord (toNand_valid hC), toNand_value hC]

end AntCircuit
