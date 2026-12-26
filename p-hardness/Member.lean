import Eval
/-! The machine of `Eval` gives the value of the circuit, in polynomial time. -/
namespace Turing.Eval
open AntCircuit LogSpaceModel Turing

section
variable (w : List Bool)
def size : Nat := nIn w+nGate w
/-- data bit number `d` -/
def bit (d : Nat) : Bool := w.getD (size w+1+d) false
/-- the values of all wires of the circuit described by `w` -/
def vals : Nat → Bool := eval (nIn w) (circuitOf w).gates fun i => (inputOf w).getD i false
/-- all wires below `i` that gate `q` reads are true -/
def acc (q i : Nat) : Bool := decide (∀ p, p < i → bit w (nIn w+(q*size w+p)) = true → vals w p = true)
def last : Nat := nIn w+nGate w*size w
/-- time for one unit of work -/
def unit : Nat := 2*(size w+last w)+3

theorem gate_pos : 0 < nGate w := Nat.succ_pos _
theorem cvp_vals : CVP w ↔ vals w (size w-1) = true := by
  have h : (circuitOf w).wires = size w := by unfold Circuit.wires; rw [gates_length]; rfl
  unfold CVP Circuit.value; rw [h]; exact Iff.rfl
theorem vals_input {i : Nat} (h : i < nIn w) : vals w i = bit w i := by
  have h1 : vals w i = (inputOf w).getD i false := eval_old _ _ _ _ h
  rw [h1, inputOf, tab_getD _ h]; unfold bit xPos size; rfl
theorem vals_gate {q : Nat} (h : q < nGate w) : vals w (nIn w+q) = !acc w q (nIn w+q) := by
  have hq : q < (circuitOf w).gates.length := by rw [gates_length]; exact h
  have h1 : vals w (nIn w+q) = nand (vals w) (circuitOf w).gates[q] :=
    eval_gate (circuitOf w).gates (nIn w) _ (circuitOf_valid w).ordered q hq
  rw [h1]
  unfold nand acc
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  have hm : ∀ p, p ∈ (circuitOf w).gates[q] ↔ p < nIn w+q ∧ bit w (nIn w+(q*size w+p)) = true := by
    intro p
    have h2 := mem_gate w p q
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at h2
    refine h2.trans ⟨fun h3 => ⟨h3.2.1,?_⟩,fun h3 => ⟨h,h3.1,?_⟩⟩
    · unfold bit size; rw [← h3.2.2]; unfold xPos; congr 1; omega
    · rw [← h3.2]; unfold bit size xPos; congr 1; omega
  exact ⟨fun h2 p h3 h4 => h2 p ((hm p).2 ⟨h3,h4⟩),fun h2 p h3 => h2 p ((hm p).1 h3).1 ((hm p).1 h3).2⟩
theorem acc_zero (q : Nat) : acc w q 0 = true := decide_eq_true fun p h => absurd h (Nat.not_lt_zero p)
theorem acc_succ (q i : Nat) :
    acc w q (i+1) = (acc w q i && !(bit w (nIn w+(q*size w+i)) && !vals w i)) := by
  rw [Bool.eq_iff_iff]
  unfold acc
  rw [decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun p hp => h p (by omega),?_⟩
    have := h i (by omega)
    revert this
    cases bit w (nIn w+(q*size w+i)) <;> cases vals w i <;> simp
  · rintro ⟨h1,h2⟩ p hp hb
    by_cases e : p = i
    · subst e; rw [hb] at h2; simpa using h2
    · exact h1 p (by omega) hb

/-- the wires while the inputs are loaded, and while the gates are evaluated -/
def showL (i k : Nat) : Sym := if k < i then .val (vals w k) else if k < nIn w then .inp else .gate
def showR (q k : Nat) : Sym := if k < nIn w+q then .val (vals w k) else .gate

theorem plainL (i k : Nat) : plain (showL w i k) = true := by unfold showL; (repeat' split) <;> rfl
theorem plainR (q k : Nat) : plain (showR w q k) = true := by unfold showR; split <;> rfl
theorem show_eq : showL w (nIn w) = showR w 0 := by
  funext k; unfold showL showR; by_cases h : k < nIn w
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg h, if_neg (by omega)]

/-- within `k` units of work the machine is in a configuration with `P` -/
def To (k : Nat) (P : Config M → Prop) (c : Config M) : Prop := ∃ t, t ≤ k*unit w ∧ P (M.run t c)
variable {w}
theorem To.now {P c} (h : P c) : To w 0 P c := ⟨0,Nat.zero_le _,h⟩
theorem To.trans {a b P Q c} (h : To w a P c) (g : ∀ c, P c → To w b Q c) : To w (a+b) Q c := by
  obtain ⟨t,h1,h2⟩ := h
  obtain ⟨s,h3,h4⟩ := g _ h2
  refine ⟨t+s,by rw [Nat.add_mul]; omega,?_⟩
  rw [M.run_add]; exact h4
theorem To.of {P c t} (h1 : t ≤ unit w) (h : P (M.run t c)) : To w 1 P c := ⟨t,by omega,h⟩

variable {V : Nat → Sym} {d : Nat}
theorem one_bit {q q' : St} {m : Mode} {mk s : Sym} {i : Nat} {c : Config M} (H : Is w (size w) V d q i c)
    (hV : ∀ i, i < size w → plain (V i) = true) (hi : i < size w) (hd : d ≤ last w)
    (h1 : rule q (V i) = some (.fetch m,mk,.right)) (h2 : rule (.back m (bit w d)) mk = some (q',s,.right)) :
    To w 1 (Is w (size w) (upd V i s) (d+1) q' ((i+1:Nat):Int)) c := by
  obtain ⟨t,h3,h4⟩ := cycle H hV hi h1 h2
  exact To.of (by unfold unit; omega) h4
theorem turn_back {q : St} {i : Nat} {c : Config M} {s : Sym} (H : Is w (size w) V d q i c)
    (hV : ∀ i, i < size w → plain (V i) = true) (hi : i ≤ size w)
    (hs : c.tape i = s) (h : rule q s = some (.rewind true,s,.left)) :
    To w 1 (Is w (size w) V d (.at_ (.row true)) ((0:Nat):Int)) c := by
  refine To.of (t := 1+(i+1)) (by unfold unit; omega) ?_
  rw [M.run_add]
  exact rewind (turn H hs h) hV hi

/-! ### Loading the inputs -/
theorem load {c : Config M} (H : Is w (size w) (showL w 0) 0 (.at_ .load) ((0:Nat):Int) c) :
    ∀ i, i ≤ nIn w → To w i (Is w (size w) (showL w i) i (.at_ .load) i) c
  | 0,_ => To.now H
  | i+1,h => (load H i (by omega)).trans fun c H => by
    have hN : size w = nIn w+nGate w := rfl
    have hv : showL w i i = .inp := by unfold showL; rw [if_neg (by omega), if_pos (by omega)]
    have := one_bit H (fun k _ => plainL w i k) (by omega) (by unfold last; omega)
      (m := .load) (mk := .inpM) (q' := .at_ .load) (s := .val (bit w i)) (by rw [hv]; rfl) rfl
    have e : upd (showL w i) i (.val (bit w i)) = showL w (i+1) := by
      funext k; unfold upd showL
      by_cases h1 : k = i
      · subst h1; rw [if_pos rfl, if_pos (by omega), vals_input w (by omega)]
      · rw [if_neg h1]
        by_cases h2 : k < i
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (show ¬ k < i+1 by omega)]
    rwa [e] at this

/-! ### One row -/
/-- ready for gate `q` -/
def Row (w : List Bool) (q : Nat) : Config M → Prop :=
  Is w (size w) (showR w q) (nIn w+(q*size w+0)) (.at_ (.row true)) ((0:Nat):Int)

theorem data_le {q i : Nat} (hq : q < nGate w) (hi : i < size w) : nIn w+(q*size w+i) ≤ last w := by
  have := mix_lt hq hi; unfold last; omega

theorem read_row {q : Nat} (hq : q < nGate w) {c : Config M} (H : Row w q c) : ∀ i, i ≤ nIn w+q →
    To w i (Is w (size w) (showR w q) (nIn w+(q*size w+i)) (.at_ (.row (acc w q i))) i) c
  | 0,_ => by rw [acc_zero]; exact To.now H
  | i+1,h => (read_row hq H i (by omega)).trans fun c H => by
    have hN : size w = nIn w+nGate w := rfl
    have hv : showR w q i = .val (vals w i) := by unfold showR; rw [if_pos (by omega)]
    have := one_bit H (fun k _ => plainR w q k) (by omega) (data_le hq (by omega))
      (m := .row (acc w q i)) (mk := .valM (vals w i)) (s := .val (vals w i)) (by rw [hv]; rfl) rfl
    have e : upd (showR w q) i (.val (vals w i)) = showR w q := by
      funext k; unfold upd; by_cases h1 : k = i
      · rw [if_pos h1, h1, hv]
      · rw [if_neg h1]
    rw [e, ← acc_succ] at this
    exact this

theorem write_gate {q : Nat} (hq : q < nGate w) {c : Config M}
    (H : Is w (size w) (showR w q) (nIn w+(q*size w+(nIn w+q))) (.at_ (.row (acc w q (nIn w+q))))
      ((nIn w+q:Nat):Int) c) :
    To w 1 (Is w (size w) (showR w (q+1)) (nIn w+(q*size w+(nIn w+q+1))) (.done (vals w (nIn w+q)))
      ((nIn w+q+1:Nat):Int)) c := by
  have hN : size w = nIn w+nGate w := rfl
  have hv : showR w q (nIn w+q) = .gate := by unfold showR; rw [if_neg (by omega)]
  have := one_bit H (fun k _ => plainR w q k) (by omega) (data_le hq (by omega))
    (m := .row (acc w q (nIn w+q))) (mk := .gateM) (by rw [hv]; rfl) rfl
  have e : upd (showR w q) (nIn w+q) (.val (!acc w q (nIn w+q))) = showR w (q+1) := by
    rw [← vals_gate w hq]
    funext k; unfold upd showR; by_cases h1 : k = nIn w+q
    · rw [if_pos h1, if_pos (by omega), h1]
    · rw [if_neg h1]
      by_cases h2 : k < nIn w+q
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]
  rw [e, ← vals_gate w hq] at this
  exact this

theorem skip_one {q i : Nat} {s : St} (hs : s = .at_ .skip ∨ ∃ b, s = .done b) (hq : q+1 < nGate w)
    (h1 : nIn w+q+1 ≤ i) (h2 : i < size w) {c : Config M}
    (H : Is w (size w) (showR w (q+1)) (nIn w+(q*size w+i)) s i c) :
    To w 1 (Is w (size w) (showR w (q+1)) (nIn w+(q*size w+(i+1))) (.at_ .skip) ((i+1:Nat):Int)) c := by
  have hv : showR w (q+1) i = .gate := by unfold showR; rw [if_neg (by omega)]
  have := one_bit H (fun k _ => plainR w (q+1) k) h2 (data_le (by omega) h2)
    (m := .skip) (mk := .gateM) (q' := .at_ .skip) (s := .gate)
    (by rw [hv]; rcases hs with rfl|⟨b,rfl⟩ <;> rfl) rfl
  have e : upd (showR w (q+1)) i .gate = showR w (q+1) := by
    funext k; unfold upd; by_cases h1 : k = i
    · rw [if_pos h1, h1, hv]
    · rw [if_neg h1]
  rw [e] at this
  exact this
theorem skip_row {q : Nat} (hq : q+1 < nGate w) : ∀ (n i : Nat), i+n = size w → nIn w+q+1 ≤ i → ∀ c : Config M,
    Is w (size w) (showR w (q+1)) (nIn w+(q*size w+i)) (.at_ .skip) i c →
    To w n (Is w (size w) (showR w (q+1)) (nIn w+(q*size w+size w)) (.at_ .skip) (size w)) c
  | 0,i,h,_,c,H => by obtain rfl : i = size w := by omega
                      exact To.now H
  | n+1,i,h,h1,c,H => by
    rw [Nat.add_comm]
    exact (skip_one (Or.inl rfl) hq h1 (by omega) H).trans fun c H =>
      skip_row hq n (i+1) (by omega) (by omega) c H

/-- the machine has halted with the right answer -/
def Answer (w : List Bool) (c : Config M) : Prop := M.Halted c ∧ (CVP w ↔ M.accept c.state = true)

/-- **All remaining gates.** -/
theorem rows : ∀ (r q : Nat), q+r+1 = nGate w → ∀ c : Config M, Row w q c →
    To w ((r+1)*(size w+1)) (Answer w) c := by
  intro r
  induction r with
  | zero =>
    intro q hq c H
    have hN : size w = nIn w+nGate w := rfl
    have h1 := ((read_row (by omega) H (nIn w+q) (Nat.le_refl _)).trans fun c H => write_gate (by omega) H).trans
      (b := 0) (Q := Answer w) fun c H => by
        refine To.now ⟨?_,?_⟩
        · have h2 := H.wall
          unfold TM.Halted
          rw [H.head, H.state, show nIn w+q+1 = size w by omega, h2]; rfl
        · rw [cvp_vals, H.state, show size w-1 = nIn w+q by omega]
          show _ ↔ decide (St.done (vals w (nIn w+q)) = .done true) = true
          cases vals w (nIn w+q) <;> decide
    obtain ⟨t,h2,h3⟩ := h1
    exact ⟨t,Nat.le_trans h2 (Nat.mul_le_mul_right _ (by omega)),h3⟩
  | succ r ih =>
    intro q hq c H
    have hN : size w = nIn w+nGate w := rfl
    have h1 := ((((read_row (by omega) H (nIn w+q) (Nat.le_refl _)).trans fun c H =>
      write_gate (by omega) H).trans fun c H =>
      skip_one (Or.inr ⟨_,rfl⟩) (by omega) (Nat.le_refl _) (by omega) H).trans fun c H =>
      skip_row (by omega) (size w-(nIn w+q+2)) (nIn w+q+1+1) (by omega) (by omega) c H).trans fun c H =>
      turn_back H (fun k _ => plainR w (q+1) k) (Nat.le_refl _) H.wall rfl
    have h2 := h1.trans fun c H => ih (q+1) (by omega) c (by
      unfold Row
      rwa [Nat.succ_mul q (size w)])
    obtain ⟨t,h3,h4⟩ := h2
    refine ⟨t,Nat.le_trans h3 (Nat.mul_le_mul_right _ ?_),h4⟩
    rw [Nat.succ_mul (r+1)]; omega

/-! ### The beginning -/

theorem init_raw (p : Nat) : (M.init w).tape p = raw w p := by
  show (if (0:Int) ≤ p ∧ (p:Int) < w.length then (if w.getD (p:Int).toNat false then Sym.one else .zero) else .blank) = _
  unfold raw
  by_cases h : p < w.length
  · rw [if_pos (by omega), if_pos h]; rfl
  · rw [if_neg (by omega), if_neg h]
theorem raw_one {p : Nat} (h : w.getD p false = true) : raw w p = .one := by
  have : p < w.length := by
    refine Nat.lt_of_not_le fun h1 => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1] at h; cases h
  unfold raw; rw [if_pos this, if_pos h]
theorem raw_not {p : Nat} (h : w.getD p false = false) : raw w p = .zero ∨ raw w p = .blank := by
  unfold raw; split
  · left; rw [h]; rfl
  · right; rfl

theorem prefix_bits (w : List Bool) : (∀ i, i < nIn w → w.getD i false = true) ∧ w.getD (nIn w) false = false ∧
    (∀ i, nIn w < i → i < size w → w.getD i false = true) ∧ w.getD (size w) false = false := by
  obtain ⟨h1,h2,-⟩ := ones_spec w 0
  obtain ⟨h3,h4,-⟩ := ones_spec w (nIn w+1)
  have hN : size w = nIn w+1+ones w (nIn w+1) := by unfold size nGate; omega
  refine ⟨fun i hi => by have := h1 i hi; rwa [Nat.zero_add] at this,by rwa [Nat.zero_add] at h2,
    fun i a b => ?_,by rw [hN]; exact h4⟩
  have := h3 (i-(nIn w+1)) (by omega)
  rwa [show nIn w+1+(i-(nIn w+1)) = i by omega] at this

/-- the two unary numbers are rewritten from left to right -/
theorem first (w : List Bool) : ∀ k, k ≤ size w → M.run k (M.init w) =
    ⟨if k ≤ nIn w then .startA else .startB,k,
      fun z => if 0 ≤ z ∧ z < (k:Int) then showL w 0 z.toNat else (M.init w).tape z⟩
  | 0,_ => by
    show M.init w = _
    have : (fun z : Int => if 0 ≤ z ∧ z < ((0:Nat):Int) then showL w 0 z.toNat else (M.init w).tape z) =
      (M.init w).tape := by funext z; rw [if_neg (by omega)]
    rw [this, if_pos (Nat.zero_le _)]; rfl
  | k+1,h => by
    obtain ⟨h1,h2,h3,-⟩ := prefix_bits w
    rw [M.run_succ, first w k (by omega)]
    have key : rule (if k ≤ nIn w then .startA else .startB) (raw w k) =
        some (if k+1 ≤ nIn w then .startA else .startB,showL w 0 k,.right) := by
      unfold showL
      rw [if_neg (Nat.not_lt_zero k)]
      rcases Nat.lt_trichotomy k (nIn w) with g|g|g
      · rw [if_pos (by omega), if_pos (by omega), if_pos g, raw_one (h1 k g)]; rfl
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        rcases raw_not (w := w) (p := k) (by rw [g]; exact h2) with e|e <;> rw [e] <;> rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), raw_one (h3 k g (by omega))]; rfl
    rw [step_eq (q := if k+1 ≤ nIn w then .startA else .startB) (s := showL w 0 k) (d := .right) (by
      show rule _ (if (0:Int) ≤ k ∧ (k:Int) < k then _ else (M.init w).tape k) = _
      rw [if_neg (show ¬ ((0:Int) ≤ k ∧ (k:Int) < k) by omega), init_raw]; exact key)]
    congr 1
    funext z
    show (if z = (k:Int) then showL w 0 k else if 0 ≤ z ∧ z < (k:Int) then showL w 0 z.toNat else
      (M.init w).tape z) = _
    by_cases g : z = k
    · rw [if_pos g, if_pos (by omega), g]; rfl
    · rw [if_neg g]
      by_cases g1 : 0 ≤ z ∧ z < (k:Int)
      · rw [if_pos g1, if_pos (by omega)]
      · rw [if_neg g1, if_neg (by omega)]

theorem start (w : List Bool) :
    To w 1 (Is w (size w) (showL w 0) 0 (.at_ .load) ((0:Nat):Int)) (M.init w) := by
  have hg := gate_pos w
  have hN : size w = nIn w+nGate w := rfl
  have h4 := (prefix_bits w).2.2.2
  refine To.of (t := size w+(1+(size w+1))) (by unfold unit; omega) ?_
  rw [M.run_add, first w _ (Nat.le_refl _), if_neg (by omega), M.run_add]
  refine rewind (k := false) (i := size w) ?_ (fun k _ => plainL w 0 k) (Nat.le_refl _)
  have e : M.run 1 (⟨.startB,size w,fun z => if 0 ≤ z ∧ z < ((size w:Nat):Int) then showL w 0 z.toNat else
      (M.init w).tape z⟩ : Config M) = ⟨.rewind false,(size w:Int)-1,fun z => if z = size w then .wall else
        if 0 ≤ z ∧ z < ((size w:Nat):Int) then showL w 0 z.toNat else (M.init w).tape z⟩ := by
    show M.step _ = _
    rw [step_eq (q := .rewind false) (s := .wall) (d := .left) (by
      show rule _ (if (0:Int) ≤ size w ∧ (size w:Int) < size w then _ else (M.init w).tape (size w)) = _
      rw [if_neg (by omega), init_raw]
      rcases raw_not h4 with e|e <;> rw [e] <;> rfl)]
    rfl
  rw [e]
  refine ⟨rfl,rfl,?_,fun i hi => ?_,?_,fun j hj => absurd hj (Nat.not_lt_zero j),fun j _ => ?_⟩
  · show (if (-1:Int) = size w then Sym.wall else if (0:Int) ≤ -1 ∧ (-1:Int) < size w then
      showL w 0 (-1:Int).toNat else (M.init w).tape (-1)) = _
    rw [if_neg (by omega), if_neg (by omega)]
    exact if_neg (t := if w.getD (-1:Int).toNat false then Sym.one else .zero)
      (show ¬ ((0:Int) ≤ -1 ∧ (-1:Int) < w.length) by omega)
  · show (if (i:Int) = size w then Sym.wall else if (0:Int) ≤ i ∧ (i:Int) < size w then showL w 0 i else
      (M.init w).tape i) = _
    exact (if_neg (by omega)).trans (if_pos (by omega))
  · show (if (size w:Int) = size w then _ else _) = _
    rw [if_pos rfl]
  · show (if ((size w+1+j:Nat):Int) = size w then Sym.wall else if (0:Int) ≤ ((size w+1+j:Nat):Int) ∧
      ((size w+1+j:Nat):Int) < size w then showL w 0 _ else (M.init w).tape ((size w+1+j:Nat):Int)) = _
    rw [if_neg (by omega), if_neg (by omega), init_raw]

/-! ### The whole run -/

theorem all (w : List Bool) : To w (1+nIn w+1+nGate w*(size w+1)) (Answer w) (M.init w) := by
  have hg := gate_pos w
  have hN : size w = nIn w+nGate w := rfl
  have h1 := (((start w).trans fun c H => load H (nIn w) (Nat.le_refl _)).trans fun c H =>
    turn_back H (fun k _ => plainL w _ k) (by omega) (s := .gate) (by
      rw [H.wire (nIn w) (by omega)]; unfold showL
      rw [if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)]) rfl).trans fun c H =>
    rows (nGate w-1) 0 (by omega) c (by
      unfold Row
      rw [show nIn w+(0*size w+0) = nIn w by omega, ← show_eq]; exact H)
  rwa [show nGate w-1+1 = nGate w by omega] at h1

theorem size_le (w : List Bool) : size w ≤ w.length+1 := by
  have h1 := (ones_spec w 0).2.2
  have h2 := (ones_spec w (nIn w+1)).2.2
  have h3 : nIn w = ones w 0 := rfl
  have h4 : size w = nIn w+(ones w (nIn w+1)+1) := rfl
  omega

theorem time_le (w : List Bool) : (1+nIn w+1+nGate w*(size w+1))*unit w ≤ (w.length+2)^8 := by
  have h1 := size_le w
  have h2 : size w = nIn w+nGate w := rfl
  unfold unit last
  generalize nIn w = m at *
  generalize nGate w = g at *
  generalize size w = N at *
  obtain ⟨z,hz⟩ : ∃ z, w.length+2 = z := ⟨_,rfl⟩
  rw [hz]
  have z2 : 2 ≤ z := by omega
  have a1 : g*(N+1) ≤ z*z := Nat.mul_le_mul (by omega) (by omega)
  have a2 : g*N ≤ z*z := Nat.mul_le_mul (by omega) (by omega)
  have a3 : 2*z ≤ z*z := Nat.mul_le_mul_right z z2
  have a4 : 2*(z*z) ≤ z*(z*z) := Nat.mul_le_mul_right _ z2
  have a5 : 2*(z*(z*z)) ≤ z*(z*(z*z)) := Nat.mul_le_mul_right _ z2
  have a6 : 2*(z*(z*(z*z))) ≤ z*(z*(z*(z*z))) := Nat.mul_le_mul_right _ z2
  have e : z^8 = (z*(z*z))*(z*(z*(z*(z*z)))) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [e]
  exact Nat.mul_le_mul (by omega) (by omega)
end
end Turing.Eval

namespace Turing
open AntCircuit
/-- **The circuit value problem is in P.** -/
theorem cvp_polytime : PolyTime CVP := by
  refine ⟨Eval.M,8,fun w => ?_⟩
  obtain ⟨t,h1,h2,h3⟩ := Eval.all w
  exact ⟨t,Nat.le_trans h1 (Eval.time_le w),h2,h3⟩

/-- **The circuit value problem is P-complete.** -/
theorem cvp_pcomplete : PComplete CVP := ⟨cvp_polytime,cvp_hard⟩
end Turing
