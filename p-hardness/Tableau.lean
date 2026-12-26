import Machine
import Reduction
/-! **From a Turing machine to a circuit.**

A machine that runs for `T` steps is written as a table: row `t` is the tape after `t` steps, cut to the
`W = 4T+5` cells around the start.  With `A` possible contents of a cell, the table is stored in wires
"after `t` steps, cell `p` has content `a`".  The content of a cell depends only on three cells of the row above,
so two layers of NAND gates per step are enough.  The cells near the two ends of a row are not computed
correctly (they miss a neighbour), but the error moves inward by only one cell per step and never reaches the
cells where the head can be. -/
namespace Turing
open AntCircuit LogSpaceModel

section
variable (M : TM) (T : Nat)

/-- cells in a row, triples of contents, gates for one step -/
def wide : Nat := 4*T+5
def trip : Nat := M.size*M.size*M.size
def layer : Nat := wide T*trip M+wide T*M.size

/-- the content that the triple number `τ` produces, as a number -/
def next (τ : Nat) : Nat :=
  M.code (M.local (M.cell (τ/(M.size*M.size))) (M.cell (τ/M.size%M.size)) (M.cell (τ%M.size)))
/-- the middle cell of the triple holds the head in an accepting state -/
def accepts (τ : Nat) : Bool :=
  match (M.cell (τ/M.size%M.size)).2 with
  | some q => M.accept q
  | none => false

/-- wire "after `t` steps, cell `p` has content `a`" -/
def wX (t p a : Nat) : Nat := t*layer M T+(p*M.size+a)
/-- wire "after `t` steps, the cells `p-1, p, p+1` are **not** the triple `τ`" -/
def wY (t p τ : Nat) : Nat := t*layer M T+wide T*M.size+(p*trip M+τ)

/-- **Does gate `q` read wire `i`?**  Row 0 is the input.  Each step has `W·A³` gates for the triples, then `W·A`
gates for the new row; one last gate asks for an accepting state among the middle cells. -/
def reads (q i : Nat) : Prop :=
  if q < (T+1)*layer M T then
    if q%layer M T < wide T*trip M then
      i = wX M T (q/layer M T) (q%layer M T/trip M-1) (q%layer M T%trip M/(M.size*M.size)) ∨
      i = wX M T (q/layer M T) (q%layer M T/trip M) (q%layer M T%trip M/M.size%M.size) ∨
      i = wX M T (q/layer M T) (q%layer M T/trip M+1) (q%layer M T%trip M%M.size)
    else
      wY M T (q/layer M T) ((q%layer M T-wide T*trip M)/M.size) 0 ≤ i ∧
      i-wY M T (q/layer M T) ((q%layer M T-wide T*trip M)/M.size) 0 < trip M ∧
      next M (i-wY M T (q/layer M T) ((q%layer M T-wide T*trip M)/M.size) 0) =
        (q%layer M T-wide T*trip M)%M.size
  else
    wY M T T 0 0 ≤ i ∧ T < (i-wY M T T 0 0)/trip M ∧ (i-wY M T T 0 0)/trip M ≤ 3*T+3 ∧
    accepts M ((i-wY M T T 0 0)%trip M) = true
instance (q i) : Decidable (reads M T q i) := by unfold reads; infer_instance

/-- **The circuit** for `T` steps of `M` -/
def tableau : Circuit := ⟨wide T*M.size,(List.range ((T+1)*layer M T+1)).map fun q =>
  (List.range (wide T*M.size+q)).filter fun i => decide (reads M T q i)⟩
/-- its input: the first row -/
def firstRow (w : List Bool) : List Bool := tab (wide T*M.size) fun v =>
  decide (M.code (cellAt (M.init w) (((v/M.size:Nat):Int)-((2*T+2:Nat):Int))) = v%M.size)

theorem tableau_gates : (tableau M T).gates.length = (T+1)*layer M T+1 := by simp [tableau]
theorem mem_tableau (q i : Nat) : i ∈ (tableau M T).gates.getD q [] ↔
    q < (T+1)*layer M T+1 ∧ i < wide T*M.size+q ∧ reads M T q i := by
  show i ∈ ((List.range ((T+1)*layer M T+1)).map _).getD q [] ↔ _
  rw [getD_map_range]
  by_cases h : q < (T+1)*layer M T+1
  · rw [if_pos h, List.mem_filter, List.mem_range, decide_eq_true_iff]
    exact ⟨fun h1 => ⟨h,h1⟩,fun h1 => h1.2⟩
  · rw [if_neg h]; simp [h]
theorem tableau_valid : (tableau M T).Valid := by
  constructor
  · rw [ordered_iff]
    intro q hq u hu
    have h : u ∈ (tableau M T).gates.getD q [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; exact hu
    exact ((mem_tableau M T q u).1 h).2.1
  · intro h
    have h1 := tableau_gates M T
    rw [h] at h1; simp at h1

/-- all wire values -/
def wires (w : List Bool) : Nat → Bool :=
  eval (wide T*M.size) (tableau M T).gates fun i => (firstRow M T w).getD i false

/-- a gate is true when one of the wires that it reads is false -/
theorem gate_true (w : List Bool) {q : Nat} (hq : q < (T+1)*layer M T+1) :
    wires M T w (wide T*M.size+q) = true ↔
      ∃ i, i < wide T*M.size+q ∧ reads M T q i ∧ wires M T w i = false := by
  have hq' : q < (tableau M T).gates.length := by rw [tableau_gates]; exact hq
  have h := eval_gate (tableau M T).gates (wide T*M.size) (fun i => (firstRow M T w).getD i false)
    (tableau_valid M T).ordered q hq'
  have hm : ∀ i, i ∈ (tableau M T).gates[q] ↔ i < wide T*M.size+q ∧ reads M T q i := by
    intro i
    have h1 := mem_tableau M T q i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq'] at h1
    exact h1.trans ⟨fun h => h.2,fun h => ⟨hq,h⟩⟩
  unfold wires
  rw [h]
  unfold nand
  rw [Bool.not_eq_true', List.all_eq_false]
  constructor
  · rintro ⟨i,h1,h2⟩
    exact ⟨i,((hm i).1 h1).1,((hm i).1 h1).2,by simpa using h2⟩
  · rintro ⟨i,h1,h2,h3⟩
    exact ⟨i,(hm i).2 ⟨h1,h2⟩,by simpa using h3⟩

/-! ### Arithmetic of the wire numbers -/

theorem mix_lt {n k a b : Nat} (ha : a < k) (hb : b < n) : a*n+b < k*n := by
  have h1 : (a+1)*n ≤ k*n := Nat.mul_le_mul_right n ha
  have h2 : (a+1)*n = a*n+n := Nat.succ_mul a n
  omega
theorem trip_pos : 0 < trip M := Nat.mul_pos (Nat.mul_pos M.size_pos M.size_pos) M.size_pos
theorem triple_split {a b c : Nat} (hb : b < M.size) (hc : c < M.size) :
    (a*(M.size*M.size)+(b*M.size+c))/(M.size*M.size) = a ∧
    (a*(M.size*M.size)+(b*M.size+c))/M.size%M.size = b ∧ (a*(M.size*M.size)+(b*M.size+c))%M.size = c := by
  have h1 := index_div (n := M.size*M.size) (a := a) (mix_lt hb hc)
  have e : a*(M.size*M.size)+(b*M.size+c) = (a*M.size+b)*M.size+c := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  have h2 := index_div (n := M.size) (a := a*M.size+b) hc
  have h3 := index_div (n := M.size) (a := a) hb
  refine ⟨h1.1,?_,?_⟩
  · rw [e, h2.1, h3.2]
  · rw [e, h2.2]
theorem triple_lt {a b c : Nat} (ha : a < M.size) (hb : b < M.size) (hc : c < M.size) :
    a*(M.size*M.size)+(b*M.size+c) < trip M := by
  have h := mix_lt ha (mix_lt hb hc)
  unfold trip; rw [Nat.mul_assoc]; exact h
theorem triple_join (τ : Nat) :
    τ/(M.size*M.size)*(M.size*M.size)+(τ/M.size%M.size*M.size+τ%M.size) = τ := by
  have h1 := Nat.div_add_mod τ M.size
  have h2 := Nat.div_add_mod (τ/M.size) M.size
  have h3 : τ/(M.size*M.size) = τ/M.size/M.size := (Nat.div_div_eq_div_mul _ _ _).symm
  rw [h3]
  have h4 : τ/M.size/M.size*(M.size*M.size)+τ/M.size%M.size*M.size = τ/M.size*M.size := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm (τ/M.size/M.size), h2]
  have h5 : τ/M.size*M.size = M.size*(τ/M.size) := Nat.mul_comm _ _
  omega

/-- number of the triple gate -/
theorem gateY {t p τ : Nat} (ht : t ≤ T) (hp : p < wide T) (hτ : τ < trip M) (i : Nat) :
    t*layer M T+(p*trip M+τ) < (T+1)*layer M T+1 ∧ (reads M T (t*layer M T+(p*trip M+τ)) i ↔
      i = wX M T t (p-1) (τ/(M.size*M.size)) ∨ i = wX M T t p (τ/M.size%M.size) ∨
      i = wX M T t (p+1) (τ%M.size)) := by
  have h1 : p*trip M+τ < wide T*trip M := mix_lt hp hτ
  have h2 : p*trip M+τ < layer M T := by unfold layer; omega
  have h3 : t*layer M T+(p*trip M+τ) < (T+1)*layer M T := mix_lt (by omega) h2
  have h4 := index_div (n := layer M T) (a := t) h2
  have h5 := index_div (n := trip M) (a := p) hτ
  refine ⟨by omega,?_⟩
  unfold reads
  rw [if_pos h3, h4.1, h4.2, if_pos h1, h5.1, h5.2]
/-- number of the gate for a new cell -/
theorem gateX {t p a : Nat} (ht : t ≤ T) (hp : p < wide T) (ha : a < M.size) (i : Nat) :
    t*layer M T+(wide T*trip M+(p*M.size+a)) < (T+1)*layer M T+1 ∧
    (reads M T (t*layer M T+(wide T*trip M+(p*M.size+a))) i ↔
      ∃ τ, τ < trip M ∧ i = wY M T t p τ ∧ next M τ = a) := by
  have h1 : p*M.size+a < wide T*M.size := mix_lt hp ha
  have h2 : wide T*trip M+(p*M.size+a) < layer M T := by unfold layer; omega
  have h3 : t*layer M T+(wide T*trip M+(p*M.size+a)) < (T+1)*layer M T := mix_lt (by omega) h2
  have h4 := index_div (n := layer M T) (a := t) h2
  have h5 := index_div (n := M.size) (a := p) ha
  refine ⟨by omega,?_⟩
  unfold reads
  rw [if_pos h3, h4.1, h4.2, if_neg (by omega), Nat.add_sub_cancel_left, h5.1, h5.2]
  have e : ∀ τ, wY M T t p τ = wY M T t p 0+τ := fun τ => by unfold wY; omega
  constructor
  · rintro ⟨g1,g2,g3⟩
    exact ⟨_,g2,by rw [e]; omega,g3⟩
  · rintro ⟨τ,g1,rfl,g3⟩
    rw [e τ, Nat.add_sub_cancel_left]
    exact ⟨by omega,g1,g3⟩

/-! ### The wires hold the run of the machine -/

variable (w : List Bool)
/-- the content of cell `p` of row `t`, as a number -/
def content (t p : Nat) : Nat := M.code (cellAt (M.run t (M.init w)) ((p:Int)-((2*T+2:Nat):Int)))

/-- the number of the triple around cell `p` -/
def around (t p : Nat) : Nat :=
  content M T w t (p-1)*(M.size*M.size)+(content M T w t p*M.size+content M T w t (p+1))
theorem around_lt (t p : Nat) : around M T w t p < trip M :=
  triple_lt M (M.code_lt _) (M.code_lt _) (M.code_lt _)
theorem next_around {t p : Nat} (hp : 1 ≤ p) : next M (around M T w t p) = content M T w (t+1) p := by
  obtain ⟨h1,h2,h3⟩ := triple_split M (a := content M T w t (p-1)) (b := content M T w t p)
    (c := content M T w t (p+1)) (M.code_lt _) (M.code_lt _)
  unfold next around
  rw [h1, h2, h3]
  unfold content
  rw [M.cell_code, M.cell_code, M.cell_code, M.run_succ, cellAt_step]
  rw [show ((p-1:Nat):Int)-((2*T+2:Nat):Int) = (p:Int)-((2*T+2:Nat):Int)-1 by omega,
    show ((p+1:Nat):Int)-((2*T+2:Nat):Int) = (p:Int)-((2*T+2:Nat):Int)+1 by omega]

/-- row `t` is right between the two light cones -/
def RowOk (t : Nat) : Prop := ∀ p, t ≤ p → p+t < wide T → ∀ a, a < M.size →
  (wires M T w (wX M T t p a) = true ↔ content M T w t p = a)

theorem triples_ok {t : Nat} (ht : t ≤ T) (h : RowOk M T w t) {p τ : Nat} (h1 : t+1 ≤ p)
    (h2 : p+(t+1) < wide T) (hτ : τ < trip M) :
    wires M T w (wY M T t p τ) = false ↔ τ = around M T w t p := by
  have e : wY M T t p τ = wide T*M.size+(t*layer M T+(p*trip M+τ)) := by unfold wY; omega
  have hg := gateY M T ht (by omega) hτ (p := p)
  have hA := M.size_pos
  have b1 : τ/(M.size*M.size) < M.size :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; unfold trip at hτ; rwa [Nat.mul_assoc] at hτ)
  have b2 : τ/M.size%M.size < M.size := Nat.mod_lt _ hA
  have b3 : τ%M.size < M.size := Nat.mod_lt _ hA
  have r1 := h (p-1) (by omega) (by omega) _ b1
  have r2 := h p (by omega) (by omega) _ b2
  have r3 := h (p+1) (by omega) (by omega) _ b3
  have hs := triple_split M (a := content M T w t (p-1)) (b := content M T w t p)
    (c := content M T w t (p+1)) (M.code_lt _) (M.code_lt _)
  have old : ∀ p' a, p' < wide T → a < M.size →
      wX M T t p' a < wide T*M.size+(t*layer M T+(p*trip M+τ)) := by
    intro p' a hp' ha
    have := mix_lt hp' ha
    unfold wX; omega
  rw [e, ← Bool.not_eq_true, gate_true M T w (hg 0).1]
  constructor
  · intro hn
    have f : ∀ p' a, p' < wide T → a < M.size →
        reads M T (t*layer M T+(p*trip M+τ)) (wX M T t p' a) → wires M T w (wX M T t p' a) = true :=
      fun p' a hp' ha hr => by
        cases hv : wires M T w (wX M T t p' a) with
        | true => rfl
        | false => exact absurd ⟨_,old p' a hp' ha,hr,hv⟩ hn
    have c1 := r1.1 (f _ _ (by omega) b1 ((hg _).2.2 (Or.inl rfl)))
    have c2 := r2.1 (f _ _ (by omega) b2 ((hg _).2.2 (Or.inr (Or.inl rfl))))
    have c3 := r3.1 (f _ _ (by omega) b3 ((hg _).2.2 (Or.inr (Or.inr rfl))))
    unfold around
    rw [c1, c2, c3, triple_join]
  · rintro hτ' ⟨i,-,hr,hv⟩
    have c1 : content M T w t (p-1) = τ/(M.size*M.size) := by rw [hτ']; exact hs.1.symm
    have c2 : content M T w t p = τ/M.size%M.size := by rw [hτ']; exact hs.2.1.symm
    have c3 : content M T w t (p+1) = τ%M.size := by rw [hτ']; exact hs.2.2.symm
    rcases (hg i).2.1 hr with rfl|rfl|rfl
    · rw [r1.2 c1] at hv; cases hv
    · rw [r2.2 c2] at hv; cases hv
    · rw [r3.2 c3] at hv; cases hv

theorem row_zero : RowOk M T w 0 := by
  intro p _ hp a ha
  have h1 : p*M.size+a < wide T*M.size := mix_lt (by omega) ha
  have e : wX M T 0 p a = p*M.size+a := by unfold wX; omega
  have h2 := index_div (n := M.size) (a := p) ha
  unfold wires
  rw [e, eval_old _ _ _ _ h1, firstRow, tab_getD _ h1, h2.1, h2.2, decide_eq_true_iff]
  exact Iff.rfl

theorem row_succ {t : Nat} (ht : t ≤ T) (h : RowOk M T w t) : RowOk M T w (t+1) := by
  intro p h1 h2 a ha
  have hg := gateX M T ht (by omega) ha (p := p)
  have e : wX M T (t+1) p a = wide T*M.size+(t*layer M T+(wide T*trip M+(p*M.size+a))) := by
    unfold wX; rw [Nat.succ_mul]; unfold layer; omega
  rw [e, gate_true M T w (hg 0).1, ← next_around M T w (by omega)]
  constructor
  · rintro ⟨i,-,hr,hv⟩
    obtain ⟨τ,g1,rfl,g3⟩ := (hg i).2.1 hr
    rw [← (triples_ok M T w ht h h1 h2 g1).1 hv]; exact g3
  · intro hn
    have hl := around_lt M T w t p
    refine ⟨wY M T t p (around M T w t p),?_,(hg _).2.2 ⟨_,hl,rfl,hn⟩,(triples_ok M T w ht h h1 h2 hl).2 rfl⟩
    have := mix_lt (k := wide T) (a := p) (by omega) hl
    unfold wY; omega

theorem rows_ok : ∀ t, t ≤ T → RowOk M T w t
  | 0,_ => row_zero M T w
  | t+1,h => row_succ M T w (by omega) (rows_ok t (by omega))

/-- the head moves at most one cell per step -/
theorem head_near : ∀ t : Nat, -(t:Int) ≤ (M.run t (M.init w)).head ∧ (M.run t (M.init w)).head ≤ t
  | 0 => by simp [TM.run, TM.init]
  | t+1 => by
    have ih := head_near t
    rw [M.run_succ]
    generalize M.run t (M.init w) = c at *
    unfold TM.step
    split
    · omega
    · rename_i d _
      cases d <;> simp only [Dir.move] <;> omega

/-- **The value of the circuit is the answer of the machine** after `T` steps. -/
theorem tableau_value : (tableau M T).value (firstRow M T w) = true ↔
    M.accept (M.run T (M.init w)).state = true := by
  have hW : (tableau M T).wires-1 = wide T*M.size+(T+1)*layer M T := by
    unfold Circuit.wires; rw [tableau_gates]; show wide T*M.size+_-1 = _; omega
  have hv : (tableau M T).value (firstRow M T w) = wires M T w (wide T*M.size+(T+1)*layer M T) := by
    unfold Circuit.value; rw [hW]; rfl
  have hr : ∀ i, reads M T ((T+1)*layer M T) i ↔ wY M T T 0 0 ≤ i ∧ T < (i-wY M T T 0 0)/trip M ∧
      (i-wY M T T 0 0)/trip M ≤ 3*T+3 ∧ accepts M ((i-wY M T T 0 0)%trip M) = true := by
    intro i; unfold reads; rw [if_neg (Nat.lt_irrefl _)]
  have hK := trip_pos M
  have eY : ∀ p τ, wY M T T p τ = wY M T T 0 0+(p*trip M+τ) := by intro p τ; unfold wY; omega
  have hok := rows_ok M T w T (Nat.le_refl T)
  have wd : wide T = 4*T+5 := rfl
  have acc : ∀ p, accepts M (around M T w T p) =
      match (cellAt (M.run T (M.init w)) ((p:Int)-((2*T+2:Nat):Int))).2 with
      | some q => M.accept q | none => false := by
    intro p
    unfold accepts around
    rw [(triple_split M (a := content M T w T (p-1)) (b := content M T w T p)
      (c := content M T w T (p+1)) (M.code_lt _) (M.code_lt _)).2.1]
    unfold content; rw [M.cell_code]
  rw [hv, gate_true M T w (by omega)]
  constructor
  · rintro ⟨i,hi,h1,h2⟩
    obtain ⟨g1,g2,g3,g4⟩ := (hr i).1 h1
    have e : i = wY M T T ((i-wY M T T 0 0)/trip M) ((i-wY M T T 0 0)%trip M) := by
      rw [eY]; have := Nat.div_add_mod' (i-wY M T T 0 0) (trip M); omega
    generalize (i-wY M T T 0 0)/trip M = p at *
    have hτ := Nat.mod_lt (i-wY M T T 0 0) hK
    generalize (i-wY M T T 0 0)%trip M = τ at *
    subst e
    rw [(triples_ok M T w (Nat.le_refl T) hok (by omega) (by omega) hτ).1 h2, acc] at g4
    simp only [cellAt] at g4
    by_cases hh : ((p:Int)-((2*T+2:Nat):Int)) = (M.run T (M.init w)).head
    · rw [if_pos hh] at g4; exact g4
    · rw [if_neg hh] at g4; cases g4
  · intro ha
    obtain ⟨n1,n2⟩ := head_near M w T
    obtain ⟨p,hp⟩ : ∃ p : Nat, (p:Int)-((2*T+2:Nat):Int) = (M.run T (M.init w)).head :=
      ⟨((M.run T (M.init w)).head+((2*T+2:Nat):Int)).toNat,by omega⟩
    have hl := around_lt M T w T p
    have hm : p*trip M+around M T w T p < wide T*trip M := mix_lt (by omega) hl
    have hs := index_div (n := trip M) (a := p) hl
    refine ⟨wY M T T p (around M T w T p),?_,(hr _).2 ?_,
      (triples_ok M T w (Nat.le_refl T) hok (by omega) (by omega) hl).2 rfl⟩
    · have h1 : (T+1)*layer M T = T*layer M T+layer M T := Nat.succ_mul _ _
      have h2 : layer M T = wide T*trip M+wide T*M.size := rfl
      unfold wY; omega
    · rw [eY p, Nat.add_sub_cancel_left, hs.1, hs.2, acc]
      refine ⟨by omega,by omega,by omega,?_⟩
      simp only [cellAt, if_pos hp]; exact ha
end
end Turing
