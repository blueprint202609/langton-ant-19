import Tableau
/-! **The circuit value problem and the highway problem are P-hard.** -/
namespace LogSpaceModel
variable {p q : List Bool → Nat → Nat}

theorem Cond.exlt {R : Nat → List Bool → Nat → Prop} (h : ∀ n, Cond (R n)) :
    ∀ N : Nat, Cond fun w v => ∃ n, n < N ∧ R n w v
  | 0 => (Cond.const False).congr fun w v => by simp
  | N+1 => ((Cond.exlt h N).or (h N)).congr fun w v => by
    constructor
    · rintro ⟨n,h1,h2⟩
      by_cases h3 : n = N
      · subst h3; exact Or.inr h2
      · exact Or.inl ⟨n,by omega,h2⟩
    · rintro (⟨n,h1,h2⟩|h2)
      · exact ⟨n,by omega,h2⟩
      · exact ⟨N,by omega,h2⟩
/-- any relation between numbers below fixed bounds -/
theorem Cond.finite (P : Nat → Prop) (N : Nat) (h : Fn p) : Cond fun w v => p w v < N ∧ P (p w v) :=
  (Cond.exlt (fun n => (Cond.eq h (Fn.const n)).and (Cond.const (P n))) N).congr fun w v => by
    constructor
    · rintro ⟨h1,h2⟩; exact ⟨_,h1,rfl,h2⟩
    · rintro ⟨n,h1,h2,h3⟩; rw [h2]; exact ⟨h1,h3⟩
/-- a fixed function of a number below a fixed bound -/
theorem Cond.finite_eq (F : Nat → Nat) (N : Nat) (h : Fn p) (g : Fn q) :
    Cond fun w v => p w v < N ∧ F (p w v) = q w v :=
  (Cond.exlt (fun n => (Cond.eq h (Fn.const n)).and (Cond.eq (Fn.const (F n)) g)) N).congr fun w v => by
    constructor
    · rintro ⟨h1,h2⟩; exact ⟨_,h1,rfl,h2⟩
    · rintro ⟨n,h1,h2,h3⟩; rw [h2]; exact ⟨h1,h3⟩
theorem Fn.pow (h : Fn p) : ∀ c : Nat, Fn fun w v => p w v^c
  | 0 => (Fn.const 1).congr fun _ _ => Nat.pow_zero _
  | c+1 => ((Fn.pow h c).mul h).congr fun _ _ => Nat.pow_succ _ _
end LogSpaceModel

namespace Turing
open AntCircuit LogSpaceModel

section
variable (M : TM) {T : List Bool → Nat} (hT : Fn fun w _ => T w)
include hT

theorem fn_wide : Fn fun w _ => wide (T w) := by unfold wide; is_expr
theorem fn_layer : Fn fun w _ => layer M (T w) := by have := fn_wide hT; unfold layer; is_expr
theorem fn_wX {t p a : List Bool → Nat → Nat} (ht : Fn t) (hp : Fn p) (ha : Fn a) :
    Fn fun w v => wX M (T w) (t w v) (p w v) (a w v) := by
  have := fn_layer M hT; unfold wX; is_expr
theorem fn_wY {t p a : List Bool → Nat → Nat} (ht : Fn t) (hp : Fn p) (ha : Fn a) :
    Fn fun w v => wY M (T w) (t w v) (p w v) (a w v) := by
  have := fn_layer M hT; have := fn_wide hT; unfold wY; is_expr
omit hT in
theorem layer_pos (n : Nat) : 0 < layer M n := by
  have h1 : 0 < wide n*M.size := Nat.mul_pos (by unfold wide; omega) M.size_pos
  unfold layer; omega

/-- "gate `q` of the table reads wire `i`" is given by an expression -/
theorem cond_reads {q i : List Bool → Nat → Nat} (hq : Fn q) (hi : Fn i) :
    Cond fun w v => reads M (T w) (q w v) (i w v) := by
  have hW := fn_wide hT
  have hL := fn_layer M hT
  have hA := M.size_pos
  have hK := trip_pos M
  have ht : Fn fun w v => q w v/layer M (T w) := hq.div hL fun w _ => by have := layer_pos M (T w); omega
  have hr : Fn fun w v => q w v%layer M (T w) := hq.mod hL fun w _ => by have := layer_pos M (T w); omega
  have hp : Fn fun w v => q w v%layer M (T w)/trip M := hr.div (Fn.const _) fun _ _ => by omega
  have hτ : Fn fun w v => q w v%layer M (T w)%trip M := hr.mod (Fn.const _) fun _ _ => by omega
  have h1 : Fn fun w v => q w v%layer M (T w)%trip M/(M.size*M.size) := hτ.div (Fn.const _) fun _ _ => by
    have := Nat.mul_pos hA hA; omega
  have h2 : Fn fun w v => q w v%layer M (T w)%trip M/M.size := hτ.div (Fn.const _) fun _ _ => by omega
  have h3 : Fn fun w v => q w v%layer M (T w)%trip M/M.size%M.size := h2.mod (Fn.const _) fun _ _ => by omega
  have h4 : Fn fun w v => q w v%layer M (T w)%trip M%M.size := hτ.mod (Fn.const _) fun _ _ => by omega
  have h5 : Fn fun w v => q w v%layer M (T w)-wide (T w)*trip M := by is_expr
  have h6 : Fn fun w v => (q w v%layer M (T w)-wide (T w)*trip M)/M.size := h5.div (Fn.const _) fun _ _ => by omega
  have h7 : Fn fun w v => (q w v%layer M (T w)-wide (T w)*trip M)%M.size := h5.mod (Fn.const _) fun _ _ => by omega
  have y1 := fn_wY M hT ht h6 (Fn.const 0)
  have y2 := fn_wY M hT hT (Fn.const 0) (Fn.const 0)
  have h8 := hi.sub y2
  have h9 : Fn fun w v => (i w v-wY M (T w) (T w) 0 0)/trip M := h8.div (Fn.const _) fun _ _ => by omega
  have h10 : Fn fun w v => (i w v-wY M (T w) (T w) 0 0)%trip M := h8.mod (Fn.const _) fun _ _ => by omega
  have c1 : Cond fun w v => q w v < (T w+1)*layer M (T w) := by is_expr
  have c2 : Cond fun w v => q w v%layer M (T w) < wide (T w)*trip M := by is_expr
  have c3 := (Cond.eq hi (fn_wX M hT ht (hp.sub (Fn.const 1)) h1)).or
    ((Cond.eq hi (fn_wX M hT ht hp h3)).or (Cond.eq hi (fn_wX M hT ht (hp.add (Fn.const 1)) h4)))
  have c4 := (Cond.lt hi y1).not.and (Cond.finite_eq (next M) (trip M) (hi.sub y1) h7)
  have c5 := (Cond.lt hi y2).not.and ((Cond.lt hT h9).and
    ((Cond.lt h9 (((Fn.const 3).mul hT).add (Fn.const 4))).and
      (Cond.finite (fun τ => accepts M τ = true) (trip M) h10)))
  refine (Cond.ite c1 (Cond.ite c2 c3 c4) c5).congr fun w v => ?_
  unfold reads
  by_cases g1 : q w v < (T w+1)*layer M (T w)
  · by_cases g2 : q w v%layer M (T w) < wide (T w)*trip M
    · rw [if_pos g1, if_pos g2]; simp only [g1, g2, true_and, not_true, false_and, or_false]
    · rw [if_pos g1, if_neg g2]; simp only [g1, g2, true_and, not_true, false_and, or_false, false_or,
        not_false_iff, Nat.not_lt]
  · have g3 := Nat.mod_lt (i w v-wY M (T w) (T w) 0 0) hK
    rw [if_neg g1]; simp only [g1, false_and, false_or, not_false_iff, true_and, Nat.not_lt, g3]
    constructor
    · rintro ⟨a,b,c,d⟩; exact ⟨a,b,by omega,d⟩
    · rintro ⟨a,b,c,d⟩; exact ⟨a,b,by omega,d⟩

/-- the bits of the first row are given by an expression -/
theorem cond_firstRow {p : List Bool → Nat → Nat} (hp : Fn p) :
    Cond fun w v => (firstRow M (T w) w).getD (p w v) false = true := by
  have hA := M.size_pos
  have hW := fn_wide hT
  have hz : Fn fun w v => p w v/M.size := hp.div (Fn.const _) fun _ _ => by omega
  have ha : Fn fun w v => p w v%M.size := hp.mod (Fn.const _) fun _ _ => by omega
  -- 0: blank, 1: letter for 0, 2: letter for 1
  let sym : Nat → M.S := fun k => if k = 0 then M.blank else M.bit (decide (k = 2))
  have hk : Cond fun w v => (p w v/M.size < 2*T w+2 ∨ 2*T w+2+w.length ≤ p w v/M.size) := by
    have := (Cond.lt hz (((Fn.const 2).mul hT).add (Fn.const 2))).or
      (Cond.lt hz ((((Fn.const 2).mul hT).add (Fn.const 2)).add Fn.len)).not
    exact this.congr fun w v => by omega
  have hb : Cond fun w v => w.getD (p w v/M.size-(2*T w+2)) false = true := Cond.bit (by is_expr)
  have h0 : Cond fun w v => p w v/M.size = 2*T w+2 := Cond.eq hz (by is_expr)
  have cel : ∀ k : Nat, Cond fun w v =>
      (p w v/M.size = 2*T w+2 ∧ M.code (sym k,some M.start) = p w v%M.size) ∨
      (¬ p w v/M.size = 2*T w+2 ∧ M.code (sym k,none) = p w v%M.size) := fun k =>
    Cond.ite h0 (Cond.eq (Fn.const _) ha) (Cond.eq (Fn.const _) ha)
  have hlt : Cond fun w v => p w v < wide (T w)*M.size := by is_expr
  refine (hlt.and (Cond.ite hk (cel 0) (Cond.ite hb (cel 2) (cel 1)))).congr fun w v => ?_
  unfold firstRow tab
  rw [getD_map_range]
  by_cases g : p w v < wide (T w)*M.size
  · rw [if_pos g, decide_eq_true_iff]
    simp only [g, true_and]
    generalize p w v/M.size = z
    generalize p w v%M.size = a
    have e : cellAt (M.init w) ((z:Int)-((2*T w+2:Nat):Int)) =
        (if z < 2*T w+2 ∨ 2*T w+2+w.length ≤ z then M.blank else M.bit (w.getD (z-(2*T w+2)) false),
          if z = 2*T w+2 then some M.start else none) := by
      unfold cellAt TM.init
      simp only
      congr 1
      · by_cases h1 : z < 2*T w+2 ∨ 2*T w+2+w.length ≤ z
        · rw [if_pos h1, if_neg (by omega)]
        · rw [if_neg h1, if_pos (by omega), show ((z:Int)-((2*T w+2:Nat):Int)).toNat = z-(2*T w+2) by omega]
      · by_cases h1 : z = 2*T w+2
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    rw [e]
    by_cases h1 : z < 2*T w+2 ∨ 2*T w+2+w.length ≤ z
    · by_cases h2 : z = 2*T w+2
      · simp only [eq_true h1, eq_true h2, sym]; simp
      · simp only [eq_true h1, eq_false h2, sym]; simp
    · by_cases h3 : w.getD (z-(2*T w+2)) false = true
      · by_cases h2 : z = 2*T w+2
        · simp only [eq_false h1, eq_true h2, h3, sym]; simp
        · simp only [eq_false h1, eq_false h2, h3, sym]; simp
      · by_cases h2 : z = 2*T w+2
        · simp only [eq_false h1, eq_true h2, Bool.eq_false_iff.2 h3, sym]; simp
        · simp only [eq_false h1, eq_false h2, Bool.eq_false_iff.2 h3, sym]; simp
  · rw [if_neg g]; simp [g]
end

/-! ### Every circuit family given by expressions can be written down in logarithmic space -/

theorem circuitWord_logspace {C : List Bool → Circuit} {x : List Bool → List Bool}
    (hi : Fn fun w _ => (C w).inputs) (hg : Fn fun w _ => (C w).gates.length)
    (hx : ∀ p, Fn p → Cond fun w v => (x w).getD (p w v) false = true)
    (hm : ∀ p q, Fn p → Fn q → Cond fun w v => p w v ∈ (C w).gates.getD (q w v) [])
    (hN : ∀ w, (C w).wires ≠ 0) : LogSpace fun w => circuitWord (C w) (x w) := by
  have hW : Fn fun w _ => (C w).wires := hi.add hg
  exact Writes.logspace (Writes.append (Writes.un hi) (Writes.append (Writes.un (hg.sub (Fn.const 1)))
    (Writes.append (Writes.tab hi (hx _ Fn.var)) (Writes.tab (hg.mul hW)
      ((hm _ _ (Fn.mod Fn.var hW fun w _ => hN w) (Fn.div Fn.var hW fun w _ => hN w)).congr
        fun _ _ => decide_eq_true_iff)))))

section
variable (M : TM) (c : Nat)
def clock (w : List Bool) : Nat := (w.length+2)^c
theorem fn_clock : Fn fun w _ => clock c w := (Fn.len.add (Fn.const 2)).pow c
theorem four (T : List Bool → Nat) (hT : Fn fun w _ => T w) :
    (Fn fun w _ => (tableau M (T w)).inputs) ∧ (Fn fun w _ => (tableau M (T w)).gates.length) ∧
    (∀ p, Fn p → Cond fun w v => (firstRow M (T w) w).getD (p w v) false = true) ∧
    (∀ p q, Fn p → Fn q → Cond fun w v => p w v ∈ (tableau M (T w)).gates.getD (q w v) []) := by
  have hW := fn_wide hT
  have hL := fn_layer M hT
  have hi : Fn fun w _ => (tableau M (T w)).inputs := by show Fn fun w _ => wide (T w)*M.size; is_expr
  have hg : Fn fun w _ => (T w+1)*layer M (T w)+1 := by is_expr
  refine ⟨hi,hg.congr fun w _ => tableau_gates M (T w),fun p hp => cond_firstRow M hT hp,fun p q hp hq => ?_⟩
  exact ((Cond.lt hq hg).and ((Cond.lt hp ((hW.mul (Fn.const M.size)).add hq)).and
    (cond_reads M hT hq hp))).congr fun w v => mem_tableau M (T w) (q w v) (p w v)
end

/-- `B` is P-hard: every problem in P reduces to it by a function computed in logarithmic space -/
def PHard (B : List Bool → Prop) : Prop := ∀ A, PolyTime A → Reduces A B
def PComplete (B : List Bool → Prop) : Prop := PolyTime B ∧ PHard B

/-- **The circuit value problem is P-hard.** -/
theorem cvp_hard : PHard CVP := by
  intro A hA
  obtain ⟨M,c,h⟩ := hA.at_time
  obtain ⟨h1,h2,h3,h4⟩ := four M (clock c) (fn_clock c)
  refine ⟨_,circuitWord_logspace h1 h2 h3 h4 fun w => ?_,fun w => ?_⟩
  · unfold Circuit.wires; rw [tableau_gates]; omega
  · rw [cvp_circuitWord (tableau_valid M _), tableau_value, h]; rfl

/-- **The highway problem of Langton's ant is P-hard.**  The board is compiled directly from the table of the
machine, so nothing about composing two functions is needed. -/
theorem highway_hard : PHard HighwayProblem := by
  intro A hA
  obtain ⟨M,c,h⟩ := hA.at_time
  obtain ⟨h1,h2,h3,h4⟩ := four M (clock c) (fn_clock c)
  refine ⟨_,compileWord_logspace h1 h2 h3 h4,fun w => ?_⟩
  unfold HighwayProblem
  rw [boardOf_compileWord, (highway_iff_value _ (tableau_valid M _) _).1, tableau_value, h]; rfl
/-- the same for "the turns become periodic with some period" -/
theorem periodic_hard : PHard PeriodicProblem := by
  intro A hA
  obtain ⟨M,c,h⟩ := hA.at_time
  obtain ⟨h1,h2,h3,h4⟩ := four M (clock c) (fn_clock c)
  refine ⟨_,compileWord_logspace h1 h2 h3 h4,fun w => ?_⟩
  unfold PeriodicProblem
  rw [boardOf_compileWord, (highway_iff_value _ (tableau_valid M _) _).2, tableau_value, h]; rfl
end Turing
