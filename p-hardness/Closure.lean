import Logspace
/-! Which functions and conditions can be written as expressions. -/
namespace LogSpaceModel

/-- `p w v` is given by an expression -/
def Fn (p : List Bool → Nat → Nat) : Prop := ∃ e : E, ∀ w v, e.val w v = p w v
/-- the condition `P w v` is decided by an expression -/
def Cond (P : List Bool → Nat → Prop) : Prop := ∃ e : E, ∀ w v, e.val w v ≠ 0 ↔ P w v
/-- an integer as a difference of two expressions -/
def FnZ (p : List Bool → Nat → Int) : Prop := ∃ a b : E, ∀ w v, (a.val w v:Int)-(b.val w v:Int) = p w v

variable {p q : List Bool → Nat → Nat} {x y : List Bool → Nat → Int} {P Q : List Bool → Nat → Prop}

theorem Fn.var : Fn fun _ v => v := ⟨.var,fun _ _ => rfl⟩
theorem Fn.const (n : Nat) : Fn fun _ _ => n := ⟨.const n,fun _ _ => rfl⟩
theorem Fn.add (h : Fn p) (g : Fn q) : Fn fun w v => p w v+q w v := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g; exact ⟨.add a b,fun w v => by dsimp only; rw [E.val, h, g]⟩
theorem Fn.sub (h : Fn p) (g : Fn q) : Fn fun w v => p w v-q w v := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g; exact ⟨.sub a b,fun w v => by dsimp only; rw [E.val, h, g]⟩
theorem Fn.mul (h : Fn p) (g : Fn q) : Fn fun w v => p w v*q w v := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g; exact ⟨.mul a b,fun w v => by dsimp only; rw [E.val, h, g]⟩
theorem Fn.div (h : Fn p) (g : Fn q) (hq : ∀ w v, q w v ≠ 0) : Fn fun w v => p w v/q w v := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g
  exact ⟨.div a b,fun w v => by dsimp only; rw [E.val, h, g, rounds, if_neg (hq w v)]⟩
theorem Fn.congr (h : Fn p) (e : ∀ w v, q w v = p w v) : Fn q := by
  obtain ⟨a,h⟩ := h; exact ⟨a,fun w v => (h w v).trans (e w v).symm⟩
theorem Fn.mod (h : Fn p) (g : Fn q) (hq : ∀ w v, q w v ≠ 0) : Fn fun w v => p w v%q w v :=
  (h.sub (g.mul (h.div g hq))).congr fun w v => by
    have := Nat.div_add_mod (p w v) (q w v); omega
theorem Fn.ones (h : Fn p) : Fn fun w v => LogSpaceModel.ones w (p w v) := by
  obtain ⟨a,h⟩ := h; exact ⟨.ones a,fun w v => by dsimp only; rw [E.val, h]⟩

theorem Fn.len : Fn fun w _ => w.length := ⟨.len,fun _ _ => rfl⟩

theorem Cond.congr (h : Cond P) (e : ∀ w v, Q w v ↔ P w v) : Cond Q := by
  obtain ⟨a,h⟩ := h; exact ⟨a,fun w v => (h w v).trans (e w v).symm⟩
theorem Cond.not (h : Cond P) : Cond fun w v => ¬ P w v := by
  obtain ⟨a,h⟩ := h
  exact ⟨.ite a (.const 0) (.const 1),fun w v => by
    dsimp only; rw [← h w v]; simp only [E.val]; by_cases h : a.val w v = 0 <;> simp [h]⟩
theorem Cond.and (h : Cond P) (g : Cond Q) : Cond fun w v => P w v ∧ Q w v := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g
  exact ⟨.mul a b,fun w v => by dsimp only; rw [← h, ← g, E.val]; simp [Nat.mul_eq_zero]⟩
theorem Cond.or (h : Cond P) (g : Cond Q) : Cond fun w v => P w v ∨ Q w v :=
  ((h.not.and g.not).not).congr fun w v => by
    by_cases h : P w v <;> by_cases g : Q w v <;> simp [h, g]
theorem Cond.const (b : Prop) : Cond fun _ _ => b := by
  by_cases h : b
  · exact ⟨.const 1,fun _ _ => by simp [E.val, h]⟩
  · exact ⟨.const 0,fun _ _ => by simp [E.val, h]⟩
/-- `if P then A else B` for conditions -/
theorem Cond.ite {A B : List Bool → Nat → Prop} (h : Cond P) (g : Cond A) (k : Cond B) :
    Cond fun w v => (P w v ∧ A w v) ∨ (¬ P w v ∧ B w v) := (h.and g).or (h.not.and k)

theorem Cond.lt (h : Fn p) (g : Fn q) : Cond fun w v => p w v < q w v := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g
  exact ⟨.sub b a,fun w v => by dsimp only; rw [← h, ← g, E.val]; omega⟩
theorem Cond.eq (h : Fn p) (g : Fn q) : Cond fun w v => p w v = q w v :=
  ((Cond.lt h g).or (Cond.lt g h)).not.congr fun w v => by omega
theorem Cond.bit (h : Fn p) : Cond fun w v => w.getD (p w v) false = true := by
  obtain ⟨a,h⟩ := h
  exact ⟨.bit a,fun w v => by dsimp only; rw [← h, E.val]; split <;> simp_all⟩
theorem Fn.ite (h : Cond P) (g : Fn p) (k : Fn q) [∀ w v, Decidable (P w v)] :
    Fn fun w v => if P w v then p w v else q w v := by
  obtain ⟨c,h⟩ := h; obtain ⟨a,g⟩ := g; obtain ⟨b,k⟩ := k
  exact ⟨.ite c a b,fun w v => by
    simp only [E.val, g, k]; by_cases hh : P w v
    · rw [if_pos hh, if_pos ((h w v).2 hh)]
    · rw [if_neg hh, if_neg (fun h' => hh ((h w v).1 h'))]⟩

/-- bits of a fixed number -/
theorem Cond.table (c : Nat) (h : Fn p) : Cond fun w v => c.testBit (p w v) = true := by
  have key : ∀ l : List Nat, Cond fun w v => p w v ∈ l := by
    intro l
    induction l with
    | nil => exact (Cond.const False).congr fun w v => by simp
    | cons a l ih => exact ((Cond.eq h (Fn.const a)).or ih).congr fun w v => List.mem_cons
  refine (key ((List.range (c+1)).filter fun i => c.testBit i)).congr fun w v => ?_
  rw [List.mem_filter, List.mem_range]
  refine ⟨fun hb => ⟨?_,hb⟩,fun hb => hb.2⟩
  have h1 := Nat.ge_two_pow_of_testBit hb
  have h2 : p w v < 2^p w v := Nat.lt_two_pow_self
  omega

theorem FnZ.of (h : Fn p) : FnZ fun w v => (p w v:Int) := by
  obtain ⟨a,h⟩ := h; exact ⟨a,.const 0,fun w v => by dsimp only; rw [h, E.val]; omega⟩
theorem FnZ.const (n : Int) : FnZ fun _ _ => n :=
  ⟨.const n.toNat,.const (-n).toNat,fun w v => by simp only [E.val]; omega⟩
theorem FnZ.add (h : FnZ x) (g : FnZ y) : FnZ fun w v => x w v+y w v := by
  obtain ⟨a,b,h⟩ := h; obtain ⟨c,d,g⟩ := g
  exact ⟨.add a c,.add b d,fun w v => by dsimp only; rw [← h, ← g]; simp only [E.val]; omega⟩
theorem FnZ.neg (h : FnZ x) : FnZ fun w v => -x w v := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨b,a,fun w v => by dsimp only; rw [← h]; omega⟩
theorem FnZ.sub (h : FnZ x) (g : FnZ y) : FnZ fun w v => x w v-y w v := by
  obtain ⟨a,b,h⟩ := h; obtain ⟨c,d,g⟩ := g
  exact ⟨.add a d,.add b c,fun w v => by dsimp only; rw [← h, ← g]; simp only [E.val]; omega⟩
theorem FnZ.times (n : Nat) (h : FnZ x) : FnZ fun w v => (n:Int)*x w v := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨.mul (.const n) a,.mul (.const n) b,fun w v => by
    dsimp only; rw [← h, Int.mul_sub]; simp only [E.val, Int.natCast_mul]⟩
theorem FnZ.congr (h : FnZ x) (e : ∀ w v, y w v = x w v) : FnZ y := by
  obtain ⟨a,b,h⟩ := h; exact ⟨a,b,fun w v => (h w v).trans (e w v).symm⟩
theorem FnZ.toNat (h : FnZ x) : Fn fun w v => (x w v).toNat := by
  obtain ⟨a,b,h⟩ := h; exact ⟨.sub a b,fun w v => by dsimp only; rw [← h, E.val]; omega⟩
theorem Cond.ltZ (h : FnZ x) (g : FnZ y) : Cond fun w v => x w v < y w v :=
  (Cond.lt (Fn.const 0) (g.sub h).toNat).congr fun w v => by omega
theorem Cond.leZ (h : FnZ x) (g : FnZ y) : Cond fun w v => x w v ≤ y w v :=
  (Cond.ltZ g h).not.congr fun w v => by omega
theorem Cond.eqZ (h : FnZ x) (g : FnZ y) : Cond fun w v => x w v = y w v :=
  ((Cond.ltZ h g).or (Cond.ltZ g h)).not.congr fun w v => by omega
theorem FnZ.ite (h : Cond P) (g : FnZ x) (k : FnZ y) [∀ w v, Decidable (P w v)] :
    FnZ fun w v => if P w v then x w v else y w v :=
  ((FnZ.of (Fn.ite h g.toNat k.toNat)).sub (FnZ.of (Fn.ite h g.neg.toNat k.neg.toNat))).congr
    fun w v => by split <;> omega
/-- division by a fixed positive number, for all integers -/
theorem FnZ.div (n : Nat) (hn : 0 < n) (h : FnZ x) : FnZ fun w v => x w v/(n:Int) := by
  have f := h.toNat.div (Fn.const n) (fun _ _ => by omega)
  have g := (h.neg.sub (FnZ.const 1)).toNat.div (Fn.const n) (fun _ _ => by omega)
  refine (FnZ.ite (Cond.leZ (FnZ.const 0) h) (FnZ.of f) (((FnZ.of g).add (FnZ.const 1)).neg)).congr fun w v => ?_
  have hn' : (0:Int) < n := by omega
  split
  · rename_i h0
    rw [Int.natCast_ediv, Int.toNat_of_nonneg h0]
  · rename_i h0
    rw [Int.natCast_ediv, Int.toNat_of_nonneg (by omega)]
    generalize x w v = z at *
    have h1 := Int.mul_ediv_add_emod (-z-1) n
    have h2 := Int.emod_nonneg (-z-1) (Int.ne_of_gt hn')
    have h3 := Int.emod_lt_of_pos (-z-1) hn'
    generalize (-z-1)/(n:Int) = k at *
    generalize (-z-1)%(n:Int) = r at *
    have : z = ((n:Int)-1-r)+(-(k+1))*n := by
      rw [Int.neg_mul, Int.add_mul, Int.one_mul, Int.mul_comm k]; omega
    rw [this, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hn'), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
theorem FnZ.mod (n : Nat) (hn : 0 < n) (h : FnZ x) : FnZ fun w v => x w v%(n:Int) :=
  (h.sub ((h.div n hn).times n)).congr fun w v => by have := Int.mul_ediv_add_emod (x w v) n; omega

end LogSpaceModel
