import Closure
/-! Words over two letters: tables, numbers in unary, and functions written by finitely many pieces,
with a few more closure rules and the tactic `is_expr` that applies all of them.
This file uses nothing about the ant. -/
namespace LogSpaceModel

/-! ### More closure rules -/
section
variable {x : List Bool → Nat → Int} {P Q : List Bool → Nat → Prop}
theorem FnZ.mulc (c : Int) (h : FnZ x) : FnZ fun w v => c*x w v := by
  rcases Int.le_total 0 c with hc|hc
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, c = (n:Int) := ⟨c.toNat,by omega⟩
    exact h.times n
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, c = -(n:Int) := ⟨(-c).toNat,by omega⟩
    exact (h.times n).neg.congr fun w v => Int.neg_mul _ _
theorem FnZ.divc (c : Int) (hc : 0 < c) (h : FnZ x) : FnZ fun w v => x w v/c := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, c = (n:Int) := ⟨c.toNat,by omega⟩
  exact h.div n (by omega)
theorem FnZ.modc (c : Int) (hc : 0 < c) (h : FnZ x) : FnZ fun w v => x w v%c := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, c = (n:Int) := ⟨c.toNat,by omega⟩
  exact h.mod n (by omega)
theorem Cond.imp (h : Cond P) (g : Cond Q) : Cond fun w v => P w v → Q w v :=
  (h.not.or g).congr fun w v => by by_cases hh : P w v <;> simp [hh]
/-- `if P then a else b` for colours -/
theorem Cond.colour {a b : List Bool → Nat → Bool} [∀ w v, Decidable (P w v)] (h : Cond P)
    (g : Cond fun w v => a w v = true) (k : Cond fun w v => b w v = true) :
    Cond fun w v => (if P w v then a w v else b w v) = true :=
  (Cond.ite h g k).congr fun w v => by by_cases hh : P w v <;> simp [hh]
end

/-- proves that something built from known expressions is an expression -/
macro "is_expr" : tactic => `(tactic| repeat' first
  | (with_reducible first
      | assumption | exact Fn.var | exact Fn.const _ | exact FnZ.const _
      | apply Cond.and | apply Cond.or | apply Cond.not | apply Cond.imp
      | apply Cond.leZ | apply Cond.ltZ | apply Cond.eqZ | apply Cond.lt | apply Cond.eq
      | apply FnZ.add | apply FnZ.sub | apply FnZ.mulc | apply FnZ.neg | apply FnZ.of
      | apply FnZ.divc | apply FnZ.modc
      | apply Fn.add | apply Fn.sub | apply Fn.mul | apply FnZ.toNat | exact Cond.const _)
  | omega)

/-! ### Words -/

/-- the word `f 0, f 1, …, f (n-1)` -/
def tab (n : Nat) (f : Nat → Bool) : List Bool := (List.range n).map f
/-- a number in unary: `n` ones, then a zero -/
def un (n : Nat) : List Bool := tab (n+1) fun i => decide (i < n)

theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (d : α) (i : Nat) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  by_cases h : i < n
  · rw [if_pos h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
  · rw [if_neg h, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

theorem tab_length (n : Nat) (f : Nat → Bool) : (tab n f).length = n := by simp [tab]
theorem un_length (n : Nat) : (un n).length = n+1 := tab_length _ _
theorem tab_getD {n : Nat} (f : Nat → Bool) {i : Nat} (h : i < n) : (tab n f).getD i false = f i :=
  (getD_map_range n f false i).trans (if_pos h)

theorem getD_left (u v : List Bool) {i : Nat} (h : i < u.length) :
    (u++v).getD i false = u.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_right (u v : List Bool) (i : Nat) : (u++v).getD (u.length+i) false = v.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

/-- `ones` is determined by what it should find -/
theorem ones_eq {w : List Bool} {p n : Nat} (h1 : ∀ i, i < n → w.getD (p+i) false = true)
    (h0 : w.getD (p+n) false = false) : ones w p = n := by
  obtain ⟨g1,g0,-⟩ := ones_spec w p
  rcases Nat.lt_trichotomy (ones w p) n with h|h|h
  · rw [h1 _ h] at g0; exact absurd g0 (by decide)
  · exact h
  · rw [g1 _ h] at h0; exact absurd h0 (by decide)

/-- a number in unary is read back, wherever it stands -/
theorem ones_un (u : List Bool) (n : Nat) (v : List Bool) : ones (u++(un n++v)) u.length = n := by
  have h : ∀ i, i ≤ n → (u++(un n++v)).getD (u.length+i) false = decide (i < n) := by
    intro i hi
    rw [getD_right, getD_left _ _ (by rw [un_length]; omega), un, tab_getD _ (by omega)]
  exact ones_eq (fun i hi => (h i (by omega)).trans (decide_eq_true hi))
    ((h n (Nat.le_refl n)).trans (decide_eq_false (by omega)))

/-! ### Functions written piece by piece -/

/-- `f` is written by finitely many pieces, one after the other -/
def Writes (f : List Bool → List Bool) : Prop :=
  ∃ l : List Piece, ∀ w, (l.flatMap fun q => q.out w) = f w

theorem Writes.logspace {f : List Bool → List Bool} (h : Writes f) : LogSpace f := by
  obtain ⟨l,h⟩ := h
  have := logspace_pieces l
  rwa [show (fun w => l.flatMap fun q => q.out w) = f from funext h] at this

theorem Writes.append {f g : List Bool → List Bool} (h : Writes f) (k : Writes g) :
    Writes fun w => f w++g w := by
  obtain ⟨l,h⟩ := h; obtain ⟨m,k⟩ := k
  exact ⟨l++m,fun w => by dsimp only; rw [List.flatMap_append, h, k]⟩

theorem Writes.tab {n : List Bool → Nat} {b : List Bool → Nat → Bool} (h : Fn fun w _ => n w)
    (k : Cond fun w v => b w v = true) : Writes fun w => tab (n w) (b w) := by
  obtain ⟨e,h⟩ := h; obtain ⟨c,k⟩ := k
  refine ⟨[⟨e,c⟩],fun w => ?_⟩
  have h1 : ([(⟨e,c⟩ : Piece)].flatMap fun q => q.out w) =
      (List.range (e.val w 0)).map fun v => decide (c.val w v ≠ 0) := by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  refine h1.trans ?_
  rw [show e.val w 0 = n w from h w 0]
  refine List.map_congr_left fun v _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact k w v

theorem Writes.un {n : List Bool → Nat} (h : Fn fun w _ => n w) : Writes fun w => un (n w) :=
  Writes.tab (b := fun w i => decide (i < n w)) (h.add (Fn.const 1))
    ((Cond.lt Fn.var h).congr fun _ _ => decide_eq_true_iff)

/-- `A` reduces to `B` by a function computed in logarithmic space -/
def Reduces (A B : List Bool → Prop) : Prop := ∃ f, LogSpace f ∧ ∀ w, A w ↔ B (f w)

end LogSpaceModel
