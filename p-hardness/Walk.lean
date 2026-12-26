import Paths
/-! Finite walks: end pose, and the set of cells the ant reads on the way. -/
namespace AntCircuit
open Langton Switch12

/-- After `n` steps the pose is `p`, and all cells read during these steps lie in `R`. -/
def Walk (s : State) (n : Nat) (p : Int × Int × Int × Int) (R : Int → Int → Prop) : Prop :=
  pose (run n s) = p ∧ ∀ i, i < n → R (run i s).x (run i s).y

theorem keep (n : Nat) : ∀ (s : State) (x y : Int),
    (∀ i, i < n → ¬((run i s).x = x ∧ (run i s).y = y)) → (run n s).black x y = s.black x y := by
  induction n with
  | zero => intro s x y _; rfl
  | succ n ih =>
    intro s x y h
    rw [run, ih (step s) x y fun i hi => h (i+1) (by omega), step_black, if_neg]
    exact h 0 (by omega)

/-- cells outside `R` keep their colour -/
theorem Walk.keep {s n p R} (h : Walk s n p R) {x y : Int} (hn : ¬ R x y) :
    (run n s).black x y = s.black x y :=
  AntCircuit.keep n s x y fun i hi hh => hn (by have := h.2 i hi; rwa [hh.1, hh.2] at this)

theorem Walk.nil {s p R} (h : pose s = p) : Walk s 0 p R := ⟨h, fun i hi => absurd hi (by omega)⟩

theorem Walk.mono {s n p R Q} (h : Walk s n p R) (hR : ∀ x y, R x y → Q x y) : Walk s n p Q :=
  ⟨h.1, fun i hi => hR _ _ (h.2 i hi)⟩

theorem Walk.trans {s n k p q R} (h1 : Walk s n p R) (h2 : Walk (run n s) k q R) :
    Walk s (n+k) q R := by
  refine ⟨by rw [run_add]; exact h2.1, fun i hi => ?_⟩
  by_cases h : i < n
  · exact h1.2 i h
  · have := h2.2 (i-n) (by omega)
    rw [← run_add, show n+(i-n)=i by omega] at this
    exact this

/-! ### A walk inside a small window, computed with natural numbers -/

/-- direction code: 0 east, 1 north, 2 west, 3 south -/
def dir : Nat → Int × Int
  | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | _ => (0,-1)

/-- cell number of `(x,y)` in a window 32 wide -/
def cell (x y : Nat) : Nat := x+32*y

def move : Nat → Nat → Nat → Option (Nat × Nat)
  | 0,x,y => some (x+1,y)
  | 1,x,y => some (x,y+1)
  | 2,x+1,y => some (x,y)
  | 3,x,y+1 => some (x,y)
  | _,_,_ => none

def turnLeft : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
def turnRight : Nat → Nat | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2

/-- `n` steps on the board with black cells `B` (bit `cell x y`), allowed to read only `V` -/
def sim (V : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | 0,B,x,y,d => some (B,x,y,d)
  | n+1,B,x,y,d =>
    if V x y && Nat.blt x 32 then
      let d' := if B.testBit (cell x y) then turnLeft d else turnRight d
      match move d' x y with
      | none => none
      | some (x',y') => sim V n (B ^^^ 2^(cell x y)) x' y' d'
    else none

/-- the state `s` looks like `(B,x,y,d)` through the window with corner `(u,v)`, on the cells `V` -/
def Rel (u v : Int) (V : Nat → Nat → Bool) (B x y d : Nat) (s : State) : Prop :=
  pose s = (u+(x:Int),v+(y:Int),dir d) ∧
  ∀ a b : Nat, a < 32 → V a b = true → s.black (u+(a:Int)) (v+(b:Int)) = B.testBit (cell a b)

def In (u v : Int) (V : Nat → Nat → Bool) (X Y : Int) : Prop :=
  ∃ a b : Nat, a < 32 ∧ V a b = true ∧ X = u+(a:Int) ∧ Y = v+(b:Int)

theorem move_ok {u v : Int} {d x y x' y' : Nat} (h : move d x y = some (x',y')) :
    (u+(x:Int)+(dir d).1 = u+(x':Int)) ∧ (v+(y:Int)+(dir d).2 = v+(y':Int)) := by
  unfold move at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    simp only [dir] <;> omega

theorem dir_left : ∀ d, d < 4 → dir (turnLeft d) = (-(dir d).2,(dir d).1) := by decide
theorem dir_right : ∀ d, d < 4 → dir (turnRight d) = ((dir d).2,-(dir d).1) := by decide
theorem left_lt (d) : turnLeft d < 4 := by unfold turnLeft; split <;> omega
theorem right_lt (d) : turnRight d < 4 := by unfold turnRight; split <;> omega

theorem sim_walk (u v : Int) (V : Nat → Nat → Bool) (n : Nat) :
    ∀ (B x y d : Nat) (s : State) (B' x' y' d' : Nat), d < 4 → Rel u v V B x y d s →
      sim V n B x y d = some (B',x',y',d') →
      Walk s n (u+(x':Int),v+(y':Int),dir d') (In u v V) ∧ Rel u v V B' x' y' d' (run n s) := by
  induction n with
  | zero =>
    intro B x y d s B' x' y' d' _ hr h
    simp only [sim, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨Walk.nil hr.1,hr⟩
  | succ n ih =>
    intro B x y d s B' x' y' d' hd hr h
    simp only [sim] at h
    split at h
    case isFalse => simp at h
    rename_i hV
    simp only [Bool.and_eq_true, Nat.blt_eq] at hV
    obtain ⟨hp,hc⟩ := hr
    have hb : s.black s.x s.y = B.testBit (cell x y) := by
      have := hc x y hV.2 hV.1
      simp only [pose, Prod.mk.injEq] at hp
      rw [hp.1, hp.2.1]; exact this
    split at h
    · simp at h
    rename_i x1 y1 hm
    have hm' := move_ok (u := u) (v := v) hm
    have hr1 : Rel u v V (B ^^^ 2^(cell x y)) x1 y1
        (if B.testBit (cell x y) then turnLeft d else turnRight d) (step s) := by
      constructor
      · simp only [pose, Prod.mk.injEq] at hp
        simp only [pose, step, hb]
        cases hB : B.testBit (cell x y) <;> simp only [hB, if_true, Bool.false_eq_true, if_false] at hm' ⊢
        · rw [dir_right d hd] at hm' ⊢
          rw [← hp.2.2] at hm' ⊢
          simp only [hp.1, hp.2.1, Prod.mk.injEq] at hm' ⊢
          exact ⟨hm'.1,hm'.2,trivial⟩
        · rw [dir_left d hd] at hm' ⊢
          rw [← hp.2.2] at hm' ⊢
          simp only [hp.1, hp.2.1, Prod.mk.injEq] at hm' ⊢
          exact ⟨hm'.1,hm'.2,trivial⟩
      · intro a b ha hab
        simp only [pose, Prod.mk.injEq] at hp
        rw [step_black, hc a b ha hab, hp.1, hp.2.1, Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases he : a = x ∧ b = y
        · obtain ⟨rfl,rfl⟩ := he
          rw [if_pos ⟨rfl,rfl⟩, ← hb, hp.1, hp.2.1, hc a b ha hab]; simp
        · have : cell x y ≠ cell a b := by
            unfold cell; intro hh; apply he; have := hV.2; omega
          rw [if_neg (by omega)]; simp [this]
    have hd1 : (if B.testBit (cell x y) then turnLeft d else turnRight d) < 4 := by
      split
      · exact left_lt d
      · exact right_lt d
    obtain ⟨hw,hr2⟩ := ih _ _ _ _ (step s) _ _ _ _ hd1 hr1 h
    refine ⟨⟨hw.1,fun i hi => ?_⟩,hr2⟩
    cases i with
    | zero =>
      simp only [pose, Prod.mk.injEq] at hp
      exact ⟨x,y,hV.2,hV.1,hp.1,hp.2.1⟩
    | succ i => exact hw.2 i (by omega)

end AntCircuit
