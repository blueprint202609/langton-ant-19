import Words
import Compile
import Exterior
/-! **The colour of one cell of the compiled board is an expression**: it is found from the numbers of inputs
and gates, the input bits, and the question "does gate `q` read wire `p`?", with arithmetic, comparisons
and fixed tables only.  No recursion over the gates and no walk of the ant is needed. -/
namespace AntCircuit
open Langton Switch12 LogSpaceModel

section
variable {p : List Bool → Nat → Nat} {r a x y : List Bool → Nat → Int}

/-! ### The exterior and the wiring -/

theorem cond_far (hr : FnZ r) (hx : FnZ x) (hy : FnZ y) :
    Cond fun w v => Far (r w v) (x w v) (y w v) := by
  unfold Far; is_expr
theorem cond_bd (n : Nat) (hx : FnZ x) (hy : FnZ y) :
    Cond fun w v => bd n (x w v) (y w v) = true := by
  have h1 : Cond fun w v => -64 ≤ x w v ∧ x w v < 64 ∧ -64 ≤ y w v ∧ y w v < 64 := by is_expr
  have h2 : Fn fun w v => (128*(y w v+64)+(x w v+64)).toNat := by is_expr
  refine (h1.and (Cond.table n h2)).congr fun w v => ?_
  simp only [bd, idx, Bool.and_eq_true, decide_eq_true_eq, Int.mul_comm (y w v+64)]
theorem fnz_squeeze (lo hi : Int) (hp : Fn p) (hx : FnZ x) :
    FnZ fun w v => squeeze lo hi (p w v) (x w v) := by
  unfold squeeze
  refine FnZ.ite ?_ (FnZ.ite ?_ ?_ ?_) (FnZ.ite ?_ ?_ (FnZ.ite ?_ ?_ ?_)) <;> is_expr
theorem cond_wire (hr : FnZ r) (ha : FnZ a) (hx : FnZ x) (hy : FnZ y) :
    Cond fun w v => Wire (r w v) (a w v) 0 5 4 (x w v) (y w v) := by
  unfold Wire decRead; is_expr
theorem cond_black (hr : FnZ r) (ha : FnZ a) (hx : FnZ x) (hy : FnZ y) :
    Cond fun w v => Black (r w v) (a w v) 0 5 4 (x w v) (y w v) := by
  unfold Black; simp only [mem_dec4]; is_expr

/-! ### The picture of the gates, without recursion -/

/-- the gate whose lines contain the cell, counted from below -/
def rowOf (x y : Int) : Nat := (if 1 ≤ x then (y-1)/34 else (y-28)/34).toNat
theorem rowOf_eq {r : Nat} {x y : Int} (h : Band r x y) : rowOf x y = r := by
  unfold Band at h; unfold rowOf; split <;> omega

theorem pic_at (N : Nat) (x y : Int) : ∀ (gs : List Gate) (k : Nat), pic N k gs x y =
    if Band (rowOf x y) x y ∧ rowOf x y < gs.length then
      band N (k+(gs.length-1-rowOf x y)) (gs.getD (gs.length-1-rowOf x y) []) x
        (y-(34*(rowOf x y:Int)+1))
    else false := by
  intro gs
  induction gs with
  | nil => intro k; simp [pic]
  | cons g rest ih =>
    intro k
    rw [pic, List.length_cons]
    by_cases h : Band rest.length x y
    · have e := rowOf_eq h
      rw [if_pos h, e, if_pos ⟨h,by omega⟩, show rest.length+1-1-rest.length = 0 by omega,
        List.getD_cons_zero, Nat.add_zero]
    · rw [if_neg h, ih]
      by_cases h1 : Band (rowOf x y) x y ∧ rowOf x y < rest.length
      · have h2 := h1.2
        rw [if_pos h1, if_pos ⟨h1.1,by omega⟩,
          show rest.length+1-1-rowOf x y = rest.length-1-rowOf x y+1 by omega, List.getD_cons_succ,
          show k+1+(rest.length-1-rowOf x y) = k+(rest.length-1-rowOf x y+1) by omega]
      · rw [if_neg h1, if_neg]
        intro ⟨h2,h3⟩
        by_cases h4 : rowOf x y = rest.length
        · rw [h4] at h2; exact h h2
        · exact h1 ⟨h2,by omega⟩

theorem boxW_at (k i : Nat) (a b : Int) :
    (boxW k i).at a b = if i = k then Box.writeW.at a b else Box.copyW.at a b := by
  unfold boxW; split <;> rfl
theorem boxE_at (g : Gate) (i : Nat) (a b : Int) :
    (boxE g i).at a b = if i ∈ g then Box.andE.at a b else Box.copyE.at a b := by
  unfold boxE; split <;> rfl

theorem cond_box (b : Box) (hx : FnZ x) (hy : FnZ y) :
    Cond fun w v => b.at (x w v) (y w v) = true := by
  have h : Fn fun w v => (x w v+1).toNat+32*(y w v+1).toNat := by is_expr
  exact Cond.table b.code h
theorem cond_band {n k : List Bool → Nat → Nat} {g : List Bool → Nat → Gate} (hn : Fn n) (hk : Fn k)
    (hx : FnZ x) (hy : FnZ y) (hg : Cond fun w v => col (x w v) ∈ g w v) :
    Cond fun w v => band (n w v) (k w v) (g w v) (x w v) (y w v) = true := by
  have hc : Fn fun w v => col (x w v) := by unfold col; is_expr
  have hm : FnZ fun w v => (x w v-1)%18 := by is_expr
  unfold band cell
  simp only [boxW_at, boxE_at]
  refine Cond.colour ?_ (Cond.table _ ?_) (Cond.colour ?_ (Cond.table _ ?_) (Cond.colour ?_
    (Cond.colour ?_ (cond_box _ hm hy) (cond_box _ hm hy))
    (Cond.colour hg (cond_box _ hm ?_) (cond_box _ hm ?_)))) <;> is_expr
theorem cond_pic {n k : List Bool → Nat} {gs : List Bool → List Gate}
    (hn : Fn fun w _ => n w) (hk : Fn fun w _ => k w) (hl : Fn fun w _ => (gs w).length)
    (hm : ∀ p q, Fn p → Fn q → Cond fun w v => p w v ∈ (gs w).getD (q w v) [])
    (hx : FnZ x) (hy : FnZ y) : Cond fun w v => pic (n w) (k w) (gs w) (x w v) (y w v) = true := by
  have hr : Fn fun w v => rowOf (x w v) (y w v) := by
    unfold rowOf; refine FnZ.toNat (FnZ.ite ?_ ?_ ?_) <;> is_expr
  have hc : Fn fun w v => col (x w v) := by unfold col; is_expr
  have hb : Cond fun w v => Band (rowOf (x w v) (y w v)) (x w v) (y w v) ∧
      rowOf (x w v) (y w v) < (gs w).length := by unfold Band; is_expr
  simp only [pic_at]
  exact Cond.colour hb (cond_band hn (by is_expr) hx (by is_expr) (hm _ _ hc (by is_expr)))
    (Cond.const _)
end

/-! ### The whole board -/

/-- the register of the output wire always lies in an odd column, so the smaller reader is used
and no diagonal step is needed -/
theorem out_reader (C : Circuit) : readerSize C.out = 4 := by
  unfold readerSize Circuit.out; rw [if_pos (by omega)]
theorem out_shift (C : Circuit) : shift C.out 5 = 0 := by
  have h := out_reader C
  show (5-(3-(readerSize C.out:Int)))%2 = 0
  omega
theorem road_out (C : Circuit) (x y : Int) :
    road C.size C.out 0 5 x y ↔ Wire (radius C.size) C.out 0 5 4 x y := by
  unfold road
  rw [out_shift, out_reader, Int.sub_zero, Int.sub_zero]
  exact ⟨fun h => h.elim id fun h => absurd h.1 (by decide),Or.inl⟩
theorem ink_out (C : Circuit) (x y : Int) :
    ink C.size C.out 0 5 x y ↔ Black (radius C.size) C.out 0 5 4 x y ∨ (x = 0 ∧ y = 5) := by
  unfold ink; rw [out_shift, out_reader, Int.sub_zero, Int.sub_zero]

/-- the four layers of the board, with the exterior given by `cut_cell` instead of a walk -/
theorem compile_cell (C : Circuit) (x : List Bool) (a c : Int) : (compile C x).black a c =
    if Far (radius C.size) a c then bd X2 (squeeze (-19) 18 C.size a) (squeeze (-13) 19 C.size c)
    else if Wire (radius C.size) C.out 0 5 4 a c then
      decide (Black (radius C.size) C.out 0 5 4 a c ∨ (a = 0 ∧ c = 5))
    else if c = 0 ∧ (a = C.out ∨ a = C.out+1) then false else C.draw x a c := by
  have e : (compile C x).black a c = if Far (radius C.size) a c then (cutState C.size).black a c
    else Switch12.draw C.size C.out 0 5 false (C.draw x) a c := rfl
  rw [e]
  by_cases h : Far (radius C.size) a c
  · rw [if_pos h, if_pos h]; exact cut_cell _ _ _ h
  · rw [if_neg h, if_neg h, Switch12.draw]
    by_cases hw : Wire (radius C.size) C.out 0 5 4 a c
    · rw [if_pos ((road_out C a c).2 hw), if_pos hw, decide_eq_decide]; exact ink_out C a c
    · rw [if_neg (fun h => hw ((road_out C a c).1 h)), if_neg hw]

section
variable {C : List Bool → Circuit} {x : List Bool → List Bool} {A B : List Bool → Nat → Int}

theorem cond_draw (hi : Fn fun w _ => (C w).inputs) (hg : Fn fun w _ => (C w).gates.length)
    (hx : ∀ p, Fn p → Cond fun w v => (x w).getD (p w v) false = true)
    (hm : ∀ p q, Fn p → Fn q → Cond fun w v => p w v ∈ (C w).gates.getD (q w v) [])
    (hA : FnZ A) (hB : FnZ B) : Cond fun w v => (C w).draw (x w) (A w v) (B w v) = true := by
  have hN : Fn fun w _ => (C w).wires := hi.add hg
  have hc : Fn fun w v => col (A w v) := by unfold col; is_expr
  unfold Circuit.draw
  refine Cond.colour ?_ ((hx _ hc).not.congr fun w v => ?_) (cond_pic hN hi hg hm hA hB)
  · unfold RegCol; is_expr
  · simp

/-- **Every cell of the compiled board is computed by an expression.**  `C w` and `x w` are any circuit and
input that depend on the word `w`; the four assumptions say that the numbers of inputs and gates, the input
bits, and "gate `q` reads wire `p`" are given by expressions. -/
theorem cond_compile (hi : Fn fun w _ => (C w).inputs) (hg : Fn fun w _ => (C w).gates.length)
    (hx : ∀ p, Fn p → Cond fun w v => (x w).getD (p w v) false = true)
    (hm : ∀ p q, Fn p → Fn q → Cond fun w v => p w v ∈ (C w).gates.getD (q w v) [])
    (hA : FnZ A) (hB : FnZ B) :
    Cond fun w v => (compile (C w) (x w)).black (A w v) (B w v) = true := by
  have hN : Fn fun w _ => (C w).wires := hi.add hg
  have hj : Fn fun w _ => (C w).size := by unfold Circuit.size; is_expr
  have hr : FnZ fun w _ => radius (C w).size := by unfold radius; is_expr
  have ho : FnZ fun w _ => (C w).out := by unfold Circuit.out; is_expr
  have hk : Cond fun w v => Black (radius (C w).size) (C w).out 0 5 4 (A w v) (B w v) ∨
      (A w v = 0 ∧ B w v = 5) := (cond_black hr ho hA hB).or (by is_expr)
  simp only [compile_cell]
  exact Cond.colour (cond_far hr hA hB) (cond_bd _ (fnz_squeeze _ _ hj hA) (fnz_squeeze _ _ hj hB))
    (Cond.colour (cond_wire hr ho hA hB) (hk.congr fun _ _ => decide_eq_true_iff)
      (Cond.colour (by is_expr) (Cond.const _) (cond_draw hi hg hx hm hA hB)))
end

end AntCircuit
