import Sweep
/-! The picture of a circuit of NAND gates, and one gate = one row east, one row west. -/
namespace AntCircuit
open Langton Switch12

/-- A gate is the list of the wires it reads; its value is the NAND of their values. -/
abbrev Gate := List Nat

def boxE (g : Gate) (i : Nat) : Box := if i ∈ g then .andE else .copyE
def boxW (k i : Nat) : Box := if i = k then .writeW else .copyW

/-- column number of a cell -/
def col (x : Int) : Nat := ((x-1)/18).toNat

/-- The 34 lines of gate `g`, which writes wire `k`, among `N` wires; `y` counts from the lowest
line of its western row. -/
def band (N k : Nat) (g : Gate) (x y : Int) : Bool :=
  if x ≤ 0 then codeW.testBit (cell (x-0+2).toNat (y-27).toNat)
  else if 18*(N:Int)+1 ≤ x then codeE.testBit (cell (x-(18*(N:Int)+1)+1).toNat y.toNat)
  else if y < 17 then (boxW k (col x)).at ((x-1)%18) y
  else (boxE g (col x)).at ((x-1)%18) (y-17)

/-- lines that belong to the gate with `r` gates below it -/
def Band (r : Nat) (x y : Int) : Prop :=
  (1 ≤ x ∧ 34*(r:Int)+1 ≤ y ∧ y ≤ 34*(r:Int)+34) ∨ (x ≤ 0 ∧ 34*(r:Int)+28 ≤ y ∧ y ≤ 34*(r:Int)+39)
instance (r x y) : Decidable (Band r x y) := by unfold Band; infer_instance

/-- picture of the gates `gs`, the first of which writes wire `k`; the last gate is lowest -/
def pic (N : Nat) : Nat → List Gate → Int → Int → Bool
  | _,[],_,_ => false
  | k,g::rest,x,y =>
    if Band rest.length x y then band N k g x (y-(34*(rest.length:Int)+1)) else pic N (k+1) rest x y

/-- column `x` belongs to a register -/
def RegCol (N : Nat) (x : Int) : Prop := 1 ≤ x ∧ x ≤ 18*(N:Int) ∧ ((x-1)%18 = 8 ∨ (x-1)%18 = 9)

/-- what the remaining `r` gates may look at, without the register row they start from -/
def Region (N r : Nat) (x y : Int) : Prop :=
  ((1 ≤ x ∧ x ≤ 18*(N:Int)+4 ∧ 1 ≤ y ∧ y ≤ 34*(r:Int)) ∨ (-1 ≤ x ∧ x ≤ 0 ∧ 28 ≤ y ∧ y ≤ 34*(r:Int)+5)) ∧
    ¬(y = 34*(r:Int) ∧ RegCol N x)

def nand (val : Nat → Bool) (g : Gate) : Bool := !g.all val
def upd (val : Nat → Bool) (k : Nat) (b : Bool) (i : Nat) : Bool := if i = k then b else val i

/-- The ant is about to evaluate the gates `gs`; wire `i` has the value `val i` (true = white). -/
structure Ready (N k : Nat) (gs : List Gate) (val : Nat → Bool) (s : State) : Prop where
  pose : pose s = (0,34*(gs.length:Int)+5,-1,0)
  body : ∀ x y, Region N gs.length x y → s.black x y = pic N k gs x y
  reg : ∀ x, RegCol N x → s.black x (34*(gs.length:Int)) = !val (col x)
  low : gs ≠ [] → ∀ x, RegCol N x → s.black x 0 = false

/-- cells read while one gate is evaluated, with `r` gates below it -/
def Zone (N r : Nat) (x y : Int) : Prop :=
  (1 ≤ x ∧ x ≤ 18*(N:Int)+4 ∧ 34*(r:Int)+1 ≤ y ∧ y ≤ 34*(r:Int)+34) ∨
  (-1 ≤ x ∧ x ≤ 0 ∧ 34*(r:Int)+28 ≤ y ∧ y ≤ 34*(r:Int)+39) ∨ (y = 34*(r:Int) ∧ RegCol N x)

theorem west_reg (k i : Nat) (a : Int) (ha : a = 8 ∨ a = 9) : (boxW k i).at a 16 = true := by
  unfold boxW Box.at
  rcases ha with rfl|rfl <;> split <;> decide +kernel
theorem east_reg (g : Gate) (i : Nat) (a : Int) (ha : a = 8 ∨ a = 9) : (boxE g i).at a 16 = false := by
  unfold boxE Box.at
  rcases ha with rfl|rfl <;> split <;> decide +kernel

theorem pic_band {N k g rest x y} (h : Band rest.length x y) :
    pic N k (g::rest) x y = band N k g x (y-(34*(rest.length:Int)+1)) := by rw [pic, if_pos h]

/-- unused registers are white -/
theorem pic_reg {N : Nat} {x : Int} (hx : RegCol N x) : ∀ (gs : List Gate) (k : Nat), gs ≠ [] →
    pic N k gs x (34*(gs.length:Int)) = false := by
  intro gs k h
  cases gs with
  | nil => exact absurd rfl h
  | cons g rest =>
    obtain ⟨h1,h2,h3⟩ := hx
    simp only [List.length_cons]
    rw [pic_band (Or.inl (by omega)), band, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show 34*((rest.length+1:Nat):Int)-(34*(rest.length:Int)+1)-17 = 16 by omega]
    exact east_reg _ _ _ h3

theorem west_E (g i) : (boxE g i).west = false := by unfold boxE; split <;> rfl
theorem west_W (k i) : (boxW k i).west = true := by unfold boxW; split <;> rfl

/-- rail after the eastern row: all the wires read so far are true -/
theorem rails_E (g : Gate) (val : Nat → Bool) : ∀ j, rails (boxE g) (fun i => !val i) true j = true ↔
    ∀ i ∈ g, i < j → val i = true := by
  intro j
  induction j with
  | zero => simp [rails]
  | succ j ih =>
    rw [rails]
    by_cases h : j ∈ g
    · rw [boxE, if_pos h, Box.rail, Bool.and_eq_true, ih]
      simp only [Bool.not_not]
      constructor
      · rintro ⟨h1,h2⟩ i hi hij
        by_cases hh : i = j
        · rw [hh]; exact h2
        · exact h1 i hi (by omega)
      · exact fun hh => ⟨fun i hi hij => hh i hi (by omega),hh j h (by omega)⟩
    · rw [boxE, if_neg h, Box.rail, ih]
      constructor
      · intro h1 i hi hij
        by_cases hh : i = j
        · rw [hh] at hi; exact absurd hi h
        · exact h1 i hi (by omega)
      · exact fun hh i hi hij => hh i hi (by omega)

theorem rails_E_end {g : Gate} {val : Nat → Bool} {N : Nat} (hg : ∀ i ∈ g, i < N) :
    rails (boxE g) (fun i => !val i) true N = !nand val g := by
  rw [Bool.eq_iff_iff, rails_E, nand, Bool.not_not, List.all_eq_true]
  exact ⟨fun h i hi => h i hi (hg i hi),fun h i hi _ => h i hi⟩

/-- the western row keeps the rail up to the box that writes -/
theorem rails_W (N k : Nat) (t : Nat → Bool) (c : Bool) (hk : k < N) :
    (∀ j, j ≤ N-1-k → rails (fun j => boxW k (N-1-j)) t c j = c) ∧
    (∀ j, N-1-k < j → j ≤ N → rails (fun j => boxW k (N-1-j)) t c j = false) := by
  have h1 : ∀ j, j ≤ N-1-k → rails (fun j => boxW k (N-1-j)) t c j = c := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro h; rw [rails, boxW, if_neg (by omega), Box.rail, ih (by omega)]
  refine ⟨h1,fun j => ?_⟩
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro h h2
    rw [rails, boxW]
    split
    · rfl
    · rw [Box.rail, ih (by omega) (by omega)]

/-- **One gate.** -/
theorem gate_walk {N k : Nat} {g : Gate} {rest : List Gate} {val : Nat → Bool} {s : State}
    (hk : k < N) (hg : ∀ i ∈ g, i < N) (h : Ready N k (g::rest) val s) :
    ∃ n, Walk s n (0,34*(rest.length:Int)+5,-1,0) (Zone N rest.length) ∧
      ∀ x, RegCol N x → (run n s).black x (34*(rest.length:Int)) = !upd val k (nand val g) (col x) := by
  obtain ⟨hp,hb,hr,hl⟩ := h
  simp only [List.length_cons] at hp hb hr
  generalize hR : rest.length = r at *
  have hpic : ∀ x y, Band r x y → pic N k (g::rest) x y = band N k g x (y-(34*(r:Int)+1)) := by
    intro x y h; rw [← hR]; exact pic_band (by rw [hR]; exact h)
  -- turn at the left end
  obtain ⟨n1,h1⟩ := turnW_walk 0 (34*(r:Int)+28) s (hp.trans (pose_eq rfl (by omega))) fun x y a b c d => by
    rw [hb x y ⟨Or.inr (by omega),fun h => by have := h.2.1; omega⟩, hpic _ _ (Or.inr (by omega)), band, if_pos b]
    congr 2 <;> omega
  -- row to the east
  have hE : ∀ i, 0 ≤ i → i < N → Drawn (boxE g i) (left false N i) (34*(r:Int)+18) (!val i) (run n1 s) := by
    intro i _ hi
    have e : left false N i = 18*(i:Int)+1 := by simp [left]
    rw [e]
    refine ⟨fun x y a b c d f => ?_,fun x hx => ?_,fun x hx => ?_⟩
    · rw [h1.keep (by omega), hb x y ⟨Or.inl (by omega),fun h => by have := h.2.2.2; omega⟩, hpic _ _ (Or.inl (by omega)), band,
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [show col x = i by unfold col; omega, show (x-1)%18 = x-(18*(i:Int)+1) by omega]
      congr 1; omega
    · have hc : RegCol N x := ⟨by omega,by omega,by omega⟩
      rw [h1.keep (by omega)]
      have := hr x hc
      rw [show col x = i by unfold col; omega] at this
      rw [← this]; congr 1
    · rw [h1.keep (by omega), hb _ _ ⟨Or.inl (by omega),fun h => by have := h.1; omega⟩, hpic _ _ (Or.inl (by omega)), band,
        if_neg (by omega), if_neg (by omega), if_pos (by omega), west_E,
        show 34*(r:Int)+18-1-(34*(r:Int)+1) = 16 by omega]
      exact west_reg _ _ _ (by omega)
  obtain ⟨n2,h2,o2⟩ := sweep false N (34*(r:Int)+18) (boxE g) (fun i => !val i) true (west_E g) N 0
    (run n1 s) (by omega) (h1.1.trans (by simp only [at_, rails, height]; exact pose_eq (by omega) (by simp; omega))) hE
  rw [rails_E_end hg] at h2
  -- turn at the right end
  have hkeep : ∀ x y, ¬(-1 ≤ x ∧ x ≤ 0) → (∀ i, i < N → ¬ Cells (left false N i) (34*(r:Int)+18) x y) →
      (run n2 (run n1 s)).black x y = s.black x y := fun x y a b =>
    (h2.keep fun ⟨i,_,h,h'⟩ => b i h h').trans (h1.keep (by omega))
  obtain ⟨n3,h3⟩ := turnE_walk (18*(N:Int)+1) (34*(r:Int)+1) (!nand val g) (run n2 (run n1 s))
    (h2.1.trans (by simp only [at_]; exact pose_eq rfl (by omega))) fun x y a b c d => by
    rw [hkeep x y (by omega) fun i hi h => by simp [Cells, left] at h; omega,
      hb x y ⟨Or.inl (by omega),fun h => by have := h.2.2.1; omega⟩, hpic _ _ (Or.inl (by omega)), band, if_neg (by omega), if_pos a]
  -- row to the west
  have hW : ∀ i, 0 ≤ i → i < N → Drawn (boxW k (N-1-i)) (left true N i) (34*(r:Int)+1) (val (N-1-i))
      (run n3 (run n2 (run n1 s))) := by
    intro i _ hi
    have e : left true N i = 18*((N-1-i:Nat):Int)+1 := by simp only [left, if_true]; omega
    rw [e]
    have hi' : N-1-i < N := by omega
    generalize N-1-i = i' at *
    refine ⟨fun x y a b c d f => ?_,fun x hx => ?_,fun x hx => ?_⟩
    · rw [h3.keep (by omega), hkeep x y (by omega) fun i hi h => by simp [Cells, left] at h; omega,
        hb x y ⟨Or.inl (by omega),fun h => by have := h.1; omega⟩, hpic _ _ (Or.inl (by omega)), band,
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show col x = i' by unfold col; omega, show (x-1)%18 = x-(18*(i':Int)+1) by omega]
    · rw [h3.keep (by omega)]
      have := o2 i' (by omega) hi' x (by simp only [left, Bool.false_eq_true, if_false]; omega)
      rw [show 34*(r:Int)+18-1 = 34*(r:Int)+1+16 by omega] at this
      rw [this]; unfold boxE; split <;> simp [Box.out]
    · have hc : RegCol N x := ⟨by omega,by omega,by omega⟩
      rw [h3.keep (by omega), hkeep _ _ (by omega) fun i hi h => by simp [Cells, left] at h; omega, west_W,
        show 34*(r:Int)+1-1 = 34*(r:Int) by omega]
      by_cases h0 : r = 0
      · subst h0; exact hl (by simp) x hc
      · rw [hb _ _ ⟨Or.inl (by omega),fun h => by have := h.1; omega⟩, pic, if_neg (by unfold Band; omega), ← hR]
        exact pic_reg hc rest (k+1) (by intro h; rw [h] at hR; simp at hR; omega)
  obtain ⟨n4,h4,o4⟩ := sweep true N (34*(r:Int)+1) (fun j => boxW k (N-1-j)) (fun j => val (N-1-j))
    (!!nand val g) (fun i => west_W _ _) N 0 _ (by omega)
    (h3.1.trans (by simp only [at_, rails, if_true]; exact pose_eq (by omega) rfl)) hW
  have hrW := rails_W N k (fun j => val (N-1-j)) (!!nand val g) hk
  rw [hrW.2 N (by omega) (Nat.le_refl N)] at h4
  refine ⟨n1+(n2+(n3+n4)),?_,fun x hx => ?_⟩
  · refine (h1.mono fun x y h => Or.inr (Or.inl (by omega))).trans
      ((h2.mono fun x y ⟨i,_,hi,h⟩ => Or.inl ?_).trans ((h3.mono fun x y h => Or.inl (by omega)).trans
        (Walk.mono (R := fun x y => ∃ i, 0 ≤ i ∧ i < N ∧ Cells (left true N i) (34*(r:Int)+1) x y)
          ⟨h4.1.trans ?_,h4.2⟩ fun x y h => ?_)))
    · simp only [Cells, left, Bool.false_eq_true, if_false] at h; omega
    · simp only [at_, if_true, height]; exact pose_eq (by omega) (by simp; omega)
    · obtain ⟨i,_,hi,h⟩ := h
      simp only [Cells, left, if_true] at h
      rcases h with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega⟩)
  · obtain ⟨hx1,hx2,hx3⟩ := hx
    have hc : ((col x:Nat):Int) = (x-1)/18 := by unfold col; omega
    have hN : col x < N := by omega
    have := o4 (N-1-col x) (by omega) (by omega) x (by simp only [left, if_true]; omega)
    rw [show N-1-(N-1-col x) = col x by omega, show 34*(r:Int)+1-1 = 34*(r:Int) by omega] at this
    rw [run_add, run_add, run_add, this]
    unfold upd
    by_cases hh : col x = k
    · rw [hrW.1 _ (by omega), if_pos hh, boxW, if_pos hh]; simp [Box.out]
    · rw [if_neg hh, boxW, if_neg hh]; rfl

/-- the state after a gate is ready for the next one -/
theorem gate_ready {N k : Nat} {g : Gate} {rest : List Gate} {val : Nat → Bool} {s : State}
    (hk : k < N) (hg : ∀ i ∈ g, i < N) (h : Ready N k (g::rest) val s) :
    ∃ n, Walk s n (0,34*(rest.length:Int)+5,-1,0) (Zone N rest.length) ∧
      Ready N (k+1) rest (upd val k (nand val g)) (run n s) := by
  obtain ⟨n,h1,h2⟩ := gate_walk hk hg h
  refine ⟨n,h1,h1.1,fun x y hr => ?_,h2,fun hne x hx => ?_⟩
  · obtain ⟨h3,h4⟩ := hr
    have hz : ¬ Zone N rest.length x y := by
      rintro (hh|hh|hh)
      · omega
      · omega
      · exact h4 hh
    rw [h1.keep hz, h.body x y ⟨by simp only [List.length_cons]; omega,fun hh => by
      have := hh.1; simp only [List.length_cons] at this; omega⟩, pic, if_neg (by unfold Band; omega)]
  · have : 0 < rest.length := List.length_pos_iff.2 hne
    rw [h1.keep (by unfold Zone; omega)]
    exact h.low (by simp) x hx

end AntCircuit
