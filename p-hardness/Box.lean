import Walk
/-! The four boxes (18 × 17 cells) and the two turns, each checked by the kernel. -/
namespace AntCircuit
open Langton Switch12
set_option maxRecDepth 100000

/-- `copyE`, `andE` are used in rows walked to the east, `copyW`, `writeW` in rows walked to the west.
A box has two rails (heights 10 and 4), a register in the middle of its top row, and writes the
register of the box below it. -/
inductive Box | copyE | andE | copyW | writeW
deriving DecidableEq

/-- black cells, as a number: bit `(x+1)+32(y+1)` is the cell `(x,y)` of the box -/
def Box.code : Box → Nat
  | copyE  => 0xcf000000a080000d12c000522b80002115c000069560004c1440003f1440001b28800018f10000298200006f4460004738800025a90000147200000f9c000000000
  | andE   => 0x8000000088000000c4000001420000029b0000032e00004117e000318c800006488000042700000c150000180e0000640320000204c000010800000090000000000
  | copyW  => 0x700000004800002fab0000097480002228400044502000146060001c7cc000147000000a320000050a400062e6200011d000000831400004a4a000031d00000060000000000
  | writeW => 0x6000000000000000000000000000000000000060000000100000000800000004000000020000000100000000806000404f8000203000001c00000003a000000060000000000

/-- walked to the west? -/
def Box.west : Box → Bool | copyE => false | andE => false | copyW => true | writeW => true

/-- rail on which the ant leaves, if it enters on rail `c` and the register has colour `t` -/
def Box.rail : Box → Bool → Bool → Bool
  | copyE,c,_ => c | andE,c,t => c && !t | copyW,c,_ => c | writeW,_,_ => false

/-- colour left in the register below -/
def Box.out : Box → Bool → Bool → Bool
  | copyE,_,t => !t | andE,_,t => !t | copyW,_,t => !t | writeW,c,_ => !c

def height (c : Bool) : Nat := if c then 10 else 4

def Box.steps : Box → Bool → Bool → Nat
  | copyE,false,true => 180 | copyE,false,false => 132 | copyE,true,true => 168 | copyE,true,false => 108
  | andE,false,true => 124 | andE,false,false => 80 | andE,true,true => 140 | andE,true,false => 88
  | copyW,false,false => 180 | copyW,false,true => 132 | copyW,true,false => 168 | copyW,true,true => 108
  | writeW,false,_ => 44 | writeW,true,_ => 36

/-- cells a box may read: its 18 × 17 cells and the register below -/
def boxV (x y : Nat) : Bool :=
  (Nat.ble 1 x && Nat.ble x 18 && Nat.ble 1 y && Nat.ble y 17) ||
    (Nat.beq y 0 && (Nat.beq x 9 || Nat.beq x 10))

/-- the window at the start: register of colour `t`, register below black (east) or white (west) -/
def Box.pic (b : Box) (t : Bool) : Nat :=
  let B := if b.west then b.code &&& (2^800-1-(2^(cell 9 17)+2^(cell 10 17))) else b.code+2^(cell 9 0)+2^(cell 10 0)
  if t then B+2^(cell 9 17)+2^(cell 10 17) else B

def entry (w c : Bool) : Nat × Nat × Nat := if w then (18,1+height c,2) else (1,1+height c,0)
def exit (w c : Bool) : Nat × Nat × Nat := if w then (0,1+height c,2) else (19,1+height c,0)

def Box.ok (b : Box) (c t : Bool) : Bool :=
  match sim boxV (b.steps c t) (b.pic t) (entry b.west c).1 (entry b.west c).2.1 (entry b.west c).2.2 with
  | some (B,x,y,d) => ((x,y,d) == exit b.west (b.rail c t)) &&
      (B.testBit (cell 9 0) == b.out c t) && (B.testBit (cell 10 0) == b.out c t)
  | none => false

/-- what the window has to show -/
def Box.want (b : Box) (t : Bool) (x y : Nat) : Bool :=
  if y = 0 then !b.west else if y = 17 ∧ (x = 9 ∨ x = 10) then t else b.code.testBit (cell x y)

theorem box_ok : ([.copyE,.andE,.copyW,.writeW] : List Box).all (fun b => [true,false].all fun c =>
    [true,false].all fun t => b.ok c t) = true := by decide +kernel

theorem pic_ok : ([.copyE,.andE,.copyW,.writeW] : List Box).all (fun b => [true,false].all fun t =>
    (List.range 32).all fun x => (List.range 18).all fun y =>
      !boxV x y || ((b.pic t).testBit (cell x y) == b.want t x y)) = true := by decide +kernel

/-- cells read by a box whose lower left cell is `(u,v)` -/
def Cells (u v x y : Int) : Prop :=
  (u ≤ x ∧ x ≤ u+17 ∧ v ≤ y ∧ y ≤ v+16) ∨ (y = v-1 ∧ (x = u+8 ∨ x = u+9))

/-- colour of the cell `(u+a,v+b)` of a box -/
def Box.at (b : Box) (x y : Int) : Bool := b.code.testBit (cell (x+1).toNat (y+1).toNat)

/-- the box is drawn at `(u,v)`, its register has colour `t`, the register below is still unused -/
structure Drawn (b : Box) (u v : Int) (t : Bool) (s : State) : Prop where
  body : ∀ x y, u ≤ x → x ≤ u+17 → v ≤ y → y ≤ v+16 → ¬(y = v+16 ∧ (x = u+8 ∨ x = u+9)) →
    s.black x y = b.at (x-u) (y-v)
  reg : ∀ x, (x = u+8 ∨ x = u+9) → s.black x (v+16) = t
  below : ∀ x, (x = u+8 ∨ x = u+9) → s.black x (v-1) = !b.west

def Box.start (b : Box) (u v : Int) (c : Bool) : Int × Int × Int × Int :=
  if b.west then (u+17,v+(height c:Int),-1,0) else (u,v+(height c:Int),1,0)
def Box.stop (b : Box) (u v : Int) (c : Bool) : Int × Int × Int × Int :=
  if b.west then (u-1,v+(height c:Int),-1,0) else (u+18,v+(height c:Int),1,0)

theorem Box.mem (b : Box) : b ∈ ([.copyE,.andE,.copyW,.writeW] : List Box) := by cases b <;> simp
theorem boxV_iff (x y : Nat) : boxV x y = true ↔
    (1 ≤ x ∧ x ≤ 18 ∧ 1 ≤ y ∧ y ≤ 17) ∨ (y = 0 ∧ (x = 9 ∨ x = 10)) := by
  simp only [boxV, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  omega

theorem pose_eq {a b a' b' : Int} {q : Int × Int} (h1 : a = a') (h2 : b = b') :
    ((a,b,q) : Int × Int × Int × Int) = (a',b',q) := by rw [h1, h2]

/-- **One box.** -/
theorem box_walk (b : Box) (u v : Int) (c t : Bool) (s : State) (hp : pose s = b.start u v c)
    (hd : Drawn b u v t s) :
    ∃ n, Walk s n (b.stop u v (b.rail c t)) (Cells u v) ∧
      ∀ x, (x = u+8 ∨ x = u+9) → (run n s).black x (v-1) = b.out c t := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 box_ok b b.mem) c (by simp))
    t (by simp)
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 pic_ok b b.mem) t (by simp)
  unfold Box.ok at h1
  split at h1
  case h_2 => simp at h1
  rename_i B x y d hs
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨he,h9⟩,h10⟩ := h1
  have hr : Rel (u-1) (v-1) boxV (b.pic t) (entry b.west c).1 (entry b.west c).2.1
      (entry b.west c).2.2 s := by
    constructor
    · rw [hp]; unfold Box.start entry
      split <;> exact pose_eq (by simp only []; omega) (by simp only []; omega)
    · intro x y hx hV
      have hy : y < 18 := by have := (boxV_iff x y).1 hV; omega
      have h3 := List.all_eq_true.1 (List.all_eq_true.1 h2 x (by simpa using hx)) y (by simpa using hy)
      rw [hV] at h3
      simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h3
      rw [h3]
      have hV' := (boxV_iff x y).1 hV
      unfold Box.want
      split
      · have := hd.below (u-1+(x:Int)) (by omega)
        rw [← this]; congr 1; omega
      · split
        · have := hd.reg (u-1+(x:Int)) (by omega)
          rw [← this]; congr 1; omega
        · rw [hd.body _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
          unfold Box.at; congr 2 <;> omega
  have hd4 : (entry b.west c).2.2 < 4 := by
    cases b.west
    · exact (by decide : 0 < 4)
    · exact (by decide : 2 < 4)
  obtain ⟨hw,hr'⟩ := sim_walk _ _ _ _ _ _ _ _ _ _ _ _ _ hd4 hr hs
  refine ⟨b.steps c t,⟨?_,fun i hi => ?_⟩,?_⟩
  · rw [hw.1]
    unfold exit at he; unfold Box.stop
    split at he <;> simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl,rfl,rfl⟩ := he
    · rename_i hb; rw [if_pos hb]; exact pose_eq (by omega) (by omega)
    · rename_i hb; rw [if_neg hb]; exact pose_eq (by omega) (by omega)
  · obtain ⟨x,y,_,hV,hX,hY⟩ := hw.2 i hi
    have hV' := (boxV_iff x y).1 hV
    unfold Cells; omega
  · intro x hx
    rcases hx with hx|hx
    · have := hr'.2 9 0 (by decide) (by decide)
      rw [h9] at this; rw [← this]; congr 1 <;> omega
    · have := hr'.2 10 0 (by decide) (by decide)
      rw [h10] at this; rw [← this]; congr 1 <;> omega

/-- drawn-ness and the output only depend on the cells of the box -/
theorem Drawn.congr {b u v t s s'} (h : Drawn b u v t s)
    (hs : ∀ x y, Cells u v x y → s'.black x y = s.black x y) : Drawn b u v t s' where
  body x y h1 h2 h3 h4 h5 := (hs x y (Or.inl ⟨h1,h2,h3,h4⟩)).trans (h.body x y h1 h2 h3 h4 h5)
  reg x hx := (hs _ _ (Or.inl (by omega))).trans (h.reg x hx)
  below x hx := (hs _ _ (Or.inr ⟨rfl,hx⟩)).trans (h.below x hx)

/-! ### The two turns -/

/-- right end: 4 columns, 34 rows; bit `(x+1)+32y` -/
def codeE : Nat := 0x200000002000000020000000200000002000000040000000a0000000a0000000a0000000a0000000a0000000a0000000a0000000a0000000a0000000a0000000400000002000000020000000200000002000000020000000000000000000000000000000000000000
/-- left end: 2 columns, 12 rows; bit `(x+3)+32y` -/
def codeW : Nat := 0x40000000200000002000000020000000200000002000000020000000200000002000000020000000200000004
def turnEV (x y : Nat) : Bool := Nat.ble 1 x && Nat.ble x 4 && Nat.ble y 33
def turnWV (x y : Nat) : Bool := Nat.ble 1 x && Nat.ble x 2 && Nat.ble y 11

theorem turnE_ok : [true,false].all (fun c =>
    match sim turnEV (if c then 46 else 22) codeE 1 (17+height c) 0 with
    | some (_,x,y,d) => (x,y,d) == (0,height (!c),2)
    | none => false) = true := by decide +kernel
theorem turnW_ok : (match sim turnWV 22 codeW 2 11 2 with
    | some (_,x,y,d) => (x,y,d) == (3,0,0)
    | none => false) = true := by decide +kernel

/-- **Right turn** with corner `(u,v)`: the upper rail becomes the lower one and vice versa. -/
theorem turnE_walk (u v : Int) (c : Bool) (s : State) (hp : pose s = (u,v+17+(height c:Int),1,0))
    (hd : ∀ x y, u ≤ x → x ≤ u+3 → v ≤ y → y ≤ v+33 →
      s.black x y = codeE.testBit (cell (x-u+1).toNat (y-v).toNat)) :
    ∃ n, Walk s n (u-1,v+(height (!c):Int),-1,0)
      (fun x y => u ≤ x ∧ x ≤ u+3 ∧ v ≤ y ∧ y ≤ v+33) := by
  have h1 := List.all_eq_true.1 turnE_ok c (by simp)
  split at h1
  case h_2 => simp at h1
  rename_i B x y d hs
  simp only [beq_iff_eq, Prod.mk.injEq] at h1
  obtain ⟨rfl,rfl,rfl⟩ := h1
  have hV : ∀ x y, turnEV x y = true → 1 ≤ x ∧ x ≤ 4 ∧ y ≤ 33 := fun x y h => by
    simp only [turnEV, Bool.and_eq_true, Nat.ble_eq] at h; omega
  have hr : Rel (u-1) v turnEV codeE 1 (17+height c) 0 s := by
    constructor
    · rw [hp]; exact pose_eq (by omega) (by omega)
    · intro x y hx h; have := hV x y h
      rw [hd _ _ (by omega) (by omega) (by omega) (by omega)]; congr 2 <;> omega
  obtain ⟨hw,-⟩ := sim_walk _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) hr hs
  refine ⟨if c then 46 else 22,⟨?_,fun i hi => ?_⟩⟩
  · rw [hw.1]; exact pose_eq (by omega) (by omega)
  · obtain ⟨x,y,_,h,hX,hY⟩ := hw.2 i hi
    have := hV x y h; omega

/-- **Left turn**: from `(u,v+11)` facing west to `(u+1,v)` facing east. -/
theorem turnW_walk (u v : Int) (s : State) (hp : pose s = (u,v+11,-1,0))
    (hd : ∀ x y, u-1 ≤ x → x ≤ u → v ≤ y → y ≤ v+11 →
      s.black x y = codeW.testBit (cell (x-u+2).toNat (y-v).toNat)) :
    ∃ n, Walk s n (u+1,v,1,0) (fun x y => u-1 ≤ x ∧ x ≤ u ∧ v ≤ y ∧ y ≤ v+11) := by
  have h1 := turnW_ok
  split at h1
  case h_2 => simp at h1
  rename_i B x y d hs
  simp only [beq_iff_eq, Prod.mk.injEq] at h1
  obtain ⟨rfl,rfl,rfl⟩ := h1
  have hV : ∀ x y, turnWV x y = true → 1 ≤ x ∧ x ≤ 2 ∧ y ≤ 11 := fun x y h => by
    simp only [turnWV, Bool.and_eq_true, Nat.ble_eq] at h; omega
  have hr : Rel (u-2) v turnWV codeW 2 11 2 s := by
    constructor
    · rw [hp]; exact pose_eq (by omega) (by omega)
    · intro x y hx h; have := hV x y h
      rw [hd _ _ (by omega) (by omega) (by omega) (by omega)]; congr 2 <;> omega
  obtain ⟨hw,-⟩ := sim_walk _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) hr hs
  refine ⟨22,⟨?_,fun i hi => ?_⟩⟩
  · rw [hw.1]; exact pose_eq (by omega) (by omega)
  · obtain ⟨x,y,_,h,hX,hY⟩ := hw.2 i hi
    have := hV x y h; omega

end AntCircuit
