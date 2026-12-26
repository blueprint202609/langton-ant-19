import Decoder
/-! The whole wiring below a circuit, for every size and position:
circuit exit → register reader → south-east or south-west exit. -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Position of the circuit relative to the square of radius `radius j`.
The register is `(a,0),(a+1,0)`; the ant leaves the circuit at `(p,q)` facing west.
`h` is the size of the reader; the last two conditions are parities that the ant's invariant
`x+y+[vertical]` gives once the row of the exit has the right parity (see `wired_switch_shift`). -/
structure Fits (j : Nat) (a p q : Int) (h : Nat) : Prop where
  size : (h = 4 ∧ a % 2 = 1) ∨ (h = 5 ∧ a % 2 = 0)
  left : p ≤ a-3
  low : 5-(h:Int) ≤ q
  high : q ≤ radius j
  west : -radius j+2 ≤ p
  east : a+(h:Int)+3 ≤ radius j
  row : (q-(3-(h:Int))) % 2 = 0
  col : (a-1-p) % 2 = 0

/-- the wiring cells, without the register -/
def Wire (r a p q : Int) (h : Nat) (x y : Int) : Prop :=
  -- approach: shaft down on the left of the circuit, corridor to the reader
  (p-1 ≤ x ∧ x ≤ p ∧ 3-(h:Int) ≤ y ∧ y ≤ q ∧ ¬(x = p-1 ∧ y = q)) ∨
  (p ≤ x ∧ x ≤ a-2 ∧ 2-(h:Int) ≤ y ∧ y ≤ 3-(h:Int)) ∨
  -- reader
  (decRead h (x-(a-1)) (y-(1-(h:Int))) ∧ ¬(y = 0 ∧ (x = a ∨ x = a+1))) ∨
  -- eastern arm
  (x = a-1+(h:Int) ∧ (y = -1 ∨ y = -2)) ∨
  (a+(h:Int) ≤ x ∧ x ≤ r-1 ∧ (y = -2 ∨ y = -3)) ∨
  ((x = r-1 ∨ x = r) ∧ -r ≤ y ∧ y ≤ -3) ∨
  -- hook under the reader, then the western arm
  (x = a-1+(h:Int) ∧ -6 ≤ y ∧ y ≤ -3) ∨ (x = a+(h:Int) ∧ (y = -4 ∨ y = -5)) ∨
  (-r+1 ≤ x ∧ x ≤ a-2+(h:Int) ∧ (y = -6 ∨ y = -7)) ∨
  ((x = -r ∨ x = -r+1) ∧ -r ≤ y ∧ y ≤ -7)
instance (r a p q h x y) : Decidable (Wire r a p q h x y) := by unfold Wire; infer_instance

/-- the black cells of the wiring; all others are white -/
def Black (r a p q : Int) (h : Nat) (x y : Int) : Prop :=
  (x = p ∧ y = q) ∨ (x = p-1 ∧ 3-(h:Int) ≤ y ∧ y ≤ q-1) ∨ (y = 2-(h:Int) ∧ p ≤ x ∧ x ≤ a-2) ∨
  (x-(a-1),y-(1-(h:Int))) ∈ decCells h ∨
  (x = a-1+(h:Int) ∧ y = -2) ∨ (y = -3 ∧ a+(h:Int) ≤ x ∧ x ≤ r-1) ∨
  (x = r-1 ∧ -r+1 ≤ y ∧ y ≤ -3) ∨ (x = r ∧ y = -r) ∨
  (x = a-1+(h:Int) ∧ (y = -4 ∨ y = -5)) ∨ (y = -6 ∧ -r+1 ≤ x ∧ x ≤ a-2+(h:Int)) ∨
  (x = -r ∧ -r+1 ≤ y ∧ y ≤ -7)
instance (r a p q h x y) : Decidable (Black r a p q h x y) := by unfold Black; infer_instance

/-- the board carries the wiring, and both register cells have the colour `b` -/
def Wired (r a p q : Int) (h : Nat) (b : Bool) (s : State) : Prop :=
  (∀ x y, Wire r a p q h x y → s.black x y = decide (Black r a p q h x y)) ∧
  s.black a 0 = b ∧ s.black (a+1) 0 = b

theorem Wired.white {r a p q h b s} (w : Wired r a p q h b s) {x y : Int}
    (h1 : Wire r a p q h x y) (h2 : ¬ Black r a p q h x y) : s.black x y = false := by
  rw [w.1 x y h1]; exact decide_eq_false h2
theorem Wired.dark {r a p q h b s} (w : Wired r a p q h b s) {x y : Int}
    (h1 : Wire r a p q h x y) (h2 : Black r a p q h x y) : s.black x y = true := by
  rw [w.1 x y h1]; exact decide_eq_true h2

theorem mem_dec4 (x y : Int) : (x,y) ∈ decCells 4 ↔ (x=0∧y=1)∨(x=3∧y=2) := by
  simp [decCells]
theorem mem_dec5 (x y : Int) : (x,y) ∈ decCells 5 ↔
    (y=0∧(x=3∨x=4))∨(x=2∧y=1)∨(y=2∧0≤x∧x≤3)∨(y=3∧(x=1∨x=2))∨(x=0∧y=4) := by
  simp only [decCells, show ¬ (5=4) by decide, if_false, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  omega
theorem dec_box {h : Nat} (hh : h = 4 ∨ h = 5) {x y : Int} (hm : (x,y) ∈ decCells h) :
    0 ≤ x ∧ x < h ∧ 0 ≤ y ∧ y < h := by
  rcases hh with rfl|rfl
  · rw [mem_dec4] at hm; omega
  · rw [mem_dec5] at hm; omega

/-- `road n`: the cell is on the `n`-th piece of the list in `Wire` or `Black` -/
local macro "road" n:num : tactic => `(tactic|
  (iterate $n apply Or.inr
   first | (apply Or.inl; omega) | omega))
/-- the cell is on no black piece -/
local macro "blank" : tactic => `(tactic| (
  intro hb
  rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
  case inr.inr.inr.inl => have := dec_box (by omega) hb; omega
  all_goals omega))

/-! ### The three stages -/

/-- from the circuit exit to the reader -/
theorem approach_goes {j : Nat} {a p q : Int} {h : Nat} (f : Fits j a p q h) {b : Bool} {s : State}
    (w : Wired (radius j) a p q h b s) (hp : pose s = (p,q,-1,0)) :
    ∃ n, Goes s (a-1,3-(h:Int),1,0) (fun x y =>
      (p-1 ≤ x ∧ x ≤ p ∧ 3-(h:Int) ≤ y ∧ y ≤ q) ∨
      (p ≤ x ∧ x ≤ a-2 ∧ 2-(h:Int) ≤ y ∧ y ≤ 3-(h:Int))) n := by
  obtain ⟨hs,hl,hlow,hhi,hwe,hea,hro,hco⟩ := f
  obtain ⟨k,hk⟩ : ∃ k : Nat, q-(3-(h:Int)) = 2*(k:Int)+2 := ⟨((q-(3-(h:Int))-2)/2).toNat,by omega⟩
  obtain ⟨i,hi⟩ : ∃ i : Nat, a-1-p = 2*(i:Int) := ⟨((a-1-p)/2).toNat,by omega⟩
  have ha := shaftW k s p q hp
    (by exact w.dark (by road 0) (by road 0))
    (fun c h1 h2 => by exact w.white (by road 0) (by blank))
    (fun c h1 h2 => by exact w.dark (by road 0) (by road 1))
  rw [show q-2*(k:Int)-2 = 3-(h:Int) by omega] at ha
  have hb := corridorE i _ p (3-(h:Int)) ha.1
    (fun x h1 h2 => (ha.2 _ _ (by omega)).trans (by
      exact w.white (by road 1) (by blank)))
    (fun x h1 h2 => (ha.2 _ _ (by omega)).trans (by
      exact w.dark (by road 1) (by road 2)))
  rw [show p+2*(i:Int)=a-1 by omega] at hb
  exact ⟨_,ha.trans hb (fun x y h => by omega) (fun x y h => by omega)⟩

/-- through the reader: out at row `-1` for a white register, at row `-3` for a black one -/
theorem reader_goes {j : Nat} {a p q : Int} {h : Nat} (f : Fits j a p q h) {b : Bool} {s : State}
    (w : Wired (radius j) a p q h b s) (hp : pose s = (p,q,-1,0)) :
    ∃ n, Goes s (a-1+(h:Int),if b then -3 else -1,1,0) (fun x y =>
      (p-1 ≤ x ∧ x ≤ p ∧ 3-(h:Int) ≤ y ∧ y ≤ q) ∨
      (p ≤ x ∧ x ≤ a-2 ∧ 2-(h:Int) ≤ y ∧ y ≤ 3-(h:Int)) ∨
      (a-1 ≤ x ∧ x ≤ a-2+(h:Int) ∧ 1-(h:Int) ≤ y ∧ y ≤ 0)) n := by
  obtain ⟨n,ha⟩ := approach_goes f w hp
  obtain ⟨hs,hl,hlow,hhi,hwe,hea,hro,hco⟩ := f
  have hd := dec_goes h (by omega) b _ (a-1) (1-(h:Int))
    (by rw [show 1-(h:Int)+2=3-(h:Int) by omega]; exact ha.1) (by
      intro x y hr
      have hq : 0 ≤ x ∧ x < h ∧ 0 ≤ y ∧ y < h := by unfold decRead at hr; omega
      rw [ha.2 _ _ (by omega)]
      simp only [decState]
      split
      · rename_i hh
        obtain ⟨rfl,hx⟩ := hh
        rw [show 1-(h:Int)+((h:Int)-1)=0 by omega]
        rcases hx with rfl|rfl
        · rw [show a-1+1=a by omega]; exact w.2.1
        · rw [show a-1+2=a+1 by omega]; exact w.2.2
      · rename_i hh
        have hx : a-1+x-(a-1)=x := by omega
        have hy : 1-(h:Int)+y-(1-(h:Int))=y := by omega
        rw [w.1 _ _ (Or.inr (Or.inr (Or.inl (by rw [hx, hy]; exact ⟨hr,by omega⟩))))]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, List.contains_iff_mem]
        constructor
        · intro hb
          rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
          case inr.inr.inr.inl => rw [hx, hy] at hb; exact hb
          all_goals omega
        · intro hb
          exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hx, hy]; exact hb)))))
  have ht := ha.trans hd (R := fun x y =>
      (p-1 ≤ x ∧ x ≤ p ∧ 3-(h:Int) ≤ y ∧ y ≤ q) ∨
      (p ≤ x ∧ x ≤ a-2 ∧ 2-(h:Int) ≤ y ∧ y ≤ 3-(h:Int)) ∨
      (a-1 ≤ x ∧ x ≤ a-2+(h:Int) ∧ 1-(h:Int) ≤ y ∧ y ≤ 0)) (fun x y h => by omega)
      (fun x y h => by unfold decRead at h; omega)
  rw [show 1-(h:Int)+(h:Int)-(if b then 4 else 2) = if b then -3 else -1 by cases b <;> simp <;> omega] at ht
  exact ⟨_,ht⟩

/-- White register: down one, along the eastern arm, out at the south-east corner. -/
theorem east_goes {j : Nat} {a p q : Int} {h : Nat} (f : Fits j a p q h) {s : State}
    (w : ∀ x y, Wire (radius j) a p q h x y → y < 0 → a-1+(h:Int) ≤ x →
      s.black x y = decide (Black (radius j) a p q h x y))
    (hp : pose s = (a-1+(h:Int),-1,1,0)) :
    ∃ n, Goes s (radius j+1,-radius j,1,0) (fun x y => a-1+(h:Int) ≤ x ∧ x ≤ radius j ∧
      -radius j ≤ y ∧ y ≤ -1) n := by
  obtain ⟨hs,hl,hlow,hhi,hwe,hea,hro,hco⟩ := f
  have hr : radius j = 28+4*(j:Int) := rfl
  have white : ∀ x y, Wire (radius j) a p q h x y → y < 0 → a-1+(h:Int) ≤ x →
      ¬ Black (radius j) a p q h x y → s.black x y = false := fun x y h1 h2 h3 h4 => by
    rw [w x y h1 h2 h3]; exact decide_eq_false h4
  have dark : ∀ x y, Wire (radius j) a p q h x y → y < 0 → a-1+(h:Int) ≤ x →
      Black (radius j) a p q h x y → s.black x y = true := fun x y h1 h2 h3 h4 => by
    rw [w x y h1 h2 h3]; exact decide_eq_true h4
  obtain ⟨i,hi⟩ : ∃ i : Nat, radius j-1-(a+(h:Int)) = 2*(i:Int) :=
    ⟨((radius j-1-(a+(h:Int)))/2).toNat,by omega⟩
  have h1 := path [R,L] 1 0 (by decide) s _ _ hp
  rw [show ev [R,L] 0 0 1 0 = [(0,0,R),(0,-1,L)] by decide,
    show fin [R,L] 0 0 1 0 = (1,-1,1,0) by decide] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Int.add_zero] at h1
  have h1 := h1 ⟨by exact white _ _ (by road 3) (by omega) (by omega) (by blank),
    by exact dark _ _ (by road 3) (by omega) (by omega) (by road 4)⟩
  have h2 := armE i (12+2*j-1) _ (a-1+(h:Int)+1) (-1+ -1) h1.1
    (fun x h3 h4 => (h1.2 _ _ ⟨by omega,by omega⟩).trans (by
      exact white _ _ (by road 4) (by omega) (by omega) (by blank)))
    (fun x h3 h4 => (h1.2 _ _ ⟨by omega,by omega⟩).trans (by
      exact dark _ _ (by road 4) (by omega) (by omega) (by road 5)))
    (fun y h3 h4 => (h1.2 _ _ ⟨by omega,by omega⟩).trans (by
      exact dark _ _ (by road 5) (by omega) (by omega) (by road 6)))
    (fun y h3 h4 => (h1.2 _ _ ⟨by omega,by omega⟩).trans (by
      exact white _ _ (by road 5) (by omega) (by omega) (by blank)))
    ((h1.2 _ _ ⟨by omega,by omega⟩).trans (by
      exact dark _ _ (by road 5) (by omega) (by omega) (by road 7)))
  have hg1 : Goes s _ (fun x y => a-1+(h:Int) = x ∧ -2 ≤ y ∧ y ≤ -1) _ :=
    ⟨h1.1,fun x y hn => h1.2 x y ⟨by omega,by omega⟩⟩
  have ht := hg1.trans h2 (R := fun x y => a-1+(h:Int) ≤ x ∧ x ≤ radius j ∧
      -radius j ≤ y ∧ y ≤ -1) (fun x y h => by omega) (fun x y h => by omega)
  rw [show a-1+(h:Int)+1+2*(i:Int)+2=radius j+1 by omega,
    show (-1:Int)+ -1-2*((12+2*j-1:Nat):Int)-4=-radius j by omega] at ht
  exact ⟨_,ht⟩

/-- Black register: around the lower side of the reader, along the western arm,
out at the south-west corner. -/
theorem west_goes {j : Nat} {a p q : Int} {h : Nat} (f : Fits j a p q h) {s : State}
    (w : ∀ x y, Wire (radius j) a p q h x y → y ≤ -3 → (x < a-1+(h:Int) → y ≤ -6) →
      s.black x y = decide (Black (radius j) a p q h x y))
    (hp : pose s = (a-1+(h:Int),-3,1,0)) :
    ∃ n, Goes s (-radius j-1,-radius j,-1,0) (fun x y => -radius j ≤ x ∧ x ≤ radius j ∧
      -radius j ≤ y ∧ y ≤ -3) n := by
  obtain ⟨hs,hl,hlow,hhi,hwe,hea,hro,hco⟩ := f
  have hr : radius j = 28+4*(j:Int) := rfl
  have white : ∀ x y, Wire (radius j) a p q h x y → y ≤ -3 → (x < a-1+(h:Int) → y ≤ -6) →
      ¬ Black (radius j) a p q h x y → s.black x y = false := fun x y h1 h2 h3 h4 => by
    rw [w x y h1 h2 h3]; exact decide_eq_false h4
  have dark : ∀ x y, Wire (radius j) a p q h x y → y ≤ -3 → (x < a-1+(h:Int) → y ≤ -6) →
      Black (radius j) a p q h x y → s.black x y = true := fun x y h1 h2 h3 h4 => by
    rw [w x y h1 h2 h3]; exact decide_eq_true h4
  obtain ⟨i,hi⟩ : ∃ i : Nat, a-2+(h:Int)+radius j-1 = 2*(i:Int) :=
    ⟨((a-2+(h:Int)+radius j-1)/2).toNat,by omega⟩
  have h1 := path [R,L,R,R,L,R] 1 0 (by decide) s _ _ hp
  rw [show ev [R,L,R,R,L,R] 0 0 1 0 = [(0,0,R),(0,-1,L),(1,-1,R),(1,-2,R),(0,-2,L),(0,-3,R)] by decide,
    show fin [R,L,R,R,L,R] 0 0 1 0 = (-1,-3,-1,0) by decide] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Int.add_zero] at h1
  have h1 := h1 ⟨by exact white _ _ (by road 6) (by omega) (by omega) (by blank),
    by exact dark _ _ (by road 6) (by omega) (by omega) (by road 8),
    by exact white _ _ (by road 7) (by omega) (by omega) (by blank),
    by exact white _ _ (by road 7) (by omega) (by omega) (by blank),
    by exact dark _ _ (by road 6) (by omega) (by omega) (by road 8),
    by exact white _ _ (by road 6) (by omega) (by omega) (by blank)⟩
  have h2 := armW i (9+2*j) _ (a-1+(h:Int)+ -1) (-3+ -3) h1.1
    (fun x h3 h4 => (h1.2 _ _ ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩).trans (by
      exact dark _ _ (by road 8) (by omega) (by omega) (by road 9)))
    (fun x h3 h4 => (h1.2 _ _ ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩).trans (by
      exact white _ _ (by road 8) (by omega) (by omega) (by blank)))
    (fun y h3 h4 => (h1.2 _ _ ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩).trans (by
      exact white _ _ (by road 9) (by omega) (by omega) (by blank)))
    (fun y h3 h4 => (h1.2 _ _ ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩).trans (by
      exact dark _ _ (by road 9) (by omega) (by omega) (by road 10)))
    ((h1.2 _ _ ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩).trans (by
      exact white _ _ (by road 9) (by omega) (by omega) (by blank)))
  have hg1 : Goes s _ (fun x y => a-1+(h:Int) ≤ x ∧ x ≤ a+(h:Int) ∧ -6 ≤ y ∧ y ≤ -3) _ :=
    ⟨h1.1,fun x y hn => h1.2 x y ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩⟩
  have ht := hg1.trans h2 (R := fun x y => -radius j ≤ x ∧ x ≤ radius j ∧
      -radius j ≤ y ∧ y ≤ -3) (fun x y h => by omega) (fun x y h => by omega)
  rw [show a-1+(h:Int)+ -1-2*(i:Int)-2=-radius j-1 by omega,
    show (-3:Int)+ -3-2*((9+2*j:Nat):Int)-4=-radius j by omega] at ht
  exact ⟨_,ht⟩

/-- What happens below the circuit: the ant reaches the exit chosen by the register,
and changes nothing outside the square. -/
theorem wiring_goes {j : Nat} {a p q : Int} {h : Nat} (f : Fits j a p q h) {b : Bool} {s : State}
    (w : Wired (radius j) a p q h b s) (hp : pose s = (p,q,-1,0)) :
    ∃ n, Goes s (exitPose j (!b)) (fun x y => ¬ Far (radius j) x y) n := by
  obtain ⟨n,hr⟩ := reader_goes f w hp
  have hs := f.size
  have hl := f.left; have hhi := f.high; have hwe := f.west; have hea := f.east; have hlow := f.low
  have hrad : radius j = 28+4*(j:Int) := rfl
  cases b with
  | false =>
    obtain ⟨m,he⟩ := east_goes f (fun x y h1 h2 h3 => by
      rw [hr.2 x y (by omega)]; exact w.1 x y h1) hr.1
    exact ⟨_,hr.trans he (fun x y h => by unfold Far; omega) (fun x y h => by unfold Far; omega)⟩
  | true =>
    obtain ⟨m,he⟩ := west_goes f (fun x y h1 h2 h3 => by
      rw [hr.2 x y (by omega)]; exact w.1 x y h1) hr.1
    exact ⟨_,hr.trans he (fun x y h => by unfold Far; omega) (fun x y h => by unfold Far; omega)⟩

end Switch12
