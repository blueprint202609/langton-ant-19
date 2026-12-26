import Wiring
/-! Final statements.  `road` and `ink` describe the wiring for every position of the register and
of the circuit exit; the size of the reader and a possible first diagonal step are chosen from the
parities, so nothing about them is left to the user. -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Square of radius `radius j`, register `(a,0),(a+1,0)`, ant leaving the circuit at `(P,Q)`
facing west.  The parity is the invariant of the ant that also holds at the two exits. -/
structure Room (j : Nat) (a P Q : Int) : Prop where
  parity : (P+Q) % 2 = 1
  left : P ≤ a-3
  above : 1 ≤ Q
  high : Q ≤ radius j
  west : -radius j+3 ≤ P
  east : a+8 ≤ radius j

def readerSize (a : Int) : Nat := if a % 2 = 1 then 4 else 5
/-- 1 when a first step down-left is needed to get into the right row, else 0 -/
def shift (a Q : Int) : Int := (Q-(3-(readerSize a:Int))) % 2

/-- the cells of the wiring, without the register -/
def road (j : Nat) (a P Q x y : Int) : Prop :=
  Wire (radius j) a (P-shift a Q) (Q-shift a Q) (readerSize a) x y ∨
  (shift a Q = 1 ∧ x = P ∧ (y = Q ∨ y = Q-1))
/-- its black cells -/
def ink (j : Nat) (a P Q x y : Int) : Prop :=
  Black (radius j) a (P-shift a Q) (Q-shift a Q) (readerSize a) x y ∨ (x = P ∧ y = Q)
instance (j a P Q x y) : Decidable (road j a P Q x y) := by unfold road; infer_instance
instance (j a P Q x y) : Decidable (ink j a P Q x y) := by unfold ink; infer_instance

theorem Room.fits {j a P Q} (r : Room j a P Q) :
    Fits j a (P-shift a Q) (Q-shift a Q) (readerSize a) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := r
  unfold shift readerSize
  split <;> constructor <;> omega

theorem size_or (a : Int) : readerSize a = 4 ∨ readerSize a = 5 := by
  unfold readerSize; split <;> simp
theorem shift_or (a Q : Int) : shift a Q = 0 ∨ shift a Q = 1 := by unfold shift; omega

theorem wire_box {r a p q : Int} {h : Nat} {x y : Int} (hh : h = 4 ∨ h = 5) (w : Wire r a p q h x y) :
    y ≤ 0 ∨ (p-1 ≤ x ∧ x ≤ p ∧ y ≤ q ∧ ¬(x = p-1 ∧ y = q)) := by
  rcases w with w|w|w|w|w|w|w|w|w|w
  case inr.inr.inl => have := w.1; unfold decRead at this; omega
  all_goals omega

theorem road_inside {j : Nat} {a P Q x y : Int} (r : Room j a P Q) (h : road j a P Q x y) :
    ¬ Far (radius j) x y := by
  have hs := size_or a
  have ht := shift_or a Q
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := r
  have hr : radius j = 28+4*(j:Int) := rfl
  unfold Far
  rcases h with w|w
  · rcases w with w|w|w|w|w|w|w|w|w|w
    case inr.inr.inl => have := w.1; unfold decRead at this; omega
    all_goals omega
  · omega

/-- The road only touches the circuit's side of row 0 in the two columns `P-2 … P` on the far left
and in the four cells around the register. -/
theorem road_above {j : Nat} {a P Q x y : Int} (h : road j a P Q x y) (hy : 0 < y) :
    P-2 ≤ x ∧ x ≤ P ∧ y ≤ Q := by
  have hs := size_or a
  have ht := shift_or a Q
  rcases h with w|w
  · have := wire_box hs w; omega
  · omega

theorem road_row0 {j : Nat} {a P Q x : Int} (r : Room j a P Q) (h : road j a P Q x 0) :
    x ≤ P ∨ x = a-1 ∨ x = a+2 := by
  have hs := size_or a
  have ht := shift_or a Q
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := r
  have hr : radius j = 28+4*(j:Int) := rfl
  rcases h with w|w
  · rcases w with w|w|w|w|w|w|w|w|w|w
    case inr.inr.inl => have := w.1; unfold decRead at this; omega
    all_goals omega
  · omega

/-- **The wiring works.**  Any board that has the 12-cell exterior, the wiring, and the bit `b`
in the register sends an ant that leaves the circuit at `(P,Q)` to the highway when `b` is white
and to the spiral when `b` is black. -/
theorem roads_switch {j : Nat} {a P Q : Int} (r : Room j a P Q) (b : Bool) (s : State)
    (hpose : pose s = (P,Q,-1,0))
    (hext : ∀ x y, Far (radius j) x y → s.black x y = (cutState j).black x y)
    (hroad : ∀ x y, road j a P Q x y → s.black x y = decide (ink j a P Q x y))
    (hreg : s.black a 0 = b ∧ s.black (a+1) 0 = b) :
    (Highway s ↔ b = false) ∧ (EventuallyPeriodic s ↔ b = false) := by
  have key : ∃ n, Goes s (exitPose j (!b)) (fun x y => ¬ Far (radius j) x y) n := by
    have f := r.fits
    have hs := size_or a
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := r
    rcases shift_or a Q with h0|h0
    · rw [h0, Int.sub_zero, Int.sub_zero] at f
      refine wiring_goes f ⟨fun x y hw => ?_,hreg⟩ hpose
      rw [hroad x y (Or.inl (by rw [h0, Int.sub_zero, Int.sub_zero]; exact hw))]
      rw [decide_eq_decide]
      unfold ink; rw [h0, Int.sub_zero, Int.sub_zero]
      exact ⟨fun h => h.elim id fun h => Or.inl h,Or.inl⟩
    · rw [h0] at f
      have e1 := path [L,R] (-1) 0 (by decide) s _ _ hpose
      rw [show ev [L,R] 0 0 (-1) 0 = [(0,0,L),(0,-1,R)] by decide,
        show fin [L,R] 0 0 (-1) 0 = (-1,-1,-1,0) by decide] at e1
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Int.add_zero] at e1
      have hb := f.low
      have hl := f.left
      have c1 : s.black P Q = true := by
        rw [hroad P Q (Or.inr ⟨h0,rfl,Or.inl rfl⟩)]; exact decide_eq_true (Or.inr ⟨rfl,rfl⟩)
      have c2 : s.black P (Q+ -1) = false := by
        rw [hroad P (Q+ -1) (Or.inr ⟨h0,rfl,by omega⟩)]
        apply decide_eq_false
        intro hi
        rcases hi with hb|hb
        · rw [h0] at hb
          have hrad : radius j = 28+4*(j:Int) := rfl
          rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
          case inr.inr.inr.inl => have := dec_box hs hb; omega
          all_goals omega
        · omega
      have e1 := e1 ⟨c1,c2⟩
      have hw : Wired (radius j) a (P-1) (Q-1) (readerSize a) b (run [L,R].length s) := by
        refine ⟨fun x y hw => ?_,?_,?_⟩
        · have hbx := wire_box hs hw
          have hlow := f.low
          have hne : ¬(P=x ∧ Q=y) ∧ ¬(P=x ∧ Q+ -1=y) := by
            rcases hw with w|w|w|w|w|w|w|w|w|w
            case inr.inr.inl => have := w.1; unfold decRead at this; omega
            all_goals omega
          rw [e1.2 x y hne, hroad x y (Or.inl (by rw [h0]; exact hw)), decide_eq_decide]
          unfold ink; rw [h0]
          exact ⟨fun h => h.elim id fun h => absurd ⟨h.1.symm,h.2.symm⟩ hne.1,Or.inl⟩
        · rw [e1.2 _ _ ⟨by omega,by omega⟩]; exact hreg.1
        · rw [e1.2 _ _ ⟨by omega,by omega⟩]; exact hreg.2
      obtain ⟨n,hn⟩ := wiring_goes f hw (e1.1.trans (by rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]))
      have hg : Goes s _ (fun x y => ¬ Far (radius j) x y) [L,R].length :=
        ⟨e1.1,fun x y h => e1.2 x y (by
          have := Decidable.of_not_not h
          unfold Far at this
          constructor <;> intro hh <;> omega)⟩
      exact ⟨_,hg.trans hn (fun _ _ h => h) (fun _ _ h => h)⟩
  obtain ⟨n,hn⟩ := key
  have he : ∀ x y, Far (radius j) x y → (run n s).black x y = (cutState j).black x y :=
    fun x y h => (hn.2 x y (fun h' => h' h)).trans (hext x y h)
  have h1 := routed_prefix_switch s j n (!b) he hn.1
  have h2 := routed_periodicity_switch s j n (!b) he hn.1
  cases b <;> exact ⟨by simpa using h1,by simpa using h2⟩

/-! ### In front of the wiring: any computation that keeps off the road -/

theorem unread (n : Nat) : ∀ (s : State) (x y : Int),
    (∀ i, i < n → ¬((run i s).x = x ∧ (run i s).y = y)) → (run n s).black x y = s.black x y := by
  induction n with
  | zero => intro s x y _; rfl
  | succ n ih =>
    intro s x y h
    rw [run, ih (step s) x y fun i hi => h (i+1) (by omega), step_black, if_neg]
    exact h 0 (by omega)

/-- **Interface for a circuit.**  Start from any board that has the exterior and the wiring.
Suppose the first `n` steps stay in the square and off the road, end at `(P,Q)` facing west,
and leave the colour `b` in both register cells.  Then the ant builds the highway exactly when
`b` is white; otherwise its turns never become periodic. -/
theorem circuit_switch {j : Nat} {a P Q : Int} (r : Room j a P Q) (b : Bool) (s : State) (n : Nat)
    (hext : ∀ x y, Far (radius j) x y → s.black x y = (cutState j).black x y)
    (hroad : ∀ x y, road j a P Q x y → s.black x y = decide (ink j a P Q x y))
    (hreads : ∀ i, i < n → ¬ Far (radius j) (run i s).x (run i s).y ∧
      ¬ road j a P Q (run i s).x (run i s).y)
    (hpose : pose (run n s) = (P,Q,-1,0))
    (hreg : (run n s).black a 0 = b ∧ (run n s).black (a+1) 0 = b) :
    (Highway s ↔ b = false) ∧ (EventuallyPeriodic s ↔ b = false) := by
  have h := roads_switch r b (run n s) hpose
    (fun x y h => (unread n s x y fun i hi hh => (hreads i hi).1 (by rw [hh.1, hh.2]; exact h)).trans
      (hext x y h))
    (fun x y h => (unread n s x y fun i hi hh => (hreads i hi).2 (by rw [hh.1, hh.2]; exact h)).trans
      (hroad x y h)) hreg
  cases b with
  | false =>
    have hh := highway_prefix (h.1.2 rfl)
    obtain ⟨N,hN⟩ := hh
    exact ⟨⟨fun _ => rfl,fun _ => ⟨N,hN⟩⟩,⟨fun _ => rfl,fun _ => ⟨104,by decide,N,hN⟩⟩⟩
  | true =>
    have hn : ¬ EventuallyPeriodic s := nonperiodic_prefix fun hh => by simpa using h.2.1 hh
    exact ⟨by simp [no_highway_of_nonperiodic hn],by simp [hn]⟩

/-! ### The hypotheses can be met: an explicit board for every position -/

/-- draw the wiring and the register into a given picture -/
def draw (j : Nat) (a P Q : Int) (b : Bool) (circ : Int → Int → Bool) (x y : Int) : Bool :=
  if road j a P Q x y then decide (ink j a P Q x y)
  else if y = 0 ∧ (x = a ∨ x = a+1) then b else circ x y

theorem reg_off_road {j : Nat} {a P Q x : Int} (r : Room j a P Q) (hx : x = a ∨ x = a+1) :
    ¬ road j a P Q x 0 := by
  intro h
  have := road_row0 r h
  have := r.left
  omega

/-- **Every size, every position, every picture of the circuit.**  The two boards (register white,
register black) are finite, agree outside the two register cells, keep the given picture right of
column `P` above row 0, and the same ant builds the highway on the first and never becomes periodic
on the second. -/
theorem every_position {j : Nat} {a P Q : Int} (r : Room j a P Q) (circ : Int → Int → Bool) :
    let s : Bool → State := fun b => ⟨board j (draw j a P Q b circ),P,Q,-1,0⟩
    (∀ b, Supported (s b)) ∧
    (∀ x y, ¬(y = 0 ∧ (x = a ∨ x = a+1)) → (s true).black x y = (s false).black x y) ∧
    (∀ b x y, 0 < y → P < x → ¬ Far (radius j) x y → (s b).black x y = circ x y) ∧
    Highway (s false) ∧ ¬ EventuallyPeriodic (s true) := by
  have hreg : ∀ b x, (x = a ∨ x = a+1) → board j (draw j a P Q b circ) x 0 = b := by
    intro b x hx
    have h1 := r.left; have h2 := r.east; have h3 := r.west
    have hf : ¬ Far (radius j) x 0 := by unfold Far; omega
    rw [board, if_neg hf, draw, if_neg (reg_off_road r hx), if_pos ⟨rfl,hx⟩]
  have main : ∀ b, _ := fun b => roads_switch r b ⟨board j (draw j a P Q b circ),P,Q,-1,0⟩ rfl
    (fun x y h => by simp only [board, if_pos h])
    (fun x y h => by simp only [board, if_neg (road_inside r h), draw, if_pos h])
    ⟨hreg b a (Or.inl rfl),hreg b (a+1) (Or.inr rfl)⟩
  refine ⟨fun b => board_supported ..,?_,?_,(main false).1.2 rfl,?_⟩
  · intro x y h
    simp only [board, draw, if_neg h]
  · intro b x y hy hx hf
    have hn : ¬ road j a P Q x y := fun h => by have := road_above h hy; omega
    simp only [board, if_neg hf, draw, if_neg hn]
    rw [if_neg (by omega)]
  · intro h; simpa using (main true).2.1 h

/-- `Room` is satisfiable: every register column and exit fits as soon as the square is large. -/
theorem room_exists (a P Q : Int) (h1 : (P+Q) % 2 = 1) (h2 : P ≤ a-3) (h3 : 1 ≤ Q) :
    ∃ j0 : Nat, ∀ j, j0 ≤ j → Room j a P Q :=
  ⟨(Q.toNat+P.natAbs+a.natAbs),fun j hj => by
    have : radius j = 28+4*(j:Int) := rfl
    constructor <;> omega⟩

end Switch12
