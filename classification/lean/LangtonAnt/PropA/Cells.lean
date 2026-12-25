import LangtonAnt.PropA.Near
import LangtonAnt.PropA.Time
/-! # The squares of one unit: the word of a part and the wall behind it -/
set_option maxRecDepth 100000
namespace Langton.PropA
open Langton.Design

/-! ### Finite checks on the words -/

/-- the squares and headings along a word satisfy `q` -/
def scan (q : Int → Int → Bool) : List Bool → Pt → Pt → Bool
  | [], _, _ => true
  | b :: l, p, h => q p.x p.y && scan q l (p.add (turnH h b)) (turnH h b)

theorem scan_spec {q} : ∀ {l : List Bool} {p h : Pt}, scan q l p h = true → ∀ k, k < l.length → q (walk (l.take k) p h).1.x (walk (l.take k) p h).1.y = true
  | [], _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | b :: l, p, h, hs, k, hk => by
    simp only [scan, Bool.and_eq_true] at hs
    cases k with
    | zero => exact hs.1
    | succ k => exact scan_spec hs.2 k (by simpa using hk)

def boxOk (d : PD) (f : Bool) (x y : Int) : Bool :=
  decide (-12 ≤ x ∧ -2 ≤ y ∧ y ≤ d.dy f + 4 ∧ x ≤ 4 ∧ (d.p.corner = false → -9 ≤ x ∧ -1 ≤ y ∧ y ≤ d.dy f ∧ d.dx - 8 ≤ x) ∧ (d.p.corner = true → d.dx ≤ x)
    ∧ (d.p.speed ≠ -1 → x ≤ 0))

theorem box_all : ∀ d ∈ pds, ∀ f, scan (boxOk d f) (d.p.w f) ⟨0, 0⟩ ⟨1, 0⟩ = true := by
  intro d hd
  simp only [pds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem box_V : ∀ r, r < 32 → -4 ≤ (disp (V.take r)).x ∧ (disp (V.take r)).x ≤ 0 ∧ -1 ≤ (disp (V.take r)).y ∧ (disp (V.take r)).y ≤ 4 := by decide +kernel

variable {R : Rg}

/-! ### The unit -/

section
variable (R)
def pw (n : Nat) : List Bool := (R.d n).p.w (R.f n)
def pent (n : Nat) : Nat := (R.d n).p.ent (R.f n)
def pext (n : Nat) : Nat := (R.d n).p.ext (R.f n)
def pcore (n : Nat) : List Bool := (R.d n).p.core (R.f n)
/-- letters of the wall behind part `n`, up to the core of the next part -/
def wl (n : Nat) : Nat := 32 * (R.b n + 1).toNat + pent R (n + 1) - pext R n
def uword (n : Nat) : List Bool := pcore R n ++ wall (pext R n) (wl R n)
def fword (n : Nat) : List Bool := V.take (pent R n) ++ uword R n
def cell (n k : Nat) : Pt := (walk ((fword R n).take k) (R.sq n 0 0) (R.g n)).1
/-- letter number `k` of the word of part `n` followed by the wall -/
def lett (n k : Nat) : Bool := if k < (pw R n).length then (pw R n).getD k false else V.getD ((k - (pw R n).length) % 32) false
end

theorem Wk.facts (h : Wk R) (n : Nat) : pw R n = V.take (pent R n) ++ pcore R n ++ V.drop (pext R n) ∧ pent R n < 32 ∧ pext R n < 32 ∧
    (V.take (pent R n)).length = pent R n ∧ (pw R n).length = pent R n + (pcore R n).length + (32 - pext R n) := by
  obtain ⟨w1, w2, w3, _⟩ := table_facts _ ((pds_num _ (h.hd n)).1) (R.f n)
  have hV : V.length = 32 := rfl
  have e1 : (V.take (pent R n)).length = pent R n := by rw [List.length_take]; unfold pent; omega
  refine ⟨w1, w2, w3, e1, ?_⟩
  have : pw R n = V.take (pent R n) ++ pcore R n ++ V.drop (pext R n) := w1
  rw [this, List.length_append, List.length_append, e1, List.length_drop, hV]

theorem Wk.fword_len (h : Wk R) (n : Nat) : (fword R n).length = pent R n + (uword R n).length ∧ (uword R n).length = (pcore R n).length + wl R n := by
  constructor
  · unfold fword; rw [List.length_append, (h.facts n).2.2.2.1]
  · unfold uword; rw [List.length_append, wall_length]

theorem wall_take_le (a m n : Nat) : (wall a (m + n)).take m = wall a m := by
  rw [wall_add, List.take_left' (wall_length a m)]

theorem take_app (A B : List Bool) (k : Nat) : (A ++ B).take (A.length + k) = A ++ B.take k := by
  induction A with
  | nil => simp
  | cons a A ih => rw [List.length_cons, show A.length + 1 + k = (A.length + k) + 1 by omega, List.cons_append, List.take_succ_cons, ih]; rfl

/-- the word of the unit is the beginning of the word of the part followed by the wall -/
theorem Wk.fword_take (h : Wk R) (n M : Nat) (hM : wl R n ≤ 32 - pext R n + M) :
    fword R n = (pw R n ++ wall 0 M).take (fword R n).length := by
  obtain ⟨w1, _, w3, _, _⟩ := h.facts n
  have hV : V.drop (pext R n) = wall (pext R n) (32 - pext R n) := by
    have := wall_take 32 (by decide)
    rw [show 32 = pext R n + (32 - pext R n) by omega, wall_add, wall_take _ (by omega)] at this
    rw [show pext R n + (32 - pext R n) = 32 by omega, Nat.zero_add] at this
    have h2 : V.take 32 = V.take (pext R n) ++ V.drop (pext R n) := by rw [List.take_append_drop]; rfl
    rw [h2] at this
    exact (List.append_cancel_left this).symm
  have hW : V.drop (pext R n) ++ wall 0 M = wall (pext R n) (32 - pext R n + M) := by
    rw [hV, wall_add, show pext R n + (32 - pext R n) = 0 + 32 by omega, wall_mod]
  have e : pw R n ++ wall 0 M = (V.take (pent R n) ++ pcore R n) ++ wall (pext R n) (32 - pext R n + M) := by
    rw [w1, List.append_assoc (V.take (pent R n) ++ pcore R n), hW]
  have e2 : fword R n = (V.take (pent R n) ++ pcore R n) ++ wall (pext R n) (wl R n) := by unfold fword uword; rw [List.append_assoc]
  obtain ⟨z, hz⟩ : ∃ z, 32 - pext R n + M = wl R n + z := ⟨32 - pext R n + M - wl R n, by omega⟩
  rw [e, e2, List.length_append, wall_length, take_app, hz, wall_take_le]

theorem Wk.fword_take' (h : Wk R) {n k : Nat} (hk : k ≤ (fword R n).length) :
    (fword R n).take k = (pw R n).take k ++ wall 0 (k - (pw R n).length) := by
  have := h.fword_take n (wl R n + k) (by omega)
  rw [this, List.take_take, Nat.min_eq_left hk, List.take_append]
  congr 1
  obtain ⟨z, hz⟩ : ∃ z, wl R n + k = (k - (pw R n).length) + z := ⟨wl R n + k - (k - (pw R n).length), by omega⟩
  rw [hz, wall_take_le]

theorem Wk.cell_core (h : Wk R) {n k : Nat} (hk : k ≤ (fword R n).length) (hk2 : k ≤ (pw R n).length) :
    cell R n k = R.sq n (disp ((pw R n).take k)).x (disp ((pw R n).take k)).y := by
  unfold cell
  rw [h.fword_take' hk, show k - (pw R n).length = 0 by omega]
  have : wall 0 0 = [] := rfl
  rw [this, List.append_nil, walk_eq]
  exact (sq_add n 0 _ _).trans (by rw [Int.zero_add]; rfl)

theorem Wk.exit (h : Wk R) (n : Nat) : walk (pw R n) (R.sq n 0 0) (R.g n) = (R.sq (n + 1) 0 (-4 * R.b n), R.g (n + 1)) := by
  rw [walk_eq]
  have e1 : disp (pw R n) = ⟨(R.d n).dx, R.dy n⟩ := PD.disp_eq (h.hd n) (R.f n)
  have e2 : rotn (pw R n) = if R.co n then ⟨0, 1⟩ else ⟨1, 0⟩ := rotn_table ((pds_num _ (h.hd n)).1) _
  have e3 : (R.g n).mul (rotn (pw R n)) = R.g (n + 1) := by
    rw [e2, h.gs]; cases R.co n
    · simp [mul_one']
    · rfl
  rw [e3, e1]
  congr 1
  rw [sq_add, Int.zero_add]
  cases hc : R.co n
  · have := h.s0 n hc
    have g := h.gs n; rw [hc] at g; simp only [Bool.false_eq_true, if_false] at g
    unfold Rg.sq; rw [g]; congr 1; apply Pt.ext' <;> simp only [] <;> omega
  · have := h.s1 n hc
    have g := h.gs n; rw [hc] at g; simp only [if_true] at g
    unfold Rg.sq; rw [g, mul_assoc']; congr 1; apply Pt.ext' <;> simp only [Pt.mul] <;> omega

theorem Wk.cell_tail (h : Wk R) {n q r : Nat} (hr : r < 32) (hk : (pw R n).length + (32 * q + r) ≤ (fword R n).length) :
    cell R n ((pw R n).length + (32 * q + r)) = R.sq (n + 1) (disp (V.take r)).x ((disp (V.take r)).y + 4 * q - 4 * R.b n) := by
  unfold cell
  have e : wall 0 (32 * q + r) = wall 0 (32 * q) ++ V.take r := by
    rw [wall_add, ← wall_take r (by omega)]
    congr 1
    clear hk
    induction q with
    | zero => rfl
    | succ q ih => rw [← ih, show 0 + 32 * (q + 1) = (0 + 32 * q) + 32 by omega, wall_mod]
  rw [h.fword_take' hk, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, walk_append, h.exit, e, walk_wall, walk_eq]
  show ((R.sq (n + 1) 0 (-4 * R.b n)).add ((R.g (n + 1)).mul ⟨0, 4 * q⟩)).add ((R.g (n + 1)).mul (disp (V.take r))) = _
  rw [sq_add, sq_add]; congr 1; omega

/-! ### Letters -/

theorem Wk.letter (h : Wk R) {n m : Nat} (hm : m < (uword R n).length) : (uword R n)[m] = lett R n (pent R n + m) := by
  obtain ⟨_, _, _, e1, _⟩ := h.facts n
  have hl := (h.fword_len n).1
  have hk : pent R n + m + 1 ≤ (fword R n).length := by omega
  have t := h.fword_take' hk
  have a : (fword R n).getD (pent R n + m) false = (uword R n)[m] := by
    unfold fword
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), e1, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hm]; rfl
  have b : (fword R n).getD (pent R n + m) false = ((fword R n).take (pent R n + m + 1)).getD (pent R n + m) false := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega)]
  rw [← a, b, t]
  unfold lett
  rw [List.getD_eq_getElem?_getD]
  by_cases hc : pent R n + m < (pw R n).length
  · rw [if_pos hc, List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take, if_pos (by omega), List.getD_eq_getElem?_getD]
  · rw [if_neg hc, List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take, Nat.min_eq_right (by omega)]
    unfold wall
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, Nat.zero_add]

/-- the next unit begins where this one ends -/
theorem Wk.next_pose (h : Wk R) (hx : ∀ n, pext R n ≤ 32 * (R.b n + 1).toNat + pent R (n + 1)) (n : Nat) :
    walk (fword R n) (R.sq n 0 0) (R.g n) = walk (V.take (pent R (n + 1))) (R.sq (n + 1) 0 0) (R.g (n + 1)) := by
  obtain ⟨w1, _, w3, _, _⟩ := h.facts n
  have w2 := (h.facts (n + 1)).2.1
  have hx := hx n
  have hb := h.hb n
  have ex := h.exit n
  generalize hq : walk (V.take (pent R n) ++ pcore R n) (R.sq n 0 0) (R.g n) = q
  rw [w1, walk_append, hq] at ex
  have e3 : walk V (R.sq (n + 1) 0 (-4 * R.b n - 4)) (R.g (n + 1)) = (R.sq (n + 1) 0 (-4 * R.b n), R.g (n + 1)) := by
    rw [walk_eq, V_disp.1, V_disp.2, mul_one', sq_add]; congr 2; omega
  have e4 : walk (V.take (pext R n)) (R.sq (n + 1) 0 (-4 * R.b n - 4)) (R.g (n + 1)) = q := by
    rw [← List.take_append_drop (pext R n) V, walk_append] at e3
    have := walk_inj (e3.trans ex.symm)
    exact Prod.ext this.1 this.2
  have e5 : fword R n = (V.take (pent R n) ++ pcore R n) ++ wall (pext R n) (wl R n) := by unfold fword uword; rw [List.append_assoc]
  rw [e5, walk_append, hq, ← e4, ← walk_append, ← wall_take _ (by omega)]
  have e6 : wall 0 (pext R n) ++ wall (pext R n) (wl R n) = wall 0 (pext R n + wl R n) := by rw [wall_add, Nat.zero_add]
  have e7 : wall 0 (32 * (R.b n + 1).toNat + pent R (n + 1)) = wall 0 (32 * (R.b n + 1).toNat) ++ V.take (pent R (n + 1)) := by
    rw [wall_add, ← wall_take _ (by omega)]
    congr 1
    generalize (R.b n + 1).toNat = z
    induction z with
    | zero => rfl
    | succ z ih => rw [← ih, show 0 + 32 * (z + 1) = (0 + 32 * z) + 32 by omega, wall_mod]
  have : pext R n + wl R n = 32 * (R.b n + 1).toNat + pent R (n + 1) := by unfold wl; omega
  rw [e6, this, e7, walk_wall, sq_add]
  congr 2; omega

end Langton.PropA
