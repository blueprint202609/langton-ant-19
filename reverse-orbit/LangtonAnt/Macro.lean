import LangtonAnt.Cases
/-!
# Many steps at once

`Tpl` describes a finite word: the board on the visited squares (`P` on the mask `M`), the squares whose colour
changes (`F`), the two positions.  Once a template has been run by the kernel (`Tpl.ok`), it may be applied on any
board that shows the same colours under the mask (`graft`).
-/
set_option maxRecDepth 100000
namespace Langton

theorem testBit_xor_shl (N F b i : Nat) :
    (Nat.xor N (Nat.shiftLeft F b)).testBit i = Bool.xor (N.testBit i) (decide (b ≤ i) && F.testBit (i - b)) := by
  show (N ^^^ (F <<< b)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]

/-- Transport of a finite run from a small board to a big one. -/
theorem graft {W : Nat} {o r o' r' : Int} {d1 d0 N p s B q s' e1 e0 B' q' b t}
    (h : Rel W o r 0 d1 d0 N p s) (h' : Rel W o' r' 0 d1 d0 B q s') (hp : p = q + b)
    (U : Int → Int → Prop)
    (hU : ∀ a c, U a c → (0 ≤ a + o' ∧ a + o' < W ∧ 0 ≤ c + r') ∧
      (0 ≤ a + o' + ((s.x + o) - (s'.x + o')) ∧ a + o' + ((s.x + o) - (s'.x + o')) < W) ∧
      N.testBit ((a + o').toNat + W * (c + r').toNat + b) = B.testBit ((a + o').toNat + W * (c + r').toNat))
    (hv : ∀ i, i < t → U (run i s').x (run i s').y)
    (hr : Rel W o' r' 0 e1 e0 B' q' (run t s'))
    (hlast : 0 ≤ (run t s').x + o' + ((s.x + o) - (s'.x + o')) ∧ (run t s').x + o' + ((s.x + o) - (s'.x + o')) < W)
    (hrow : 0 ≤ (s.y + r) - (s'.y + r')) :
    Rel W o r 0 e1 e0 (Nat.xor N (Nat.shiftLeft (Nat.xor B B') b)) (q' + b) (run t s) := by
  obtain ⟨p1, p2, p3, hp'⟩ := h.pos
  obtain ⟨q1, q2, q3, hq'⟩ := h'.pos
  obtain ⟨r1, r2, r3, hr'⟩ := hr.pos
  have hW : 0 < W := by omega
  generalize hdc : (s.x + o) - (s'.x + o') = dc at *
  generalize hdr : (s.y + r) - (s'.y + r') = dr at *
  -- index arithmetic
  have hbI : (b : Int) = dc + W * dr := by
    have e1 := h.p; have e2 := h'.p
    rw [← hdr, Int.mul_sub]; rw [hp] at e1; omega
  have key : ∀ i j : Int, 0 ≤ i → i < W → 0 ≤ j → 0 ≤ i + dc → i + dc < W →
      (i + dc).toNat + W * (j + dr).toNat = i.toNat + W * j.toNat + b := by
    intro i j h1 h2 h3 h4 h5
    have e1 : ((W * (j + dr).toNat : Nat) : Int) = W * j + W * dr := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.mul_add]
    have e2 : ((W * j.toNat : Nat) : Int) = W * j := by rw [Int.natCast_mul, Int.toNat_of_nonneg h3]
    omega
  have hag : Agree U (s.x - s'.x) (s.y - s'.y) s s' := by
    refine ⟨by omega, by omega, by rw [h.dx, h'.dx], by rw [h.dy, h'.dy], fun a c hac => ?_⟩
    obtain ⟨⟨u1, u2, u3⟩, ⟨u4, u5⟩, u6⟩ := hU a c hac
    rw [h.b, h'.b, cell, cell, decide_eq_true (show 0 ≤ a + o' ∧ a + o' < W ∧ 0 ≤ c + r' from ⟨u1, u2, u3⟩)]
    rw [show a + (s.x - s'.x) + o = a + o' + dc by omega, show c + (s.y - s'.y) + r = c + r' + dr by omega,
      decide_eq_true (show 0 ≤ a + o' + dc ∧ a + o' + dc < W ∧ 0 ≤ c + r' + dr from ⟨u4, u5, by omega⟩),
      key _ _ u1 u2 u3 u4 u5, u6]
  obtain ⟨hrun, _⟩ := hag.run t hv
  obtain ⟨g1, g2, g3, g4, g5⟩ := hrun
  refine ⟨fun a c => ?_, ?_, by rw [g3, hr.dx], by rw [g4, hr.dy], ?_, ?_, ?_⟩
  · -- the board
    by_cases hin : ∃ i, i < t ∧ a = (run i s).x ∧ c = (run i s).y
    · obtain ⟨i, hi, ha, hc⟩ := hin
      obtain ⟨⟨f1, f2, _⟩, _⟩ := hag.run i fun j hj => hv j (by omega)
      have hUi := hv i hi
      generalize hx : (run i s').x = x at *
      generalize hy : (run i s').y = y at *
      have ea : a = x + (s.x - s'.x) := by omega
      have ec : c = y + (s.y - s'.y) := by omega
      obtain ⟨⟨u1, u2, u3⟩, ⟨u4, u5⟩, u6⟩ := hU x y hUi
      rw [ea, ec, g5 x y hUi, hr.b, cell, cell, decide_eq_true (show 0 ≤ x + o' ∧ x + o' < W ∧ 0 ≤ y + r' from ⟨u1, u2, u3⟩)]
      rw [show x + (s.x - s'.x) + o = x + o' + dc by omega, show y + (s.y - s'.y) + r = y + r' + dr by omega,
        decide_eq_true (show 0 ≤ x + o' + dc ∧ x + o' + dc < W ∧ 0 ≤ y + r' + dr from ⟨u4, u5, by omega⟩),
        key _ _ u1 u2 u3 u4 u5, testBit_xor_shl, u6]
      rw [show (decide (b ≤ (x + o').toNat + W * (y + r').toNat + b)) = true by simp, Nat.add_sub_cancel]
      show _ = (true && Bool.xor _ (true && (B ^^^ B').testBit _))
      rw [Nat.testBit_xor]
      cases B.testBit ((x + o').toNat + W * (y + r').toNat) <;> cases B'.testBit ((x + o').toNat + W * (y + r').toNat) <;> rfl
    · have hnot : ∀ i, i < t → ¬ (a = (run i s).x ∧ c = (run i s).y) := fun i hi he => hin ⟨i, hi, he⟩
      rw [run_black_of_unvisited t s a c hnot, h.b, cell, cell]
      by_cases hw : 0 ≤ a + o ∧ a + o < W ∧ 0 ≤ c + r
      · rw [decide_eq_true hw, testBit_xor_shl]
        suffices hz : (decide (b ≤ (a + o).toNat + W * (c + r).toNat) &&
            (Nat.xor B B').testBit ((a + o).toNat + W * (c + r).toNat - b)) = false by rw [hz, Bool.xor_false]
        rw [Bool.and_eq_false_iff]
        by_cases hb : b ≤ (a + o).toNat + W * (c + r).toNat
        · right
          generalize hj : (a + o).toNat + W * (c + r).toNat - b = j
          have hj' : j + b = (a + o).toNat + W * (c + r).toNat := by omega
          -- the square of the small board with index `j`
          have hjm := Nat.mod_lt j hW
          have hjd := Nat.div_add_mod j W
          generalize hx : ((j % W : Nat) : Int) - o' = x
          generalize hy : ((j / W : Nat) : Int) - r' = y
          have hidx : (x + o').toNat + W * (y + r').toNat = j := by
            rw [show x + o' = ((j % W : Nat) : Int) by omega, show y + r' = ((j / W : Nat) : Int) by omega,
              Int.toNat_natCast, Int.toNat_natCast]; omega
          have hy0 : 0 ≤ y + r' := by rw [← hy, Int.sub_add_cancel]; exact Int.natCast_nonneg _
          have hvis : ∀ i, i < t → ¬ (x = (run i s').x ∧ y = (run i s').y) := by
            rintro i hi ⟨e1, e2⟩
            obtain ⟨⟨f1, f2, _⟩, _⟩ := hag.run i fun j hj => hv j (by omega)
            obtain ⟨⟨u1, u2, u3⟩, ⟨u4, u5⟩, _⟩ := hU _ _ (hv i hi)
            rw [← e1] at u1 u2 u4 u5; rw [← e2] at u3
            have := key _ _ u1 u2 u3 u4 u5
            rw [hidx, hj'] at this
            have hrr : 0 ≤ y + r' + dr := by omega
            obtain ⟨e3, e4⟩ := cell_inj ⟨u4, u5, hrr⟩ hw this
            exact hnot i hi ⟨by omega, by omega⟩
          have h1 := run_black_of_unvisited t s' x y hvis
          rw [hr.b, h'.b, cell, cell, hidx, decide_eq_true ⟨by omega, by omega, hy0⟩, Bool.true_and, Bool.true_and] at h1
          show (B ^^^ B').testBit j = false
          rw [Nat.testBit_xor, h1, Bool.xor_self]
        · left; simpa using hb
      · rw [decide_eq_false hw]; rfl
  · -- the position
    have := key _ _ r1 r2 r3 hlast.1 hlast.2
    rw [← hr'] at this
    rw [g1, g2, ← this, show (run t s').x + (s.x - s'.x) + o = (run t s').x + o' + dc by omega,
      show (run t s').y + (s.y - s'.y) + r = (run t s').y + r' + dr by omega, Int.natCast_add, Int.natCast_mul,
      Int.toNat_of_nonneg hlast.1, Int.toNat_of_nonneg (by omega)]
  · rw [g1]; omega
  · rw [g1]; omega
  · rw [g2]; omega

end Langton
