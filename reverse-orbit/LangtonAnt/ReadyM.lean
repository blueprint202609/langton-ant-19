import LangtonAnt.Engine
/-! # The highway test with masks: the band is tested 32 rows at a time -/
set_option maxRecDepth 100000
namespace Langton

/-- masks: the finite part `ML` with its colours `PL`, 32 rows of the band `MB` -/
structure RM where
  ML : Nat
  PL : Nat
  MB : Nat
  cp : Nat
  cm : Nat
  bp : Nat
  bm : Nat
  yp : Nat

/-- the first 32 rows of the band -/
def HW.block (h : HW) : List (Int × Int) :=
  (List.range 32).flatMap fun (j : Nat) => (List.range (h.b - h.a + 1).toNat).map fun (z : Nat) =>
    (h.tau * (h.sy * (h.y1 + j)) + h.a + z, h.sy * (h.y1 + j))

def inWin (W : Nat) (o r : Int) (l : List (Int × Int)) : Bool :=
  l.all fun z => decide (0 ≤ z.1 + o ∧ z.1 + o < W ∧ 0 ≤ z.2 + r)

def RM.ok (h : HW) (W : Nat) (m : RM) : Bool :=
  (inWin W 32 32 h.low && Nat.beq (packL W 32 32 h.low) m.ML)
  && ((inWin W 32 32 (h.low.filter h.Q.contains) && Nat.beq (packL W 32 32 (h.low.filter h.Q.contains)) m.PL)
  && ((inWin W 64 64 h.block && Nat.beq (packL W 64 64 h.block) m.MB) && (Nat.ble W 735 && (decide (1 ≤ h.y1) && decide ((m.cp : Int) - m.cm = h.y1 + h.a ∧ (m.bp : Int) - m.bm = h.b ∧ (m.yp : Int) = h.y1)))))

def blk (up rgt : Bool) (W MB N2 p k : Nat) : Bool :=
  (fun D : Nat => cond up (Nat.beq (Nat.land MB (Nat.shiftRight N2 (Nat.add p D))) 0)
    (cond (Nat.ble D p) (Nat.beq (Nat.land MB (Nat.shiftRight N2 (Nat.sub p D))) 0) true))
    (Nat.mul (Nat.mul 32 k) (cond rgt (Nat.succ W) (Nat.pred W)))

/-- all squares of block `k` lie to the right or to the left of the window -/
def out (pos : Bool) (W cp cm bp bm yp px k : Nat) : Bool :=
  cond pos (Nat.ble (Nat.add W cm) (Nat.add px (Nat.add (Nat.mul 32 k) cp)))
    (Nat.ble (Nat.succ (Nat.add px bp)) (Nat.add (Nat.mul 32 k) (Nat.add yp bm)))

def readyM (h : HW) (m : RM) (W : Nat) : K := fun d1 d0 N p =>
  !d1 && (!d0 && (safe W p
    && (Nat.beq (Nat.land m.ML (Nat.shiftRight N (Nat.sub p (Nat.add 32 (Nat.mul W 32))))) m.PL
    && (Nat.beq (Nat.shiftRight N (Nat.mul W W)) 0 && (Nat.ble (Nat.div p W) W && allBelow 23
        (fun k => cond (out (decide (h.tau * h.sy = 1)) W m.cp m.cm m.bp m.bm m.yp (Nat.mod p W) k) true
          (blk (decide (h.sy = 1)) (decide (h.tau = 1)) W m.MB (Nat.shiftLeft N (Nat.add 64 (Nat.mul W 64))) p k)))))))

theorem packL_bit {W : Nat} {o r : Int} {l M} (hw : inWin W o r l = true) (hM : Nat.beq (packL W o r l) M = true) {a c : Int}
    (h : 0 ≤ a + o ∧ a + o < W ∧ 0 ≤ c + r) : M.testBit ((a + o).toNat + W * (c + r).toNat) = l.contains (a, c) := by
  rw [packL_spec l hw a c, cell, decide_eq_true h, Bool.true_and, Nat.eq_of_beq_eq_true hM]

theorem readyM_spec {h : HW} {m : RM} (hs : h.small = true) {W o r d1 d0 N p s} (hm : m.ok h W = true) (hk : h.check = true)
    (hr : Rel W o r 0 d1 d0 N p s) (hc : readyM h m W d1 d0 N p = true) : Ready h s := by
  simp only [readyM, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨rfl, rfl, hsafe, hlow, hzero, hpW, hrow⟩ := hc
  simp only [RM.ok, Bool.and_eq_true] at hm
  obtain ⟨⟨m1, m2⟩, ⟨m3, m4⟩, ⟨m5, m6⟩, hW735, hy1', hcp⟩ := hm
  obtain ⟨hcp, hbp, hyp⟩ := of_decide_eq_true hcp
  have hy1' : 1 ≤ h.y1 := of_decide_eq_true hy1'
  have hr := hr.safe hsafe
  obtain ⟨p1, p2, p3, hp⟩ := hr.pos
  have hl := hr.l; have hu := hr.u; have hd := hr.d; have hpI := hr.p
  have hW : 0 < W := by omega
  have hW735 : W ≤ 735 := Nat.le_of_ble_eq_true hW735
  simp only [HW.small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨hsy, htau⟩, hab, hy1, ha31, hb31⟩, hsm, hlN⟩ := hs
  refine ⟨by simp [HW.base, startOf], by simp [HW.base, startOf], hr.dx, hr.dy, fun a c hU => ?_⟩
  show _ = h.Q.contains (a, c)
  have hdiv : Nat.div p W = (s.y + r).toNat := by
    show p / W = _
    rw [hp, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega)]; omega
  rw [hr.b]
  rcases (inferInstance : Decidable ((a, c) ∈ h.low)) with hn | hm
  · rcases hU with hU | hU
    · -- the band
      have hq : ¬ (a, c) ∈ h.Q := by
        intro hq
        have hk2 := hk
        simp only [HW.check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hk2
        obtain ⟨⟨⟨⟨⟨_, h3⟩, _⟩, _⟩, h6⟩, _⟩ := hk2.1
        exact hn (h3 _ (h6 _ hq).1)
      have : h.Q.contains (a, c) = false := by
        rw [Bool.eq_false_iff]; simpa [List.contains_iff_mem] using hq
      rw [this, cell]
      by_cases hw : 0 ≤ a + s.x + o ∧ a + s.x + o < W ∧ 0 ≤ c + s.y + r
      · rw [Bool.and_eq_false_iff]; right
        generalize hj : (h.sy * c - h.y1).toNat = j
        have hc : h.sy * (h.y1 + j) = c := by
          have : h.y1 + (j : Int) = h.sy * c := by omega
          rw [this]; rcases hsy with e | e <;> rw [e] <;> omega
        by_cases hJ : j < 736
        · -- block k, row i
          generalize hkk : j / 32 = k at *
          generalize hii : j % 32 = i at *
          have hji : j = 32 * k + i := by omega
          have hi : i < 32 := by omega
          have hblk := allBelow_spec hrow k (by omega)
          have hmod : Nat.mod p W = (s.x + o).toNat := by
            show p % W = _
            rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hout : out (decide (h.tau * h.sy = 1)) W m.cp m.cm m.bp m.bm m.yp (Nat.mod p W) k = false := by
            rw [Bool.eq_false_iff]; intro ho
            rw [hmod] at ho
            unfold out at ho
            have hxa : a = h.tau * c + (a - h.tau * c) := by omega
            rcases hsy with e | e <;> rcases htau with f | f <;> rw [e, f] at ho <;> rw [e] at hc <;> rw [f] at hxa hU
            · have ho : Nat.ble _ _ = true := ho
              have ho : W + m.cm ≤ (s.x + o).toNat + (32 * k + m.cp) := Nat.le_of_ble_eq_true ho
              omega
            · have ho : Nat.ble _ _ = true := ho
              have ho : (s.x + o).toNat + m.bp + 1 ≤ 32 * k + (m.yp + m.bm) := Nat.le_of_ble_eq_true ho
              omega
            · have ho : Nat.ble _ _ = true := ho
              have ho : (s.x + o).toNat + m.bp + 1 ≤ 32 * k + (m.yp + m.bm) := Nat.le_of_ble_eq_true ho
              omega
            · have ho : Nat.ble _ _ = true := ho
              have ho : W + m.cm ≤ (s.x + o).toNat + (32 * k + m.cp) := Nat.le_of_ble_eq_true ho
              omega
          rw [hout, cond_false] at hblk
          have hzz : 0 ≤ a - h.tau * c - h.a ∧ a - h.tau * c - h.a < h.b - h.a + 1 := by omega
          generalize hz : (a - h.tau * c - h.a).toNat = z at *
          -- the square of the first block
          generalize hc0 : h.sy * (h.y1 + i) = c0 at *
          generalize ha0 : h.tau * c0 + h.a + z = a0 at *
          have hmem : h.block.contains (a0, c0) = true := by
            rw [List.contains_iff_mem, HW.block, List.mem_flatMap]
            refine ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨z, List.mem_range.2 (by omega), ?_⟩⟩
            rw [hc0, ha0]
          have hw0 := List.all_eq_true.1 m5 (a0, c0) (List.contains_iff_mem.1 hmem)
          simp only [decide_eq_true_eq] at hw0
          have hbit := packL_bit m5 m6 hw0
          rw [hmem] at hbit
          -- the absolute index
          have hcc0 : c = c0 + h.sy * (32 * k) := by
            rw [← hc, ← hc0]; rcases hsy with e | e <;> rw [e] <;> omega
          have haa0 : a = a0 + h.tau * (h.sy * (32 * k)) := by
            rw [← ha0]
            have : h.tau * c = h.tau * c0 + h.tau * (h.sy * (32 * k)) := by rw [hcc0, Int.mul_add]
            omega
          generalize hD : Nat.mul (Nat.mul 32 k) (cond (decide (h.tau = 1)) (Nat.succ W) (Nat.pred W)) = D at *
          have hDI : (D : Int) = 32 * k * W + h.tau * (32 * k) := by
            have e32 : ((32 : Nat) : Int) = 32 := rfl
            rw [← hD]
            show ((32 * k * (cond (decide (h.tau = 1)) (W + 1) (W - 1)) : Nat) : Int) = _
            rcases htau with e | e
            · rw [e, decide_eq_true rfl, cond_true, Nat.mul_add]; simp only [Int.natCast_add, Int.natCast_mul, e32]; omega
            · rw [e, show decide ((-1 : Int) = 1) = false by decide, cond_false, Nat.mul_sub]
              have : 32 * k * 1 ≤ 32 * k * W := Nat.mul_le_mul_left _ hW
              rw [Int.natCast_sub this]; simp only [Int.natCast_mul, e32]; omega
          have hidx : (((a + s.x + o).toNat + W * (c + s.y + r).toNat : Nat) : Int) = p + h.sy * D + (a0 + W * c0) := by
            rw [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hw.1, Int.toNat_of_nonneg hw.2.2, hpI, hDI, hcc0, haa0]
            rw [show c0 + h.sy * (32 * (k : Int)) + s.y + r = c0 + h.sy * (32 * k) + (s.y + r) by omega, Int.mul_add, Int.mul_add]
            rcases hsy with e | e <;> rcases htau with f | f <;> rw [e, f] <;>
              simp only [Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_one] <;>
              have := Int.mul_comm (W : Int) (32 * k) <;> omega
          have hidx0 : (((a0 + 64).toNat + W * (c0 + 64).toNat : Nat) : Int) = a0 + W * c0 + (64 + W * 64) := by
            rw [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hw0.1, Int.toNat_of_nonneg hw0.2.2, Int.mul_add]; omega
          have key : ∀ q : Nat, (q : Int) = p + h.sy * D → Nat.beq (Nat.land m.MB (Nat.shiftRight (Nat.shiftLeft N (Nat.add 64 (Nat.mul W 64))) q)) 0 = true →
              N.testBit ((a + s.x + o).toNat + W * (c + s.y + r).toNat) = false := by
            intro q hq hb
            have hb : m.MB &&& ((N <<< (64 + W * 64)) >>> q) = 0 := Nat.eq_of_beq_eq_true hb
            have h2 := congrArg (fun M => M.testBit ((a0 + 64).toNat + W * (c0 + 64).toNat)) hb
            simp only [Nat.testBit_and, Nat.zero_testBit, hbit, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft] at h2
            have e : q + ((a0 + 64).toNat + W * (c0 + 64).toNat) = (a + s.x + o).toNat + W * (c + s.y + r).toNat + (64 + W * 64) := by
              omega
            rw [e, Nat.add_sub_cancel] at h2
            simpa using h2
          rcases hsy with e | e
          · unfold blk at hblk
            rw [hD, e, decide_eq_true rfl] at hblk
            simp only [cond_true] at hblk
            exact key _ (by rw [e]; show ((p + D : Nat) : Int) = _; omega) hblk
          · unfold blk at hblk
            rw [hD, e, show decide ((-1 : Int) = 1) = false by decide] at hblk
            simp only [cond_false] at hblk
            have hle : D ≤ p := by
              -- otherwise the square lies below the window
              apply Nat.le_of_not_lt; intro hlt
              have h1 : h.y1 + (j : Int) ≤ s.y + r := by rw [← hc, e] at hw; omega
              have h2 : (32 * k * W : Int) ≤ W * (s.y + r) - W * i := by
                have : (32 * k : Int) + i ≤ s.y + r := by omega
                have := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ W by omega)
                rw [Int.mul_add] at this
                have e2 := Int.mul_comm (32 * k : Int) W
                omega
              have h3 : (32 * k * W : Int) ≤ W * (s.y + r) - W * h.y1 := by
                have : (32 * k : Int) + h.y1 ≤ s.y + r := by omega
                have := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ W by omega)
                rw [Int.mul_add] at this
                have e2 := Int.mul_comm (32 * k : Int) W
                omega
              rcases htau with f | f
              · -- the band runs to the left when it goes down
                rw [f] at hDI haa0
                have h4 : a + s.x + o = a0 + s.x + o - 32 * k := by rw [haa0, e]; omega
                have h5 : (a0 : Int) = c0 + h.a + z := by rw [← ha0, f]; omega
                have h6 : c0 = -(h.y1 + i) := by rw [← hc0, e]; omega
                have h7 : a + s.x + o < W := hw.2.1
                have h8 : 0 ≤ a + s.x + o := hw.1
                have h9 : (32 * k : Int) ≤ s.x + o + h.b := by omega
                have h10 : (0 : Int) ≤ W * i := Int.mul_nonneg (by omega) (by omega)
                by_cases hk0 : (32 * k : Int) ≤ s.x + o
                · omega
                · -- one full row is left
                  have hy : 1 ≤ h.y1 + (i : Int) := by omega
                  have : (W : Int) * 1 ≤ W * (h.y1 + i) := Int.mul_le_mul_of_nonneg_left hy (by omega)
                  have h12 : (32 * k * W : Int) ≤ W * (s.y + r) - W * (h.y1 + i) := by
                    have : (32 * k : Int) + (h.y1 + i) ≤ s.y + r := by omega
                    have := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ W by omega)
                    rw [Int.mul_add] at this
                    have e2 := Int.mul_comm (32 * k : Int) W
                    omega
                  omega
              · rw [f] at hDI
                have h10 : (0 : Int) ≤ W * i := Int.mul_nonneg (by omega) (by omega)
                omega
            rw [Nat.ble_eq_true_of_le hle, cond_true] at hblk
            exact key _ (by rw [e]; show ((p - D : Nat) : Int) = _; omega) hblk
        · -- above the highest or below the lowest row
          rw [hdiv] at hpW
          have hpW := Nat.le_of_ble_eq_true hpW
          have hcc : W ≤ (c + s.y + r).toNat := by
            have hc2 : c = h.y1 + j ∨ c = -(h.y1 + j) := by
              rcases hsy with e | e <;> rw [e] at hc <;> omega
            omega
          have h3 : W * W ≤ W * (c + s.y + r).toNat := Nat.mul_le_mul_left _ hcc
          have hz : N >>> (W * W) = 0 := Nat.eq_of_beq_eq_true hzero
          have h4 := congrArg (fun M => M.testBit ((a + s.x + o).toNat + W * (c + s.y + r).toNat - W * W)) hz
          simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at h4
          rwa [show W * W + ((a + s.x + o).toNat + W * (c + s.y + r).toNat - W * W)
            = (a + s.x + o).toNat + W * (c + s.y + r).toNat by omega] at h4
      · simp [hw]
    · exact (hn hU).elim
  · -- the finite part
    have h2 := hsm _ hm
    simp only at h2
    have hw0 : 0 ≤ a + 32 ∧ a + 32 < W ∧ 0 ≤ c + 32 := by omega
    have b1 := packL_bit m1 m2 hw0
    have b2 := packL_bit m3 m4 hw0
    rw [List.contains_iff_mem.2 hm] at b1
    have h1 : m.ML &&& (N >>> (p - (32 + W * 32))) = m.PL := Nat.eq_of_beq_eq_true hlow
    have h3 := congrArg (fun M => M.testBit ((a + 32).toNat + W * (c + 32).toNat)) h1
    simp only [Nat.testBit_and, b1, b2, Bool.true_and, Nat.testBit_shiftRight] at h3
    have e : p - (32 + W * 32) + ((a + 32).toNat + W * (c + 32).toNat) = (a + s.x + o).toNat + W * (c + s.y + r).toNat := by
      have e1 : (W : Int) * (c + (s.y + r)) = W * c + W * (s.y + r) := Int.mul_add ..
      have e2 : ((W * (c + s.y + r).toNat : Nat) : Int) = W * (c + (s.y + r)) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]; congr 1; omega
      have e3 : ((W * (c + 32).toNat : Nat) : Int) = W * c + W * 32 := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.mul_add]
      have e4 : (W : Int) * 32 ≤ W * (s.y + r) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    rw [e] at h3
    have hw : 0 ≤ a + s.x + o ∧ a + s.x + o < W ∧ 0 ≤ c + s.y + r := by omega
    rw [cell, decide_eq_true hw, Bool.true_and, h3, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_filter,
      List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩

end Langton
