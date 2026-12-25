import LangtonAnt.Thm1.Cases0
import LangtonAnt.Thm1.Cases1
import LangtonAnt.Thm1.Cases2
import LangtonAnt.Thm1.Cases3
import LangtonAnt.Marks.M461
import LangtonAnt.Marks.M649
/-!
# Theorem 1

The reverse orbit of the published seed with 19 black squares contains a deletion-critical board with
exactly `k` black squares if and only if `19 ≤ k ≤ 87`.
-/
set_option maxRecDepth 1000000
namespace Langton.Thm1

/-- inverse steps `n` and sizes `k` of 69 critical boards -/
def tg : List (Nat × Nat) :=
  [(0, 19), (1, 20), (2, 21), (3, 22), (4, 23), (9, 24), (10, 25), (11, 26), (14, 27), (15, 28),
   (16, 29), (29, 30), (30, 31), (31, 32), (50, 33), (51, 34), (78, 35), (79, 36), (80, 37), (95, 38),
   (96, 39), (97, 40), (138, 41), (139, 42), (140, 43), (169, 44), (190, 45), (191, 46), (192, 47), (205, 48),
   (210, 49), (213, 50), (214, 51), (215, 52), (218, 53), (221, 54), (222, 55), (223, 56), (236, 57), (237, 58),
   (238, 59), (251, 60), (252, 61), (253, 62), (272, 63), (275, 64), (276, 65), (277, 66), (318, 67), (327, 68),
   (332, 69), (333, 70), (340, 71), (341, 72), (354, 73), (357, 74), (358, 75), (359, 76), (382, 77), (383, 78),
   (384, 79), (389, 80), (396, 81), (397, 82), (398, 83), (411, 84), (412, 85), (413, 86), (432, 87)]

/-- sizes stay between 19 and 87, and the boards of `tg` have the right size and only good labels -/
def f (n : Nat) (lab : List (Nat × Nat)) : Bool :=
  Nat.ble 19 lab.length && (Nat.ble lab.length 87
    && tg.all fun z => cond (Nat.beq z.1 n) (Nat.beq lab.length z.2 && allGood G lab) true)

def lab0 : List (Nat × Nat) :=
  [(18040, 0), (16633, 0), (17161, 0), (17337, 0), (17865, 0), (18217, 0), (16106, 0), (18045, 0), (19277, 0), (16638, 0),
   (18750, 0), (19278, 0), (16991, 0), (19103, 0), (16992, 0), (18928, 0), (17169, 0), (17346, 0), (17522, 0)]

theorem lab0_ok : Lab W o r (flip s0) 0 lab0 := lab_zero (by decide +kernel)

theorem scan_run : guard W (flipK W (scan W f 460 0 lab0)) false false N0 p0 = true := by decide +kernel

theorem labs {n : Nat} (hn : n ≤ 460) : ∃ lab, Lab W o r (flip s0) n lab ∧ f n lab = true := by
  obtain ⟨h1, h2⟩ := guard_spec rel0 scan_run
  exact scan_spec 460 ((h1.mono (m' := 0 + 1) (by omega)).flip) lab0_ok h2 n (by omega) (by omega)

theorem seeds {u v : Int} (h : s0.black u v = true) : Highway (erase s0 u v) := by
  have h : cells.contains (u, v) = true := h
  rw [List.contains_iff_mem] at h
  have hc : (cells.all fun z => seedT.any fun c => dec W o r c.1 == z) = true := by decide +kernel
  obtain ⟨c, hc, he⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc _ h)
  have := seedK_spec rel0 (allK_spec seeds_ok c hc)
  rw [eq_of_beq he] at this
  exact this

theorem marks {l : Nat} (hl : l < 460) (hG : G.testBit (l + 1) = true) :
    Highway (erase (rev (l + 1) s0) (rev (l + 1) s0).x (rev (l + 1) s0).y) := by
  have hc : ((List.range 460).all fun l => !(Nat.beq (Nat.land 1 (Nat.shiftRight G (l + 1))) 1) ||
      tables.any fun t => t.any fun c => Nat.beq c.1 (l + 1)) = true := by decide +kernel
  have h1 := List.all_eq_true.1 hc l (List.mem_range.2 hl)
  rw [land_one, hG] at h1
  have h1 : (tables.any fun t => t.any fun c => Nat.beq c.1 (l + 1)) = true := h1
  obtain ⟨t, ht, h2⟩ := List.any_eq_true.1 h1
  obtain ⟨c, hc, h3⟩ := List.any_eq_true.1 h2
  rw [← Nat.eq_of_beq_eq_true h3]
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact markK_spec rel0 (allK_spec c0_0 c hc)
  · exact markK_spec rel0 (allK_spec c0_1 c hc)
  · exact markK_spec rel0 (allK_spec c0_2 c hc)
  · exact markK_spec rel0 (allK_spec c0_3 c hc)
  · exact markK_spec rel0 (allK_spec c1_0 c hc)
  · exact markK_spec rel0 (allK_spec c1_1 c hc)
  · exact markK_spec rel0 (allK_spec c1_2 c hc)
  · exact markK_spec rel0 (allK_spec c1_3 c hc)
  · exact markK_spec rel0 (allK_spec c2_0 c hc)
  · exact markK_spec rel0 (allK_spec c2_1 c hc)
  · exact markK_spec rel0 (allK_spec c2_2 c hc)
  · exact markK_spec rel0 (allK_spec c2_3 c hc)
  · exact markK_spec rel0 (allK_spec c3_0 c hc)
  · exact markK_spec rel0 (allK_spec c3_1 c hc)
  · exact markK_spec rel0 (allK_spec c3_2 c hc)
  · exact markK_spec rel0 (allK_spec c3_3 c hc)

/-! ### The mark 461 -/

/-- the board after 461 inverse steps without the mark 461 -/
def l461 : List (Int × Int) :=
  [(-4, -7), (-5, -7), (1, -6), (0, -6), (-5, -6), (-6, -6), (4, -5), (3, -5), (2, -5), (1, -5),
   (-1, -5), (-2, -5), (-4, -5), (-5, -5), (-7, -5), (5, -4), (2, -4), (0, -4), (-2, -4), (-4, -4),
   (-7, -4), (4, -3), (-6, -3), (7, -2), (1, -2), (-2, -2), (-3, -2), (7, -1), (2, -1), (0, -1),
   (-4, -1), (7, 0), (3, 0), (1, 0), (0, 0), (-2, 0), (-4, 0), (10, 1), (8, 1), (5, 1),
   (4, 1), (0, 1), (-2, 1), (-5, 1), (-7, 1), (5, 2), (4, 2), (2, 2), (0, 2), (-1, 2),
   (-5, 2), (-6, 2), (-7, 2), (8, 3), (7, 3), (4, 3), (3, 3), (2, 3), (1, 3), (0, 3),
   (-1, 3), (-2, 3), (-3, 3), (-6, 3), (10, 4), (7, 4), (6, 4), (3, 4), (0, 4), (-1, 4),
   (-4, 4), (-5, 4), (9, 5), (8, 5), (5, 5), (4, 5), (1, 5), (5, 6), (0, 6), (1, 7),
   (6, 10), (8, 11), (7, 12), (6, 13), (5, 13)]

theorem b461 : (rev 461 s0).black (0) (-5) = true ∧ erase (rev 461 s0) (0) (-5) = boardOf l461 (0) (-5) (-1) 0 := by
  have h := markBoardK_spec (W := W) (o := o) (r := r) (j := 461) (l := l461) (e1 := true) (e0 := true) (x := 0) (y := -5)
    rel0 (by decide +kernel)
  have hx : (rev 461 s0).x = 0 := congrArg State.x h.2
  have hy : (rev 461 s0).y = -5 := congrArg State.y h.2
  rw [hx, hy] at h; exact h

/-- erasing the mark 461 leaves a spiral: the turns never become periodic -/
theorem spiral461 (P : Nat) (hP : 0 < P) :
    ¬ ∃ N, ∀ t, N ≤ t → turnAt (erase (rev 461 s0) (0) (-5)) (t + P) = turnAt (erase (rev 461 s0) (0) (-5)) t := by
  rw [b461.2]
  have hs : M461.start = boardOf (l461.map fun p => (p.2 + (-6), -p.1 + (3))) (-5 + (-6)) (-(0) + (3)) 0 (-(-1)) := by
    have : M461.cells = l461.map fun p => (p.2 + (-6), -p.1 + (3)) := by decide +kernel
    rw [← this]; rfl
  have ht : ∀ t, turnAt (boardOf l461 (0) (-5) (-1) 0) t = M461.turn t := by
    intro t
    rw [← turnAt_boardOf_rot l461 (-6) (3), ← hs]; rfl
  simp only [ht]
  exact M461.never_periodic P hP

theorem not_highway461 : ¬ Highway (erase (rev 461 s0) (0) (-5)) :=
  fun h => spiral461 104 (by decide) h.periodic

/-! ### The mark 649 -/

/-- the board after 649 inverse steps without the mark 649 -/
def l649 : List (Int × Int) :=
  [(-1, -8), (-2, -8), (-1, -7), (-3, -7), (-4, -7), (-5, -7), (1, -6), (0, -6), (-2, -6), (-4, -6),
   (-5, -6), (-6, -6), (4, -5), (3, -5), (2, -5), (0, -5), (-1, -5), (-5, -5), (-7, -5), (5, -4),
   (3, -4), (2, -4), (1, -4), (0, -4), (-2, -4), (-3, -4), (-7, -4), (4, -3), (3, -3), (1, -3),
   (-3, -3), (-5, -3), (-6, -3), (7, -2), (0, -2), (-2, -2), (-6, -2), (7, -1), (2, -1), (-1, -1),
   (-7, -1), (7, 0), (3, 0), (1, 0), (-1, 0), (-2, 0), (-7, 0), (10, 1), (8, 1), (5, 1),
   (4, 1), (-1, 1), (-2, 1), (-6, 1), (-7, 1), (5, 2), (4, 2), (2, 2), (0, 2), (-1, 2),
   (-2, 2), (-4, 2), (-8, 2), (8, 3), (7, 3), (4, 3), (3, 3), (2, 3), (1, 3), (0, 3),
   (-2, 3), (-5, 3), (-6, 3), (-7, 3), (-8, 3), (-9, 3), (10, 4), (7, 4), (6, 4), (3, 4),
   (0, 4), (-2, 4), (-3, 4), (-7, 4), (-8, 4), (-9, 4), (9, 5), (8, 5), (5, 5), (4, 5),
   (1, 5), (-1, 5), (-2, 5), (-3, 5), (-4, 5), (-5, 5), (-8, 5), (5, 6), (0, 6), (-2, 6),
   (-3, 6), (-6, 6), (-7, 6), (1, 7), (6, 10), (8, 11), (7, 12), (6, 13), (5, 13)]

theorem b649 : (rev 649 s0).black (-2) (-7) = true ∧ erase (rev 649 s0) (-2) (-7) = boardOf l649 (-2) (-7) (-1) 0 := by
  have h := markBoardK_spec (W := W) (o := o) (r := r) (j := 649) (l := l649) (e1 := true) (e0 := true) (x := -2) (y := -7)
    rel0 (by decide +kernel)
  have hx : (rev 649 s0).x = -2 := congrArg State.x h.2
  have hy : (rev 649 s0).y = -7 := congrArg State.y h.2
  rw [hx, hy] at h; exact h

/-- erasing the mark 649 leaves a spiral: the turns never become periodic -/
theorem spiral649 (P : Nat) (hP : 0 < P) :
    ¬ ∃ N, ∀ t, N ≤ t → turnAt (erase (rev 649 s0) (-2) (-7)) (t + P) = turnAt (erase (rev 649 s0) (-2) (-7)) t := by
  rw [b649.2]
  have hs : M649.start = boardOf (l649.map fun p => (p.2 + (-6), -p.1 + (3))) (-7 + (-6)) (-(-2) + (3)) 0 (-(-1)) := by
    have : M649.cells = l649.map fun p => (p.2 + (-6), -p.1 + (3)) := by decide +kernel
    rw [← this]; rfl
  have ht : ∀ t, turnAt (boardOf l649 (-2) (-7) (-1) 0) t = M649.turn t := by
    intro t
    rw [← turnAt_boardOf_rot l649 (-6) (3), ← hs]; rfl
  simp only [ht]
  exact M649.never_periodic P hP

theorem not_highway649 : ¬ Highway (erase (rev 649 s0) (-2) (-7)) :=
  fun h => spiral649 104 (by decide) h.periodic

/-- the mark 461 stays until step 652 -/
theorem stay461 : ∀ t, 461 ≤ t → t < 652 → dec W o r 16104 ≠ ((run t (flip s0)).x, (run t (flip s0)).y) := by
  have h : revK W 460 (lastK W 16104 192 (fun _ _ _ _ => true)) false false N0 p0 = true := by decide +kernel
  obtain ⟨_, _, _, _, h1, h2⟩ := revK_spec 460 rel0 h
  have h3 := (lastK_spec (by decide) h1 h2).2.1
  intro t ht1 ht2
  have := h3 (t - 460) (by omega) (by omega)
  rwa [← run_add, show 460 + (t - 460) = t by omega] at this

/-- the mark 649 stays for ever: the reversed ant builds a highway that never comes back to it -/
theorem stay649 : ∀ t, 649 ≤ t → dec W o r 15750 ≠ ((run t (flip s0)).x, (run t (flip s0)).y) := by
  have h : revK W 648 (lastK W 15750 1214 (readyOff (hws 1) W 15750)) false false N0 p0 = true := by decide +kernel
  obtain ⟨_, _, _, _, h1, h2⟩ := revK_spec 648 rel0 h
  obtain ⟨_, h3, _, _, _, _, h4, h5⟩ := lastK_spec (by decide) h1 h2
  intro t ht1
  by_cases ht2 : t < 1862
  · have := h3 (t - 648) (by omega) (by omega)
    rwa [← run_add, show 648 + (t - 648) = t by omega] at this
  · have := readyOff_spec (hws_ok 1) h4 h5 (t - 1862)
    rwa [← run_add, ← run_add, show 648 + (1214 + (t - 1862)) = t by omega] at this

theorem none_after {n : Nat} (hn : 461 ≤ n) : ¬ Critical (rev n s0) := by
  by_cases h : n ≤ 652
  · refine not_critical (j := 461) (by omega) b461.1 (fun t h1 h2 h3 => stay461 t h1 (by omega) ?_) not_highway461
    rw [← h3]; decide
  · refine not_critical (j := 649) (by omega) b649.1 (fun t h1 h2 h3 => stay649 t h1 ?_) not_highway649
    rw [← h3]; decide

/-- **Theorem 1.**  The reverse orbit of the published 19-square seed contains a board with exactly `k`
black squares on which erasing any single black square leads to the standard highway
if and only if `19 ≤ k ≤ 87`. -/
theorem critical_sizes (k : Nat) :
    (∃ n, HasBlack k (rev n s0) ∧ Critical (rev n s0)) ↔ 19 ≤ k ∧ k ≤ 87 := by
  have hb : ∀ {n lab}, Lab W o r (flip s0) n lab → HasBlack lab.length (rev n s0) := by
    intro n lab h
    obtain ⟨l, h1, h2, h3⟩ := h.hasBlack
    exact ⟨l, h1, h2, fun a c => by rw [rev_black]; exact h3 a c⟩
  constructor
  · rintro ⟨n, h1, h2⟩
    by_cases hn : n ≤ 460
    · obtain ⟨lab, h3, h4⟩ := labs hn
      rw [h1.unique (hb h3)]
      simp only [f, Bool.and_eq_true, Nat.ble_eq] at h4
      exact ⟨h4.1, h4.2.1⟩
    · exact (none_after (by omega) h2).elim
  · intro hk
    have ht : ((List.range 69).all fun i => tg.any fun z => Nat.beq z.2 (i + 19) && Nat.ble z.1 460) = true := by
      decide +kernel
    have h1 := List.all_eq_true.1 ht (k - 19) (List.mem_range.2 (by omega))
    obtain ⟨z, hz, h2⟩ := List.any_eq_true.1 h1
    simp only [Bool.and_eq_true, Nat.ble_eq] at h2
    have h3 := Nat.eq_of_beq_eq_true h2.1
    obtain ⟨lab, h4, h5⟩ := labs h2.2
    simp only [f, Bool.and_eq_true, List.all_eq_true] at h5
    have h6 := h5.2.2 z hz
    rw [Nat.beq_refl] at h6
    simp only [cond_true, Bool.and_eq_true] at h6
    have h7 := Nat.eq_of_beq_eq_true h6.1
    refine ⟨z.1, ?_, critical_of_lab h4 (allGood_spec h6.2) (fun u v h => seeds h)
      (fun l hl hG => marks (by omega) hG)⟩
    rw [show k = lab.length by omega]; exact hb h4

end Langton.Thm1

#print axioms Langton.Thm1.critical_sizes
