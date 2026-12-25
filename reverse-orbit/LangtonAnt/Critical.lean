import LangtonAnt.Cases
import LangtonAnt.Sym
/-! # From the finite checks to deletion-critical boards -/
set_option maxRecDepth 100000
namespace Langton

/-- all squares of the board have labels that belong to `G` -/
def allGood (G : Nat) (lab : List (Nat × Nat)) : Bool :=
  lab.all fun e => Nat.beq (Nat.land 1 (Nat.shiftRight G e.2)) 1

theorem allGood_spec {G lab} (h : allGood G lab = true) : ∀ e ∈ lab, G.testBit e.2 = true := by
  intro e he
  have := Nat.eq_of_beq_eq_true (List.all_eq_true.1 h e he)
  rw [land_one] at this
  cases hb : G.testBit e.2
  · rw [hb] at this; cases this
  · rfl

/-- erasing the square painted by the inverse step `j`, from a later board on which it is still present -/
theorem erase_later {j n : Nat} (hj : j ≤ n) {s : State} {u v : Int}
    (h : ∀ t, j ≤ t → t < n → (u, v) ≠ ((run t (flip s)).x, (run t (flip s)).y)) :
    run (n - j) (erase (rev n s) u v) = erase (rev j s) u v := by
  apply highway_erase_rev hj
  intro i h1 h2 he
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [(rev_pos i s).1, (rev_pos i s).2] at he
  exact h i (by omega) (by omega) (Prod.ext he.1 he.2)

theorem critical_of_lab {W n : Nat} {o r : Int} {G : Nat} {lab : List (Nat × Nat)} {s : State} (hl : Lab W o r (flip s) n lab)
    (hG : ∀ e ∈ lab, G.testBit e.2 = true)
    (hseed : ∀ u v, s.black u v = true → Highway (erase s u v))
    (hmark : ∀ l, l < n → G.testBit (l + 1) = true →
      Highway (erase (rev (l + 1) s) (rev (l + 1) s).x (rev (l + 1) s).y)) : Critical (rev n s) := by
  intro u v hb
  rw [rev_black, hl.mem] at hb
  obtain ⟨e, he, hd⟩ := hb
  have h1 := erase_later (s := s) (hl.le e he) (u := u) (v := v) fun t h1 h2 h3 => hl.avoid e he t h1 h2 (hd.trans h3)
  apply highway_run (m := n - e.2)
  rw [h1]
  cases hj : e.2 with
  | zero =>
    have := hl.seed e he hj
    rw [hd] at this
    exact hseed u v this
  | succ l =>
    have h2 := hl.paint e he l hj
    rw [hd] at h2
    simp only [Prod.mk.injEq] at h2
    have h3 := hmark l (by have := hl.le e he; omega) (by rw [← hj]; exact hG e he)
    rw [(rev_pos l s).1, (rev_pos l s).2, ← h2.1, ← h2.2] at h3
    exact h3

theorem not_critical {j n : Nat} (hj : j ≤ n) {s : State} {u v : Int} (hb : (rev j s).black u v = true)
    (h : ∀ t, j ≤ t → t < n → (u, v) ≠ ((run t (flip s)).x, (run t (flip s)).y))
    (hh : ¬ Highway (erase (rev j s) u v)) : ¬ Critical (rev n s) := by
  intro hc
  apply hh
  rw [← erase_later hj h]
  apply Highway.run
  apply hc
  rw [rev_black] at hb ⊢
  have e : run n (flip s) = run (n - j) (run j (flip s)) := by rw [← run_add]; congr 1; omega
  rw [e, run_black_of_unvisited]
  · exact hb
  · intro t ht he
    rw [← run_add] at he
    exact h (j + t) (by omega) (by omega) (Prod.ext he.1 he.2)

/-- the number of black squares is unique -/
theorem HasBlack.unique {k k' : Nat} {s : State} (h : HasBlack k s) (h' : HasBlack k' s) : k = k' := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨l', h1', h2', h3'⟩ := h'
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup h1 h1').2 fun z => by
    rw [show z = (z.1, z.2) from rfl, ← h3, ← h3']
  rw [← h2, ← h2', hp.length_eq]

/-- a listed board from packed data -/
def isBoard (W : Nat) (o r : Int) (l : List (Int × Int)) (e1 e0 : Bool) (x y : Int) : K := fun d1 d0 N p =>
  Nat.beq (packL W o r l) N && (l.all (fun z => decide (0 ≤ z.1 + o ∧ z.1 + o < W ∧ 0 ≤ z.2 + r))
    && (d1 == e1 && (d0 == e0 && decide (dec W o r p = (x, y)))))

theorem isBoard_spec {W o r m l e1 e0 x y d1 d0 N p s} (h : Rel W o r m d1 d0 N p s)
    (hk : isBoard W o r l e1 e0 x y d1 d0 N p = true) : s = boardOf l x y (hx e1 e0) (hy e1 e0) := by
  simp only [isBoard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨h1, h2, rfl, rfl, h5⟩ := hk
  have h1 := Nat.eq_of_beq_eq_true h1
  rw [h.decode, Prod.mk.injEq] at h5
  apply State.ext'
  · intro a c
    rw [h.b, ← h1, ← packL_spec l h2]; rfl
  · exact h5.1
  · exact h5.2
  · exact h.dx
  · exact h.dy

/-- `j` inverse steps, erase the mark `j`, compare with a list -/
noncomputable def markBoardK (W j : Nat) (o r : Int) (l : List (Int × Int)) (e1 e0 : Bool) (x y : Int) : K :=
  revK W j (guard W (flipK W (fun d1 d0 N p => eraseK p (isBoard W o r l e1 e0 x y) d1 d0 N p)))

theorem markBoardK_spec {W o r j l e1 e0 x y d1 d0 N p s} (h : Rel W o r 0 d1 d0 N p s)
    (hk : markBoardK W j o r l e1 e0 x y d1 d0 N p = true) :
    (rev j s).black (rev j s).x (rev j s).y = true ∧
      erase (rev j s) (rev j s).x (rev j s).y = boardOf l x y (hx e1 e0) (hy e1 e0) := by
  obtain ⟨_, _, _, _, h1, h2⟩ := revK_spec j h hk
  obtain ⟨h3, h4⟩ := guard_spec h1 h2
  have h5 := (h3.mono (m' := 0 + 1) (by omega)).flip
  rw [← rev_eq_flip] at h5
  obtain ⟨hb, h6, h7⟩ := eraseK_spec h5 h4
  rw [h5.decode] at h6
  exact ⟨by rw [h5.read]; exact hb, isBoard_spec h6 h7⟩

/-- the initial labels -/
theorem lab_zero {W : Nat} {o r : Int} {l : List (Int × Int)} {lab : List (Nat × Nat)}
    (h : (lab.map (fun e => dec W o r e.1) == l && (decide (lab.map Prod.fst).Nodup && lab.all fun e => e.2 == 0)) = true) :
    Lab W o r (flip (startOf l)) 0 lab := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hm : ∀ a c, (startOf l).black a c = true ↔ ∃ e ∈ lab, dec W o r e.1 = (a, c) := by
    intro a c
    show l.contains (a, c) = true ↔ _
    rw [List.contains_iff_mem, ← h1, List.mem_map]
  refine ⟨hm, h2, fun e he => Nat.le_of_eq (h3 e he), fun e he t _ ht => by omega, fun e he l hl => ?_, fun e he _ => ?_⟩
  · rw [h3 e he] at hl; cases hl
  · exact (hm _ _).2 ⟨e, he, rfl⟩

end Langton
