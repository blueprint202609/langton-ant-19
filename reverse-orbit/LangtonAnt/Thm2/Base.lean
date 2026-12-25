import LangtonAnt.Thm2.Tabs
/-! # Common data for theorem 2 (2) -/
set_option maxRecDepth 1000000
namespace Langton.Thm2

/-- the other 19-cell board: `(1, 2)` and `(6, 10)` of the published one are replaced by `(-1, 2)` and `(4, 10)` -/
def cellsB : List (Int × Int) :=
  [(-1, 2), (0, 6), (1, -2), (1, 1), (1, 5), (1, 7), (2, -5), (4, 10), (5, 6), (5, 13),
   (6, -2), (6, 13), (7, 0), (7, 12), (8, 0), (8, 11), (9, 1), (10, 2), (10, 3)]

def s0 : State := startOf cellsB

abbrev o : Int := 350
abbrev r : Int := 320

/-- long numbers are written in blocks of 4096 bits -/
def ct (a b : Nat) : Nat := Nat.lor a (Nat.shiftLeft b 4096)

/-- the walk ends in the given state -/
def isEnd (e1 e0 : Bool) (N' p' : Nat) : K := fun d1 d0 N p =>
  Nat.beq p p' && (Nat.beq N N' && (d1 == e1 && d0 == e0))

theorem isEnd_spec {e1 e0 N' p' d1 d0 N p} (h : isEnd e1 e0 N' p' d1 d0 N p = true) : d1 = e1 ∧ d0 = e0 ∧ N = N' ∧ p = p' := by
  simp only [isEnd, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.2.2.1, h.2.2.2, Nat.eq_of_beq_eq_true h.2.1, Nat.eq_of_beq_eq_true h.1⟩

/-- erasing the mark painted by the inverse step `l` leads to the highway -/
def Good (l : Nat) : Prop := Highway (erase (rev l s0) (rev l s0).x (rev l s0).y)

/-- one part of the walk: what the kernel computes, and what follows from it -/
theorem chunk {L : List (Nat × Hint)} {j d1 d0 N p e1 e0 N' p'} (hr : Rel W o r 0 d1 d0 N p (run j (flip s0)))
    (hk : walkK W T L (isEnd e1 e0 N' p') d1 d0 N p = true) :
    (∀ l ∈ ends j L, Good l) ∧
      Rel W o r 0 e1 e0 N' p' (run ((ends j L).getLastD j) (flip s0)) := by
  obtain ⟨h1, _, _, _, _, h2, h3⟩ := walkK_spec T_ok L hr hk
  obtain ⟨rfl, rfl, rfl, rfl⟩ := isEnd_spec h3
  exact ⟨h1, h2⟩

end Langton.Thm2
