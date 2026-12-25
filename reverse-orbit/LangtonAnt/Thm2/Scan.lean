import LangtonAnt.Thm2.Data
/-! # Theorem 2: the seed squares and the sizes along the reverse orbit -/
set_option maxRecDepth 1000000
namespace Langton.Thm2

def p0 : Nat := 225630

theorem rel0 : Rel W o r 0 false false N0 p0 s0 := startChk_spec (by decide +kernel)

theorem seeds_ok : allK (fun c => eraseK c.1 (caseK W T c.2)) seedT false false N0 p0 = true := by decide +kernel

theorem seeds {u v : Int} (h : s0.black u v = true) : Highway (erase s0 u v) := by
  have h : cellsB.contains (u, v) = true := h
  rw [List.contains_iff_mem] at h
  have hc : (cellsB.all fun z => seedT.any fun c => dec W o r c.1 == z) = true := by decide +kernel
  obtain ⟨c, hc, he⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc _ h)
  obtain ⟨_, h6, h7⟩ := eraseK_spec rel0 (allK_spec seeds_ok c hc)
  rw [eq_of_beq he] at h6
  exact caseK_sound T_ok _ _ _ _ _ _ h6 h7

theorem lab0_ok : Lab W o r (flip s0) 0 lab0 := lab_zero (by decide +kernel)

/-- a board of the theorem has the size given by `sz` and no label outside `G` -/
def f (n c b : Nat) : Bool :=
  cond (Nat.beq (Nat.land 1 (Nat.shiftRight nb n)) 1) (Nat.beq b 0 && Nat.beq (Nat.mod (Nat.shiftRight sz (Nat.mul 11 n)) 2048) c) true

theorem scan_run : guard W (flipK W (scanC W G f last 0 lab0 19 0)) false false N0 p0 = true := by decide +kernel

theorem labs_at {n : Nat} (hn : n ≤ last) : ∃ lab, Lab W o r (flip s0) n lab ∧ f n lab.length (lab.countP (bad G)) = true := by
  obtain ⟨h1, h2⟩ := guard_spec rel0 scan_run
  have e : lab0.countP (bad G) = 0 := by decide +kernel
  have h3 : scanC W G f last 0 lab0 19 0 true false N0 (dl W true false p0) = true := h2
  have h2 : scanC W G f last 0 lab0 lab0.length (lab0.countP (bad G)) true false N0 (dl W true false p0) = true := by
    rw [e]; exact h3
  exact scanC_spec last ((h1.mono (m' := 0 + 1) (by omega)).flip) lab0_ok h2 n (by omega) (by omega)

end Langton.Thm2
