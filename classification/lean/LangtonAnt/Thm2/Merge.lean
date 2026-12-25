import LangtonAnt.Lock
import LangtonAnt.Marks.S19a
import LangtonAnt.Marks.S19b
import LangtonAnt.Marks.S12
/-! # Theorem 2 (1): the two 19-cell boards enter the same spiral -/
set_option maxRecDepth 100000
namespace Langton.Thm2
open Langton

/-- the published 19-cell board, the ant at the origin facing north -/
abbrev boardA : List (Int × Int) := S19a.board
/-- the other 19-cell board -/
abbrev boardB : List (Int × Int) := S19b.board

theorem boardB_eq : boardB.Perm ((boardA.erase (1, 2)).erase (6, 10) ++ [(-1, 2), (4, 10)]) := by decide +kernel

private noncomputable def chk (a b : Nat) : Bool :=
  runK 256 a (fun e1 e0 M q => runK 256 b (lock 256 17000 e1 e0 M q) false false (packL 256 128 128 boardB) 32896)
    false false (packL 256 128 128 boardA) 32896

theorem early (t : Nat) (h : 1978 ≤ t) (h' : t < 18900) :
    turnAt (startOf boardB) t = turnAt (startOf boardA) (t + 32) := by
  have hA : Rel 256 128 128 0 false false (packL 256 128 128 boardA) 32896 (startOf boardA) :=
    startChk_spec (by decide +kernel)
  have hB : Rel 256 128 128 0 false false (packL 256 128 128 boardB) 32896 (startOf boardB) :=
    startChk_spec (by decide +kernel)
  have hk : chk 2010 1978 = true := by decide +kernel
  obtain ⟨_, _, _, _, r1, r2⟩ := runK_spec 2010 hA hk
  obtain ⟨_, _, _, _, r3, r4⟩ := runK_spec 1978 hB r2
  have := lock_spec 17000 r1 r3 r4 (t - 1978) (by omega)
  rw [turnAt_run, turnAt_run] at this
  rw [show t + 32 = 2010 + (t - 1978) by omega, this, show 1978 + (t - 1978) = t by omega]

theorem turnA (t : Nat) : S19a.turn t = turnAt (startOf boardA) t := by
  show turnAt S19a.start t = _
  rw [S19a.start_eq, turnAt_moveS]

theorem turnB (t : Nat) : S19b.turn t = turnAt (startOf boardB) t := by
  show turnAt S19b.start t = _
  rw [S19b.start_eq, turnAt_moveS]

theorem S_eq : S19a.S = S19b.S := by decide +kernel

theorem lapW_eq (m : Nat) : S19a.lapW m = S19b.lapW m := by
  rw [S19a.lapW_lapS, S19b.lapW_lapS, S_eq]

theorem tm_eq : ∀ m, S19a.tm m = S19b.tm m + 32
  | 0 => rfl
  | m + 1 => by rw [S19a.tm, S19b.tm, tm_eq m, lapW_eq]; omega

theorem locate : ∀ (n t : Nat), S19b.tm 0 ≤ t → t < S19b.tm n → ∃ m i, t = S19b.tm m + i ∧ i < (S19b.lapW m).length
  | 0, t, h, h' => by omega
  | n + 1, t, h, h' => by
    by_cases hn : t < S19b.tm n
    · exact locate n t h hn
    · exact ⟨n, t - S19b.tm n, by omega, by rw [S19b.tm] at h'; omega⟩

/-- **Theorem 2 (1).**  From time 1978 on the turns of the second board are those of the first, 32 steps later. -/
theorem same_spiral (t : Nat) (h : 1978 ≤ t) :
    turnAt (startOf boardB) t = turnAt (startOf boardA) (t + 32) := by
  by_cases h1 : t < 18900
  · exact early t h h1
  · have h0 : S19b.tm 0 = 18713 := rfl
    have hge := S19b.tm_ge (t + 1)
    obtain ⟨m, i, e, hi⟩ := locate (t + 1) t (by omega) (by omega)
    have hb := S19b.turn_lap m i hi
    have ha := S19a.turn_lap m i (by rw [lapW_eq]; exact hi)
    rw [← turnA, ← turnB, show t + 32 = S19a.tm m + i by rw [tm_eq]; omega, ha, e, hb]
    simp only [lapW_eq]

/-- The 19-cell spirals and the 12-cell spiral of Cai never make the same turns from some time on. -/
theorem no_common_tail : ¬ ∃ p p', ∀ t, turnAt (startOf boardA) (p + t) = turnAt (startOf S12.board) (p' + t) := by
  rintro ⟨p, p', h⟩
  have := S19a.growth.unique_tail S12.growth S19a.board_black S12.board_black h
  exact absurd this (by decide)

end Langton.Thm2
