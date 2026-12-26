import Member
/-! **Why the instruction `ifend` is needed.**

An earlier, unpublished version of `Logspace` had every instruction except `ifend`.  Input bits beyond
the end read as 0, so such a program cannot tell the words `w` and `w0` apart.  "Is the length even?" is a
problem in P, but no such program reduces it to anything.  With that definition the circuit value problem would
not be P-hard. -/
namespace LogSpaceModel

/-- the program never asks where the input ends: exactly the programs without `ifend` -/
def Prog.Blind : Prog → Prop
  | .seq p q => p.Blind ∧ q.Blind
  | .ifz _ p q => p.Blind ∧ q.Blind
  | .ifbit _ p q => p.Blind ∧ q.Blind
  | .ifend _ _ _ => False
  | .loop _ p => p.Blind
  | _ => True

def BlindLogSpace (f : List Bool → List Bool) : Prop :=
  ∃ (p : Prog) (c : Nat), p.Blind ∧ ∀ w, ∃ R, Run w ((w.length+2)^c) p (fun _ => 0) R (f w)
theorem BlindLogSpace.logspace {f} (h : BlindLogSpace f) : LogSpace f := by
  obtain ⟨p,c,-,h⟩ := h; exact ⟨p,c,h⟩

theorem getD_snoc (w : List Bool) (i : Nat) : (w++[false]).getD i false = w.getD i false := by
  by_cases h : i < w.length
  · exact getD_left _ _ h
  · obtain ⟨k,rfl⟩ : ∃ k, i = w.length+k := ⟨i-w.length,by omega⟩
    rw [getD_right, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (l := w) (by omega)]
    cases k <;> rfl

theorem Run.snoc {w B p R S a} (h : Run w B p R S a) : p.Blind → Run (w++[false]) B p R S a := by
  induction h with
  | skip => exact fun _ => .skip
  | inc h => exact fun _ => .inc h
  | dec => exact fun _ => .dec
  | emit => exact fun _ => .emit
  | seq _ _ i1 i2 => exact fun h => .seq (i1 h.1) (i2 h.2)
  | ifz0 h0 _ i => exact fun h => .ifz0 h0 (i h.1)
  | ifz1 h0 _ i => exact fun h => .ifz1 h0 (i h.2)
  | bit1 h0 _ i => exact fun h => .bit1 (by rw [getD_snoc]; exact h0) (i h.1)
  | bit0 h0 _ i => exact fun h => .bit0 (by rw [getD_snoc]; exact h0) (i h.2)
  | end1 _ _ _ => exact fun h => h.elim
  | end0 _ _ _ => exact fun h => h.elim
  | stop h0 => exact fun _ => .stop h0
  | again h0 _ _ i1 i2 => exact fun h => .again h0 (i1 h) (i2 h)

/-- **Without `ifend`, a zero at the end of the input changes nothing.** -/
theorem BlindLogSpace.snoc {f} (h : BlindLogSpace f) (w : List Bool) : f (w++[false]) = f w := by
  obtain ⟨p,c,hp,h⟩ := h
  obtain ⟨R,h1⟩ := h w
  obtain ⟨S,h2⟩ := h (w++[false])
  exact (h2.det (h1.snoc hp)).2

end LogSpaceModel

namespace Turing
open LogSpaceModel
/-- the length of the word is even -/
def EvenLength (w : List Bool) : Prop := w.length%2 = 0

namespace Even
/-- `true`: an even number of letters read so far -/
abbrev M : TM where
  Q := Bool
  S := Option Bool
  decQ := inferInstance
  decS := inferInstance
  states := [false,true]
  letters := [none,some false,some true]
  states_all := by decide
  letters_all := by intro s; rcases s with _|⟨_|_⟩ <;> decide
  start := true
  accept := id
  blank := none
  bit := some
  distinct := by decide
  rule := fun q s => match s with
    | none => none
    | some b => some (!q,some b,.right)

theorem run_even (w : List Bool) : ∀ k, k ≤ w.length →
    M.run k (M.init w) = ⟨decide (k%2 = 0),k,(M.init w).tape⟩
  | 0,_ => rfl
  | k+1,h => by
    rw [M.run_succ, run_even w k (by omega)]
    have e : (M.init w).tape k = some (w.getD k false) := by
      show (if (0:Int) ≤ k ∧ (k:Int) < w.length then some (w.getD (k:Int).toNat false) else none) = _
      rw [if_pos (by omega)]; rfl
    unfold TM.step
    simp only [e]
    show (⟨!decide (k%2 = 0),(k:Int)+1,fun z => if z = k then some (w.getD k false) else (M.init w).tape z⟩ :
      Config M) = _
    congr 1
    · by_cases h : k%2 = 0
      · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
    · funext z; by_cases hz : z = k
      · rw [if_pos hz, hz, e]
      · rw [if_neg hz]
end Even

theorem even_polytime : PolyTime EvenLength := by
  refine ⟨Even.M,1,fun w => ⟨w.length,by rw [Nat.pow_one]; omega,?_⟩⟩
  rw [Even.run_even w _ (Nat.le_refl _)]
  refine ⟨?_,(show w.length%2 = 0 ↔ decide (w.length%2 = 0) = true from decide_eq_true_iff.symm)⟩
  have e : (Even.M.init w).tape (w.length:Int) = none := by
    show (if (0:Int) ≤ w.length ∧ (w.length:Int) < w.length then _ else none) = _
    exact if_neg (by omega)
  show Even.M.rule _ ((Even.M.init w).tape (w.length:Int)) = none
  rw [e]

/-- **Without `ifend` no problem at all is P-hard.** -/
theorem blind_not_hard (B : List Bool → Prop) :
    ¬ ∀ A, PolyTime A → ∃ f, BlindLogSpace f ∧ ∀ w, A w ↔ B (f w) := by
  intro h
  obtain ⟨f,h1,h2⟩ := h _ even_polytime
  have h3 := (h2 [false]).trans ((h1.snoc [] ▸ Iff.rfl : B (f [false]) ↔ B (f [])).trans (h2 []).symm)
  exact absurd (h3.2 rfl) (show ¬ [false].length%2 = 0 by decide)
end Turing
