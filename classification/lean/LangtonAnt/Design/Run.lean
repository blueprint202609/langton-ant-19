import LangtonAnt.Design.Start
import LangtonAnt.Spiral.Theorem3
/-! # Going round for ever -/
set_option maxRecDepth 100000
namespace Langton.Design
variable {R : Rg}

/-- `n` copies of the wall -/
def vs (n : Nat) : List Bool := (List.replicate n V).flatten

theorem vs_succ (n : Nat) : vs (n + 1) = V ++ vs n := by simp [vs, List.replicate_succ]
theorem vs_add (m n : Nat) : vs (m + n) = vs m ++ vs n := by
  induction m with
  | zero => simp [vs]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega, vs_succ, vs_succ, ih, List.append_assoc]
theorem vs_len (n : Nat) : (vs n).length = 32 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vs_succ, List.length_append, ih]; have : V.length = 32 := rfl; omega

theorem vs_wall (n : Nat) : vs n = wall 0 (32 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vs_succ, ih, show 32 * (n + 1) = 32 + 32 * n by omega, wall_add, wall_mod]
    congr 1

/-- the wall in front of the next part -/
theorem Rg.Ok.blocks (h : R.Ok) {p : Nat} : ∀ (m : Nat) {j : Int} {Y : State}, R.Inv p j Y → 4 + (m : Int) = j → j ≤ R.b p - 3 →
    turns Y 0 (32 * m) = vs m ∧ R.Inv p 4 (run (32 * m) Y)
  | 0, j, Y, hI, h1, h2 => by
    obtain rfl : j = 4 := by omega
    exact ⟨rfl, hI⟩
  | m + 1, j, Y, hI, h1, h2 => by
    obtain ⟨a1, a2⟩ := h.block hI (by omega) h2
    obtain ⟨b1, b2⟩ := h.blocks m a2 (by omega) (by omega)
    rw [show 32 * (m + 1) = 32 + 32 * m by omega, turns_add, a1, vs_succ, Nat.zero_add, ← b1, turns_run, Nat.add_zero]
    exact ⟨rfl, by rw [run_add]; exact b2⟩

/-- the number of blocks between the parts `p` and `p + 1` -/
def Rg.B (R : Rg) (p : Nat) : Nat := (R.b p).toNat

/-- the letters from three blocks behind part `p` to three blocks behind part `p + 1` -/
def Rg.stage (R : Rg) (p : Nat) : List Bool := vs (R.B p - 3) ++ (R.d (p + 1)).p.w (R.f (p + 1)) ++ vs 3

theorem Rg.Ok.stage_run (h : R.Ok) {p : Nat} {Y : State} (hI : R.Inv p (R.b p - 3) Y) :
    turns Y 0 (R.stage p).length = R.stage p ∧ R.Inv (p + 1) (R.b (p + 1) - 3) (run (R.stage p).length Y) := by
  have hb := h.hb p
  have hB : (R.B p : Int) = R.b p := by unfold Rg.B; omega
  obtain ⟨a1, a2⟩ := h.blocks (R.B p - 7) hI (by omega) (Int.le_refl _)
  obtain ⟨b1, b2⟩ := h.part a2
  have e : R.stage p = vs (R.B p - 7) ++ (R.d (p + 1)).pass (R.f (p + 1)) := by
    unfold Rg.stage PD.pass
    rw [show R.B p - 3 = (R.B p - 7) + 4 by omega, vs_add]
    have e4 : vs 4 = V ++ V ++ V ++ V := by simp [vs, List.replicate_succ]
    have e3 : vs 3 = V ++ V ++ V := by simp [vs, List.replicate_succ]
    rw [e4, e3]; simp only [List.append_assoc]
  rw [e, List.length_append, vs_len, turns_add, a1, Nat.zero_add]
  rw [turns_run, Nat.add_zero] at b1
  rw [b1]
  rw [← run_add] at b2
  exact ⟨rfl, b2⟩

/-- the time at which stage `p` begins -/
def Rg.tm (R : Rg) : Nat → Nat
  | 0 => 0
  | p + 1 => R.tm p + (R.stage p).length

theorem Rg.Ok.all (h : R.Ok) {s : State} (h0 : R.Inv 0 (R.b 0 - 3) s) : ∀ p, R.Inv p (R.b p - 3) (run (R.tm p) s)
  | 0 => h0
  | p + 1 => by
    have := (h.stage_run (h.all h0 p)).2
    rw [← run_add] at this; exact this

theorem Rg.Ok.all_turns (h : R.Ok) {s : State} (h0 : R.Inv 0 (R.b 0 - 3) s) (p : Nat) :
    turns s (R.tm p) (R.stage p).length = R.stage p := by
  have := (h.stage_run (h.all h0 p)).1
  rwa [turns_run, Nat.add_zero] at this

theorem turns_mid {s : State} {t : Nat} {A X C : List Bool} (h : turns s t (A ++ (X ++ C)).length = A ++ (X ++ C)) :
    turns s (t + A.length) X.length = X := by
  rw [List.length_append, turns_add] at h
  have h1 := (List.append_inj h (by rw [turns_length])).2
  rw [List.length_append, turns_add] at h1
  exact (List.append_inj h1 (by rw [turns_length])).1

/-- the core of part `p + 1` and the wall up to the core of the next one -/
theorem Rg.Ok.all_word (h : R.Ok) {s : State} (h0 : R.Inv 0 (R.b 0 - 3) s) (p : Nat) :
    let P := (R.d (p + 1)).p
    let Q := (R.d (p + 2)).p
    let f := R.f (p + 1)
    let len := 32 * (R.B (p + 1) + 1) + Q.ent (R.f (p + 2)) - P.ext f
    turns s (R.tm p + (32 * (R.B p - 3) + P.ent f)) ((P.core f).length + len) = P.core f ++ wall (P.ext f) len ∧
      R.tm (p + 1) + (32 * (R.B (p + 1) - 3) + Q.ent (R.f (p + 2))) = R.tm p + (32 * (R.B p - 3) + P.ent f) + ((P.core f).length + len) ∧
      P.ext f + len = 32 * (R.B (p + 1) + 1) + Q.ent (R.f (p + 2)) := by
  intro P Q f len
  have hb := h.hb (p + 1)
  have hB : (R.B (p + 1) : Int) = R.b (p + 1) := by unfold Rg.B; omega
  obtain ⟨w1, _, w3, _⟩ := table_facts P ((pds_num _ (h.hd (p + 1))).1) f
  obtain ⟨v1, v2, _⟩ := table_facts Q ((pds_num _ (h.hd (p + 2))).1) (R.f (p + 2))
  have hlen : P.ext f + len = 32 * (R.B (p + 1) + 1) + Q.ent (R.f (p + 2)) := by omega
  -- the piece of the wall
  have hwall : wall (P.ext f) len = V.drop (P.ext f) ++ (vs (R.B (p + 1)) ++ V.take (Q.ent (R.f (p + 2)))) := by
    have e1 : wall 0 (P.ext f + len) = V.take (P.ext f) ++ wall (P.ext f) len := by
      rw [wall_add, wall_take _ (by omega), Nat.zero_add]
    have e2 : wall 0 (32 * (R.B (p + 1) + 1) + Q.ent (R.f (p + 2))) = V.take (P.ext f) ++ (V.drop (P.ext f) ++ (vs (R.B (p + 1)) ++ V.take (Q.ent (R.f (p + 2))))) := by
      rw [wall_add, ← vs_wall, vs_succ, ← List.append_assoc (V.take _), List.take_append_drop, List.append_assoc]
      congr 2
      rw [← wall_take _ (by omega)]
      generalize R.B (p + 1) + 1 = z
      induction z with
      | zero => rfl
      | succ z ih => rw [← ih, show 0 + 32 * (z + 1) = (0 + 32 * z) + 32 by omega, wall_mod]
    rw [hlen, e2] at e1
    exact (List.append_cancel_left e1).symm
  have hwl : len = (V.drop (P.ext f)).length + (32 * R.B (p + 1) + (V.take (Q.ent (R.f (p + 2)))).length) := by
    rw [← wall_length (P.ext f) len, hwall, List.length_append, List.length_append, vs_len]
  have hte : (V.take (Q.ent (R.f (p + 2)))).length = Q.ent (R.f (p + 2)) := by
    rw [List.length_take]; have : V.length = 32 := rfl; omega
  have hte' : (V.take (P.ent f)).length = P.ent f := by
    rw [List.length_take]; have : V.length = 32 := rfl; omega
  -- the two stages
  have hw : turns s (R.tm p) (R.stage p ++ R.stage (p + 1)).length = R.stage p ++ R.stage (p + 1) := by
    rw [List.length_append, turns_add, h.all_turns h0 p]
    have := h.all_turns h0 (p + 1)
    rw [Rg.tm] at this; rw [this]
  have hs : R.stage p ++ R.stage (p + 1) = (vs (R.B p - 3) ++ V.take (P.ent f)) ++ ((P.core f ++ wall (P.ext f) len) ++
      (Q.core (R.f (p + 2)) ++ V.drop (Q.ext (R.f (p + 2))) ++ vs 3)) := by
    unfold Rg.stage
    show (vs (R.B p - 3) ++ P.w f ++ vs 3) ++ (vs (R.B (p + 1) - 3) ++ Q.w (R.f (p + 2)) ++ vs 3) = _
    rw [hwall, w1, v1, show vs (R.B (p + 1)) = vs 3 ++ vs (R.B (p + 1) - 3) by rw [← vs_add]; congr 1; omega]
    simp only [List.append_assoc]
  rw [hs] at hw
  have := turns_mid hw
  rw [List.length_append, List.length_append, vs_len, wall_length, hte'] at this
  refine ⟨this, ?_, hlen⟩
  rw [Rg.tm]
  unfold Rg.stage
  show R.tm p + (vs (R.B p - 3) ++ P.w f ++ vs 3).length + _ = _
  rw [w1]
  simp only [List.length_append, vs_len, hte']
  omega

end Langton.Design
