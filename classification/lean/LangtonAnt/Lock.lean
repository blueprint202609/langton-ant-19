import LangtonAnt.Cases
/-! # Two ants in lockstep -/
set_option maxRecDepth 100000
namespace Langton

abbrev K2 := Bool → Bool → Nat → Nat → Bool → Bool → Nat → Nat → Bool

/-- `n` steps of two boards; the turns are compared -/
noncomputable def lock (W : Nat) (n : Nat) : K2 :=
  Nat.rec (motive := fun _ => K2) (fun _ _ _ _ _ _ _ _ => true)
    (fun _ ih d1 d0 N p d1' d0' N' p' =>
      cond (Nat.beq (Nat.land 1 (Nat.shiftRight N p)) (Nat.land 1 (Nat.shiftRight N' p')))
        (guard W (sim W 1 fun e1 e0 M q => guard W (sim W 1 (ih e1 e0 M q)) d1' d0' N' p') d1 d0 N p) false) n

theorem lock_spec {W o r o' r'} (n : Nat) : ∀ {d1 d0 N p s d1' d0' N' p' s'}, Rel W o r 0 d1 d0 N p s →
    Rel W o' r' 0 d1' d0' N' p' s' → lock W n d1 d0 N p d1' d0' N' p' = true → ∀ t, t < n → turnAt s t = turnAt s' t := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ t ht; omega
  | succ n ih =>
    intro d1 d0 N p s d1' d0' N' p' s' h h' hk t ht
    have hk : cond (Nat.beq (Nat.land 1 (Nat.shiftRight N p)) (Nat.land 1 (Nat.shiftRight N' p')))
        (guard W (sim W 1 fun e1 e0 M q => guard W (sim W 1 (lock W n e1 e0 M q)) d1' d0' N' p') d1 d0 N p) false = true := hk
    rw [land_one, land_one] at hk
    cases hb : Nat.beq (N.testBit p).toNat (N'.testBit p').toNat
    · rw [hb] at hk; cases hk
    · rw [hb] at hk
      obtain ⟨g1, g2⟩ := guard_spec h hk
      obtain ⟨_, _, _, _, r1, r2⟩ := sim_spec 1 (m := 0) (g1.mono (by omega)) g2
      obtain ⟨g1', g2'⟩ := guard_spec h' r2
      obtain ⟨_, _, _, _, r1', r2'⟩ := sim_spec 1 (m := 0) (g1'.mono (by omega)) g2'
      cases t with
      | zero =>
        have := Nat.eq_of_beq_eq_true hb
        show s.black s.x s.y = s'.black s'.x s'.y
        rw [h.read, h'.read]
        revert this; cases N.testBit p <;> cases N'.testBit p' <;> simp
      | succ t =>
        have := ih r1 r1' r2' t (by omega)
        rw [turnAt_run, turnAt_run, Nat.add_comm 1 t] at this
        exact this

end Langton
