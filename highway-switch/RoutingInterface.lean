import Translation
namespace ConvergenceBridge
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem state_eq_of_board_pose (s t : State) (hb : s.black=t.black) (hp : pose s=pose t) : s=t := by
  cases s
  cases t
  simp only [pose,Prod.mk.injEq] at hp
  simp only [State.mk.injEq]
  exact ⟨hb,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩

/-- The routing prefix may modify any interior cells, but must leave the
    common exterior unchanged and arrive at the specified entry pose. -/
theorem routed_exit (n : Nat) (t : State) (b : Bool)
    (he : ∀ a c, Far (radius (3+n)) a c →
        t.black a c = (cutState (3+n)).black a c)
    (hp : pose t = if b then (radius (3+n),radius (3+n)+1,0,1)
                        else (radius (3+n)-2,-radius (3+n)-1,0,-1)) :
    t = if b then northState (3+n) t.black else southState (3+n) t.black := by
  have hc : t.black = (southState (3+n) t.black).black := by
    funext a c
    change t.black a c = if Far (radius (3+n)) a c then (cutState (3+n)).black a c else t.black a c
    split
    · rename_i h; exact he _ _ h
    · rfl
  cases b
  · simp only [Bool.false_eq_true,if_false] at hp ⊢
    have hh := hp.trans (south_pose (3+n) t.black).symm
    exact state_eq_of_board_pose _ _ hc hh
  · simp only [if_true] at hp ⊢
    have hh : pose t = pose (northState (3+n) t.black) := hp
    rw [shared_board] at hc
    exact state_eq_of_board_pose _ _ hc hh

theorem routed_prefix_switch (s : State) (n time : Nat) (b : Bool)
    (he : ∀ a c, Far (radius (3+n)) a c →
        (run time s).black a c = (cutState (3+n)).black a c)
    (hp : pose (run time s) = if b then (radius (3+n),radius (3+n)+1,0,1)
                        else (radius (3+n)-2,-radius (3+n)-1,0,-1)) :
    Highway s ↔ b = true :=
  finite_prefix_switch s n (run time s).black b time (routed_exit n _ b he hp)

/-- The same interface also distinguishes every eventual positive turn period,
    not merely the ordinary 104-turn highway. -/
theorem routed_periodicity_switch (s : State) (n time : Nat) (b : Bool)
    (he : ∀ a c, Far (radius (3+n)) a c →
        (run time s).black a c = (cutState (3+n)).black a c)
    (hp : pose (run time s) = if b then (radius (3+n),radius (3+n)+1,0,1)
                        else (radius (3+n)-2,-radius (3+n)-1,0,-1)) :
    EventuallyPeriodic s ↔ b = true := by
  cases b with
  | false =>
    have h := routed_exit n (run time s) false he hp
    simp at h
    have hn : ¬ EventuallyPeriodic s := nonperiodic_prefix (by rw [h]; exact south_nonperiodic _ _)
    simp [hn]
  | true =>
    constructor
    · intro _; rfl
    · intro _
      obtain ⟨N,hN⟩ := (routed_prefix_switch s n time true he hp).2 rfl
      exact ⟨104,by decide,N,hN⟩

end ConvergenceBridge
