import RoutingInterface
namespace ConvergenceBridge
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A finite route requires only a consistent turn word, a bounded footprint,
    and its computed final pose; no unverified simulation result is assumed. -/
theorem route_certificate (s : State) (n : Nat) (b : Bool) (w : List Bool)
    (hcolors : ∀ a c, good (s.black a c) (vl (evS w s) a c) = true)
    (hfoot : ReadsIn (fun a c => ¬ Far (radius (3+n)) a c) w s)
    (he : ∀ a c, Far (radius (3+n)) a c →
        s.black a c = (cutState (3+n)).black a c)
    (hp : finS w s = if b then (radius (3+n),radius (3+n)+1,0,1)
                        else (radius (3+n)-2,-radius (3+n)-1,0,-1)) :
    (Highway s ↔ b = true) ∧ (EventuallyPeriodic s ↔ b = true) := by
  have hf := foll_of_good w s hcolors
  have hresult := good_of_foll w s hf
  have hex : ∀ a c, Far (radius (3+n)) a c →
      (run w.length s).black a c = (cutState (3+n)).black a c := by
    intro a c h
    have ht : vl (evS w s) a c = [] := by
      apply vl_empty_off
      intro e hm hxy
      have hn := hfoot e hm
      exact hn (by rw [hxy.1,hxy.2]; exact h)
    rw [(hresult.1 a c).2,ht,par]
    exact he _ _ h
  have hpos : pose (run w.length s) = _ := hresult.2.trans hp
  exact ⟨routed_prefix_switch s n w.length b hex hpos,
    routed_periodicity_switch s n w.length b hex hpos⟩

/-- All turn-consistency and footprint checks are finite Boolean checks on
    the event list; only the initial exterior and endpoint hypotheses remain. -/
theorem route_certificate_finite (s : State) (n : Nat) (b : Bool) (w : List Bool)
    (hcolors : (evS w s).all (fun e =>
      good (s.black e.1 e.2.1) (vl (evS w s) e.1 e.2.1)) = true)
    (hfoot : (evS w s).all (fun e =>
      decide (¬ Far (radius (3+n)) e.1 e.2.1)) = true)
    (he : ∀ a c, Far (radius (3+n)) a c →
        s.black a c = (cutState (3+n)).black a c)
    (hp : finS w s = if b then (radius (3+n),radius (3+n)+1,0,1)
                        else (radius (3+n)-2,-radius (3+n)-1,0,-1)) :
    (Highway s ↔ b = true) ∧ (EventuallyPeriodic s ↔ b = true) := by
  apply route_certificate s n b w _ _ he hp
  · intro a c
    by_cases h : ∃ e ∈ evS w s, e.1=a ∧ e.2.1=c
    · obtain ⟨e,hm,ha,hc⟩ := h
      have h0 := List.all_eq_true.1 hcolors e hm
      rw [ha,hc] at h0
      exact h0
    · have hz : vl (evS w s) a c = [] := by
        apply vl_empty_off
        intro e hm hh
        exact h ⟨e,hm,hh⟩
      rw [hz]; rfl
  · intro e hm
    exact of_decide_eq_true (List.all_eq_true.1 hfoot e hm)

/-- A small local board can certify a route without evaluating the distant
    exterior.  Agreement is only needed inside the square. -/
theorem route_local_replay (localBoard s : State) (n : Nat) (b : Bool) (w : List Bool)
    (hf : foll w localBoard)
    (same : SameOn (fun a c => ¬ Far (radius (3+n)) a c) localBoard s)
    (hfoot : ReadsIn (fun a c => ¬ Far (radius (3+n)) a c) w localBoard)
    (he : ∀ a c, Far (radius (3+n)) a c →
        s.black a c = (cutState (3+n)).black a c)
    (hp : finS w localBoard = if b then (radius (3+n),radius (3+n)+1,0,1)
                        else (radius (3+n)-2,-radius (3+n)-1,0,-1)) :
    (Highway s ↔ b = true) ∧ (EventuallyPeriodic s ↔ b = true) := by
  have hh := foll_same _ w localBoard s hf same hfoot
  have hev : evS w localBoard = evS w s := by
    simp only [evS,same.1,same.2.1,same.2.2.1,same.2.2.2.1]
  have hfin : finS w localBoard = finS w s := by
    simp only [finS,same.1,same.2.1,same.2.2.1,same.2.2.2.1]
  refine route_certificate s n b w (fun a c => (good_of_foll w s hh.1).1 a c |>.1) ?_ he ?_
  · unfold ReadsIn at hfoot ⊢; rw [← hev]; exact hfoot
  · rw [← hfin]; exact hp

def attachLocal (j : Nat) (s : State) : State :=
  {s with black := fun a c => if Far (radius j) a c then (cutState j).black a c else s.black a c}

theorem attachLocal_supported (j : Nat) (s : State) : Supported (attachLocal j s) := by
  have h := south_supported j s.black
  exact h

theorem attachLocal_replay (s : State) (n : Nat) (b : Bool) (w : List Bool)
    (hf : foll w s)
    (hfoot : ReadsIn (fun a c => ¬ Far (radius (3+n)) a c) w s)
    (hp : finS w s = if b then (radius (3+n),radius (3+n)+1,0,1)
                        else (radius (3+n)-2,-radius (3+n)-1,0,-1)) :
    (Highway (attachLocal (3+n) s) ↔ b = true) ∧
    (EventuallyPeriodic (attachLocal (3+n) s) ↔ b = true) := by
  refine route_local_replay s _ n b w hf ⟨rfl,rfl,rfl,rfl,?_⟩ hfoot ?_ hp
  · intro a c h; simp [attachLocal,h]
  · intro a c h; simp [attachLocal,h]

end ConvergenceBridge
