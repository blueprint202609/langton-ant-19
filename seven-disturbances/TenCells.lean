import TenCore
import SevenFlips
namespace LangtonAnt
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem tenCheck_ok : tenCheck = true := by decide +kernel

theorem tenBase_def : run (total tenSteps) (start ten) = tenBase := rfl
attribute [local irreducible] tenBase tenSteps directCert

theorem ten_nonperiodic (Q : Nat) (hQ : 0<Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn (start ten) (t+Q) = turn (start ten) t := by
  obtain ⟨_,hb,Vis,hv⟩ := ten_valid tenCheck_ok
  exact never_periodic hv hb (start ten) (total tenSteps)
    (tenBase_def.trans (state_eta tenBase).symm) Q hQ

theorem ten_no_highway : ¬ ∃ T, ∀ t, T ≤ t → turn (start ten) (t+104) = turn (start ten) t :=
  ten_nonperiodic 104 (by decide)

/-- The ten-cell and seven-disturbance trajectories use exactly the same grammar. -/
theorem ten_lap_word (m i : Nat) (hi : i < (word directCert.bs m).length) :
    some (turn (start ten) (11611 + lapStart directCert.bs m + i)) = (word directCert.bs m)[i]? := by
  obtain ⟨_,_,Vis,hv⟩ := ten_valid tenCheck_ok
  have h := turn_lap hv m i hi
  rw [state_eta] at h
  rw [← ten_time,Nat.add_assoc,turn_shift,tenBase_def]
  exact h

theorem ten_lap_pose (m : Nat) :
    (run (11611 + lapStart directCert.bs m) (start ten)).pose =
      ⟨-26-4*(m:Int),17+4*(m:Int),-1,0⟩ := by
  obtain ⟨hp,_,Vis,hv⟩ := ten_valid tenCheck_ok
  have h := congrArg State.pose (run_laps hv m)
  rw [← ten_time,run_add,tenBase_def]
  rw [state_eta] at h
  rw [h,hp]
  exact shift_arith m

theorem same_turn_in_each_lap (m i : Nat) (hi : i < (word directCert.bs m).length) :
    turn (start ten) (11611 + lapStart directCert.bs m + i) =
    turn afterLast (10022 + lapStart directCert.bs m + i) :=
  Option.some.inj ((ten_lap_word m i hi).trans (seven_disturbances_lap_word m i hi).symm)

#print axioms ten_count
#print axioms ten_distinct
#print axioms tenCheck_ok
#print axioms ten_nonperiodic
#print axioms ten_no_highway
#print axioms ten_lap_word
#print axioms ten_lap_pose
#print axioms same_turn_in_each_lap
end LangtonAnt
