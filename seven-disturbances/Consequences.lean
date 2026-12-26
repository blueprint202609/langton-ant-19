import DirectCore
namespace LangtonAnt
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem state_eta (s : State) : (⟨s.grid,s.pose⟩ : State) = s := by cases s; rfl

theorem base_def : run (total tailSteps) afterLast = base := rfl
attribute [local irreducible] base afterLast tailSteps directCert

/-- Following the final disturbance, no positive eventual turn period exists. -/
theorem checked_nonperiodic (hc : directCheck = true) (Q : Nat) (hQ : 0<Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn afterLast (t+Q) = turn afterLast t := by
  obtain ⟨_,hb,Vis,hv⟩ := direct_valid hc
  exact never_periodic hv hb afterLast (total tailSteps) (base_def.trans (state_eta base).symm) Q hQ

theorem checked_no_highway (hc : directCheck = true) :
    ¬ ∃ T, ∀ t, T ≤ t → turn afterLast (t+104) = turn afterLast t :=
  checked_nonperiodic hc 104 (by decide)

theorem turn_shift (s : State) (n t : Nat) : turn s (n+t) = turn (run n s) t := by
  show sees (run (n+t) s) = sees (run t (run n s))
  rw [run_add]

/-- Every turn of every double lap follows the explicit wall-and-joint grammar. -/
theorem checked_lap_word (hc : directCheck = true) (m i : Nat) (hi : i < (word directCert.bs m).length) :
    some (turn afterLast (10022 + lapStart directCert.bs m + i)) = (word directCert.bs m)[i]? := by
  obtain ⟨_,_,Vis,hv⟩ := direct_valid hc
  have h := turn_lap hv m i hi
  rw [state_eta] at h
  rw [← tail_time, Nat.add_assoc,turn_shift,base_def]
  exact h

theorem shift_arith (m : Nat) :
    (⟨-26,17,-1,0⟩ : Pose).shift ((m:Int)*(-4)) ((m:Int)*4) =
    ⟨-26-4*(m:Int),17+4*(m:Int),-1,0⟩ := by
  unfold Pose.shift
  have h1 : (-26 : Int) + (m:Int)*(-4) = -26-4*(m:Int) := by omega
  have h2 : (17 : Int) + (m:Int)*4 = 17+4*(m:Int) := by omega
  change (⟨-26+(m:Int)*(-4),17+(m:Int)*4,-1,0⟩ : Pose) = _
  rw [h1,h2]

/-- The exact time and heading at the start of every double lap. -/
theorem checked_lap_pose (hc : directCheck = true) (m : Nat) :
    (run (10022 + lapStart directCert.bs m) afterLast).pose =
      ⟨-26-4*(m:Int),17+4*(m:Int),-1,0⟩ := by
  obtain ⟨hp,_,Vis,hv⟩ := direct_valid hc
  have h := congrArg State.pose (run_laps hv m)
  rw [← tail_time,run_add,base_def]
  rw [state_eta] at h
  rw [h,hp]
  exact shift_arith m

theorem double_lap_length (m : Nat) : (word directCert.bs m).length = 3760 + 512*m := by
  simp [directCert,word,rep_len,Block.n,V]
  omega

end LangtonAnt

