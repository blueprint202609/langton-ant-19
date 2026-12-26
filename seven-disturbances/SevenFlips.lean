import Certificate
import Consequences
import Bridge11

namespace LangtonAnt

/-- Start on the white board, intervene exactly at the seven zero-based times.
    After the last external flip, no eventual positive turn period exists. -/
theorem seven_disturbances_nonperiodic (Q : Nat) (hQ : 0<Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn afterLast (t+Q) = turn afterLast t :=
  checked_nonperiodic directCheck_ok Q hQ

theorem seven_disturbances_no_highway :
    ¬ ∃ T, ∀ t, T ≤ t → turn afterLast (t+104) = turn afterLast t :=
  checked_no_highway directCheck_ok

theorem seven_disturbances_lap_word (m i : Nat) (hi : i < (word directCert.bs m).length) :
    some (turn afterLast (10022 + lapStart directCert.bs m + i)) = (word directCert.bs m)[i]? :=
  checked_lap_word directCheck_ok m i hi

theorem seven_disturbances_lap_pose (m : Nat) :
    (run (10022 + lapStart directCert.bs m) afterLast).pose =
      ⟨-26-4*(m:Int),17+4*(m:Int),-1,0⟩ :=
  checked_lap_pose directCheck_ok m

/-- The eleven-cell start also never becomes periodic (derived, not used above). -/
theorem eleven_nonperiodic (Q : Nat) (hQ : 0<Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn (start eleven) (t+Q) = turn (start eleven) t := by
  intro ⟨T,hT⟩
  apply seven_disturbances_nonperiodic Q hQ
  refine ⟨T+1, ?_⟩
  intro t ht
  have he : turn afterLast (1+(t-1)) = turn (start eleven) (1602+(t-1)) := by
    rw [turn_shift afterLast 1 (t-1),turn_shift (start eleven) 1602 (t-1),same_state_at_1602]
  have he' : turn afterLast (1+((t-1)+Q)) = turn (start eleven) (1602+((t-1)+Q)) := by
    rw [turn_shift afterLast 1 ((t-1)+Q),turn_shift (start eleven) 1602 ((t-1)+Q),same_state_at_1602]
  calc
    turn afterLast (t+Q) = turn afterLast (1+((t-1)+Q)) := by rw [show t+Q = 1+((t-1)+Q) by omega]
    _ = turn (start eleven) (1602+((t-1)+Q)) := he'
    _ = turn (start eleven) (1602+(t-1)) := by rw [← Nat.add_assoc]; exact hT _ (by omega)
    _ = turn afterLast (1+(t-1)) := he.symm
    _ = turn afterLast t := by rw [show 1+(t-1)=t by omega]

#print axioms exact_intervention_times
#print axioms exactly_seven
#print axioms directCheck_ok
#print axioms seven_disturbances_nonperiodic
#print axioms seven_disturbances_no_highway
#print axioms seven_disturbances_lap_word
#print axioms seven_disturbances_lap_pose
#print axioms double_lap_length
#print axioms same_state_at_1602
#print axioms eleven_nonperiodic

end LangtonAnt
