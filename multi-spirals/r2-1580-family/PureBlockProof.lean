import GroupPure
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000
theorem baseline_valid_pure : Valid compactBand compactBlocks compactPose 4 4 (rowGrid certB0) (fun z=>rowGrid certV z.1 z.2=true) := by
  have R := groupPure.1
  have N:flips (rowGrid certB0) (cells (word compactBlocks 0) compactPose)=rowGrid certB1 := by
    have E:=(run_of_reads _ _ _ R).1
    have K:=groupPure.2.1
    rw [E] at K
    exact congrArg State.grid K
  exact ⟨compact_band,compact_geometry,compact_drift,compact_closes,R,groupPure.2.2,
    fun z k hv => by rw [N]; exact cert_leftover cert_masks z k hv⟩
#print axioms baseline_valid_pure
end LangtonAnt
