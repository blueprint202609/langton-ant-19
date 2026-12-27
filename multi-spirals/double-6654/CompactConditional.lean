import SplitGeometry
import ConcreteMasks
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
/-- Infinite part is completely kernel checked. The remaining finite premises
    concern the certified state after the prefix, the first four-lap word,
    and its visited/updated grid. No additional axioms are introduced. -/
theorem compact_valid_from_finite
    (hread : Reads (word compactBlocks 0) (rowGrid compactB0) compactPose)
    (hvis : ∀ z ∈ cells (word compactBlocks 0) compactPose,
      rowGrid compactVisited z.1 z.2 = true)
    (hupdate : flips (rowGrid compactB0) (cells (word compactBlocks 0) compactPose) = rowGrid compactB1) :
    Valid compactBand compactBlocks compactPose (-4) 4
      (rowGrid compactB0) (fun z => rowGrid compactVisited z.1 z.2 = true) := by
  refine ⟨compact_band,compact_geometry,compact_drift,compact_closes,hread,hvis,?_⟩
  intro z k hv
  rw [hupdate]
  exact compact_leftover z k hv
/-- The resulting actual trajectory is never eventually periodic once the
    finite base and prefix are verified. -/
theorem compact_never_periodic_from_finite
    (hread : Reads (word compactBlocks 0) (rowGrid compactB0) compactPose)
    (hvis : ∀ z ∈ cells (word compactBlocks 0) compactPose,
      rowGrid compactVisited z.1 z.2 = true)
    (hupdate : flips (rowGrid compactB0) (cells (word compactBlocks 0) compactPose) = rowGrid compactB1)
    (s : State) (hprefix : run 559499 s = ⟨rowGrid compactB0,compactPose⟩) (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn s (t+Q) = turn s t :=
  never_periodic (compact_valid_from_finite hread hvis hupdate) compact_breaks s 559499 hprefix Q hQ

#print axioms compact_valid_from_finite
#print axioms compact_never_periodic_from_finite
end LangtonAnt
