import DirectCore
namespace LangtonAnt
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def eleven : List (Int × Int) :=
  [(-2,1),(3,4),(4,4),(5,5),(4,7),(3,8),(4,8),(5,8),(5,9),(6,9),(5,10)]

theorem eleven_count : eleven.length = 11 := by decide

def cutA : Option Sim := (playSim gaps ⟨0,40,40,0⟩).bind (runSum [0])
def elevenSteps : List Nat := [10,9,6,1]
theorem eleven_time : total elevenSteps = 1602 := by decide
def cutB : Option Sim := runSum elevenSteps ⟨boardNumber eleven,40,40,0⟩

deriving instance DecidableEq for Sim

theorem exact_cut_sim : cutA = cutB ∧ cutA.isSome = true := by decide +kernel

theorem track_unique {e : Sim} {s t : State}
    (hs : Tracks e s.grid s.pose) (ht : Tracks e t.grid t.pose) : s=t := by
  have hb : s.grid = t.grid := by
    funext x y
    by_cases h : inside x y
    · exact (hs.grid.1 x y h).trans (ht.grid.1 x y h).symm
    · exact (hs.grid.2 x y h).trans (ht.grid.2 x y h).symm
  have hp := hs.pose.trans ht.pose.symm
  cases s
  cases t
  simp only [State.mk.injEq]
  exact ⟨hb,hp⟩

theorem cutA_tracks {e : Sim} (h : cutA=some e) :
    Tracks e (run 1 afterLast).grid (run 1 afterLast).pose := by
  simp only [cutA,Option.bind_eq_some_iff] at h
  obtain ⟨e0,h0,h1⟩ := h
  have h' := runSum_ok [0] (playSim_ok gaps initialTracks h0) h1
  exact h'

theorem cutB_tracks {e : Sim} (h : cutB=some e) :
    Tracks e (run 1602 (start eleven)).grid (run 1602 (start eleven)).pose := by
  have h0 : Tracks ⟨boardNumber eleven,40,40,0⟩ (start eleven).grid (start eleven).pose :=
    ⟨boardNumber_ok eleven (by decide),by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  rw [← eleven_time]
  exact runSum_ok elevenSteps h0 h

/-- Optional comparison only: the proof of the seven disturbances does not use this equality. -/
theorem same_state_at_1602 : run 1 afterLast = run 1602 (start eleven) := by
  obtain ⟨he,hs⟩ := exact_cut_sim
  obtain ⟨e,h⟩ := Option.isSome_iff_exists.mp hs
  exact track_unique (cutA_tracks h) (cutB_tracks (he.symm.trans h))

end LangtonAnt

#print axioms LangtonAnt.same_state_at_1602
