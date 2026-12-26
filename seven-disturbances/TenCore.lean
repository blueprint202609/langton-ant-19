import DirectCore
namespace LangtonAnt
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ten : List (Int × Int) :=
  [(-2,1),(3,4),(4,4),(5,5),(2,7),(4,7),(5,8),(5,9),(6,9),(5,10)]

theorem ten_count : ten.length = 10 := by decide
theorem ten_distinct : ten.Nodup := by decide

def tenSteps : List Nat := [13,11,10,8,6,4,3,1,0]
theorem ten_time : total tenSteps = 11611 := by decide

def tenPrefix : Option Sim := runSum tenSteps ⟨boardNumber ten,40,40,0⟩
def tenBase : State := run (total tenSteps) (start ten)

def tenCheck : Bool :=
  bandB directCert.f && (breaksB directCert.bs &&
  match tenPrefix with
  | none => false
  | some e =>
    match readBlocks directCert.bs ⟨e,0⟩ with
    | none => false
    | some g =>
      decide (poseOf e = ⟨-26,17,-1,0⟩) &&
      (decide (((g.e.X:Int)-e.X,(g.e.Y:Int)-e.Y) = (-4,4)) &&
       checkLap directCert e g))

theorem tenPrefixTracks {e : Sim} (h : tenPrefix=some e) : Tracks e tenBase.grid tenBase.pose := by
  have h0 : Tracks ⟨boardNumber ten,40,40,0⟩ (start ten).grid (start ten).pose :=
    ⟨boardNumber_ok ten (by decide),by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact runSum_ok tenSteps h0 h

theorem ten_valid (h : tenCheck = true) :
    tenBase.pose = ⟨-26,17,-1,0⟩ ∧ Breaks directCert.bs ∧
      ∃ Vis, Valid directCert.f directCert.bs tenBase.pose (-4) 4 tenBase.grid Vis := by
  simp only [tenCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hf,hq,h⟩ := h
  split at h
  · cases h
  · rename_i e0 he0
    split at h
    · cases h
    · rename_i g1 hg1
      simp only [Bool.and_eq_true,decide_eq_true_eq,checkLap,Nat.beq_eq] at h
      obtain ⟨hp,hdxy,hD,hd,hb,hs⟩ := h
      have r1 := tenPrefixTracks he0
      have l1 := readBlocks_ok directCert.bs r1 hg1
      have hp0 := r1.pose
      have hp1 := l1.tracks.pose
      rw [← hp0] at hb
      have hf' := hf
      simp only [bandB,decide_eq_true_eq] at hf'
      have cert : Valid directCert.f directCert.bs tenBase.pose ((g1.e.X:Int)-e0.X) ((g1.e.Y:Int)-e0.Y) tenBase.grid (Seen g1.V) :=
        { band := ⟨hf'.1,hf'.2.1⟩
          good := goodB_ok _ _ _ _ _ hb
          drift_eq := hd
          closes := by
            rw [hp1,hp0]
            simp only [poseOf,Pose.shift,hD,Pose.mk.injEq,and_true]
            constructor <;> omega
          reads0 := l1.reads
          visited := l1.fresh
          leftover := fun z k hv => leftover_ok r1.grid l1.tracks.grid hf hs z k hv }
      have hx := congrArg Prod.fst hdxy
      have hy := congrArg Prod.snd hdxy
      dsimp at hx hy
      rw [hx,hy] at cert
      exact ⟨hp0.trans hp,breaksB_ok _ hq,Seen g1.V,cert⟩

end LangtonAnt
