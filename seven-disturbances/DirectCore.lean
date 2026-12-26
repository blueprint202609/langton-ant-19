import FoldCore
namespace LangtonAnt
/-! Direct proof of seven prescribed disturbances on an initially white board.
    Based on the MIT-licensed generic folding checker by Henrique Balieiro.
    The certificate below is independently generated for this trajectory. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def disturb (s : State) : State :=
  ⟨flip s.grid s.pose.x s.pose.y, s.pose⟩

def disturbSim (e : Sim) : Sim :=
  force (Nat.xor e.N (Nat.shiftLeft 1 (e.X + 80*e.Y))) fun n =>
    ⟨n, e.X, e.Y, e.D⟩

theorem disturbSim_ok {e : Sim} {s : State} (h : Tracks e s.grid s.pose) :
    Tracks (disturbSim e) (disturb s).grid (disturb s).pose := by
  have hc := tracks_color h
  have hg := describes_flip h.grid hc.1
  rw [hc.2.1] at hg
  simp only [disturbSim, force_eq, disturb]
  exact ⟨hg,h.px,h.py,h.dx,h.dy,h.hD,h.hX,h.hY⟩

/-- Each gap is encoded as a list of binary exponents to make kernel replay efficient. -/
def gaps : List (List Nat) := [[6, 5, 4, 3, 1, 0], [8, 5, 4, 3, 2, 1], [1, 0], [2, 1], [8, 5, 3], [9, 8, 5, 4, 3, 2, 1], [4, 3, 0]]

def eventTimes : List (List Nat) → Nat → List Nat
  | [], _ => []
  | g::gs, t => (t + total g) :: eventTimes gs (t + total g)

theorem exact_intervention_times : eventTimes gaps 0 = [123,441,444,450,746,1576,1601] := by decide
theorem exactly_seven : gaps.length = 7 := by decide

/-- Ordinary updates for each gap, then one external flip at the current site, without movement. -/
def play : List (List Nat) → State → State
  | [], s => s
  | g::gs, s => play gs (disturb (run (total g) s))

def playSim : List (List Nat) → Sim → Option Sim
  | [], e => some e
  | g::gs, e => (runSum g e).bind fun e' => playSim gs (disturbSim e')

theorem playSim_ok (gs : List (List Nat)) : ∀ {e e' : Sim} {s : State},
    Tracks e s.grid s.pose → playSim gs e = some e' →
      Tracks e' (play gs s).grid (play gs s).pose := by
  induction gs with
  | nil => intro e e' s h he; simp only [playSim,Option.some.injEq] at he; subst e'; exact h
  | cons g gs ih =>
    intro e e' s h he
    simp only [playSim,Option.bind_eq_some_iff] at he
    obtain ⟨e1,h1,h2⟩ := he
    exact ih (disturbSim_ok (runSum_ok g h h1)) h2

/-- Time 1601 immediately after the external flip, before the ordinary read. -/
def afterLast : State := play gaps (start [])

def tailSteps : List Nat := [13, 10, 9, 8, 5, 2, 1]
theorem tail_time : total tailSteps = 10022 := by decide

def directCert : Certificate := {
  L := []
  steps := tailSteps
  bs := [⟨V, 6, 2, 0, -4⟩,
    ⟨[false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, true, false, false, true, false, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false, false, true, true, true, true, false, true, false], 1, 0, 0, 0⟩,
    ⟨V, 6, 2, 4, 0⟩,
    ⟨[false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, false, true, false], 1, 0, 0, 0⟩,
    ⟨V, 1, 0, 4, 0⟩,
    ⟨[false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, false, true, false, false, false, false, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, true, false, false, true, true, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, false, true, true, true, true, false, true, false], 1, 0, 0, 0⟩,
    ⟨V, 8, 2, 0, 4⟩,
    ⟨[false, false, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, false, true, false, false, false, false, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, true, false, false, true, true, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, false, true, true, true, true, false, true, false], 1, 0, 0, 0⟩,
    ⟨V, 7, 2, -4, 0⟩,
    ⟨[false, false, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, false, true, false, false, false, false, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, true, false, false, true, true, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, false, true, true, true, true, false, true, false], 1, 0, 0, 0⟩,
    ⟨V, 8, 2, 0, -4⟩,
    ⟨[false, false, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, false, true, false, false, false, false, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, true, false, false, true, true, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, false, true, true, true, true, false, true, false], 1, 0, 0, 0⟩,
    ⟨V, 8, 2, 4, 0⟩,
    ⟨[false, false, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, false, true, false], 1, 0, 0, 0⟩,
    ⟨V, 2, 0, 4, 0⟩,
    ⟨[false, false, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, true, false, false, true, false, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false, false, true, true, true, true, false, true, false], 1, 0, 0, 0⟩,
    ⟨V, 8, 2, 0, 4⟩,
    ⟨[false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, true, false, false, true, false, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false, false, true, true, true, true, false, true, false], 1, 0, 0, 0⟩,
    ⟨V, 7, 2, -4, 0⟩,
    ⟨[false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, true, false, false, true, false, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false, false, true, true, true, true, false, true, false], 1, 0, 0, 0⟩]
  f := ⟨0,6,-5,13⟩
}

def prefixSim : Option Sim :=
  (playSim gaps ⟨0,40,40,0⟩).bind (runSum tailSteps)

def base : State := run (total tailSteps) afterLast

def directCheck : Bool :=
  bandB directCert.f && (breaksB directCert.bs &&
  match prefixSim with
  | none => false
  | some e =>
    match readBlocks directCert.bs ⟨e,0⟩ with
    | none => false
    | some g =>
      decide (poseOf e = ⟨-26,17,-1,0⟩) &&
      (decide (((g.e.X:Int)-e.X,(g.e.Y:Int)-e.Y) = (-4,4)) &&
       checkLap directCert e g))

theorem initialTracks : Tracks ⟨0,40,40,0⟩ (start []).grid (start []).pose :=
  ⟨boardNumber_ok [] (by simp),by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem prefixTracks {e : Sim} (h : prefixSim = some e) : Tracks e base.grid base.pose := by
  simp only [prefixSim,Option.bind_eq_some_iff] at h
  obtain ⟨e1,h1,h2⟩ := h
  exact runSum_ok tailSteps (playSim_ok gaps initialTracks h1) h2

theorem direct_valid (h : directCheck = true) :
    base.pose = ⟨-26,17,-1,0⟩ ∧ Breaks directCert.bs ∧
      ∃ Vis, Valid directCert.f directCert.bs base.pose (-4) 4 base.grid Vis := by
  simp only [directCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hf,hq,h⟩ := h
  split at h
  · cases h
  · rename_i e0 he0
    split at h
    · cases h
    · rename_i g1 hg1
      simp only [Bool.and_eq_true,decide_eq_true_eq,checkLap,Nat.beq_eq] at h
      obtain ⟨hp,hdxy,hD,hd,hb,hs⟩ := h
      have r1 := prefixTracks he0
      have l1 := readBlocks_ok directCert.bs r1 hg1
      have hp0 := r1.pose
      have hp1 := l1.tracks.pose
      rw [← hp0] at hb
      have hf' := hf
      simp only [bandB,decide_eq_true_eq] at hf'
      have cert : Valid directCert.f directCert.bs base.pose ((g1.e.X:Int)-e0.X) ((g1.e.Y:Int)-e0.Y) base.grid (Seen g1.V) :=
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
