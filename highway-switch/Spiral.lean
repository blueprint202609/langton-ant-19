import BridgeCore
namespace ConvergenceBridge
open Langton

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Far (r : Int) (x y : Int) : Prop := x < -r ∨ r < x ∨ y < -r ∨ r < y

def Bound (b : Int) (e : Ev) : Prop := b ≤ e.1 ∨ e.1 ≤ -b ∨ b ≤ e.2.1 ∨ e.2.1 ≤ -b

def outB (b sx sy : Int) (e : Ev) : Bool := decide
  ((b ≤ e.1 ∧ sx=4) ∨ (e.1 ≤ -b ∧ sx = -4) ∨
   (b ≤ e.2.1 ∧ sy=4) ∨ (e.2.1 ≤ -b ∧ sy = -4))

def stripB (b sx sy ux uy : Int) (e : Ev) : Bool := decide
  ((b ≤ e.1 ∧ sx=4 ∧ ux=0) ∨ (e.1 ≤ -b ∧ sx = -4 ∧ ux=0) ∨
   (b ≤ e.2.1 ∧ sy=4 ∧ uy=0) ∨ (e.2.1 ≤ -b ∧ sy = -4 ∧ uy=0))

theorem out_sound (b sx sy : Int) (e : Ev) (k : Nat) (h : outB b sx sy e = true) :
    Bound (b+4*(k:Int)) (sh ((k:Int)*sx) ((k:Int)*sy) e) := by
  simp only [outB,decide_eq_true_eq] at h
  unfold Bound sh; simp only [Prod.fst, Prod.snd]
  rcases h with h|h|h|h
  · left; rw [h.2]; omega
  · right; left; rw [h.2]; omega
  · right; right; left; rw [h.2]; omega
  · right; right; right; rw [h.2]; omega

theorem strip_sound (b sx sy ux uy : Int) (e : Ev) (k i : Nat)
    (h : stripB b sx sy ux uy e = true) :
    Bound (b+4*(k:Int)) (sh ((k:Int)*sx+(i:Int)*ux) ((k:Int)*sy+(i:Int)*uy) e) := by
  simp only [stripB,decide_eq_true_eq] at h
  unfold Bound sh; simp only [Prod.fst, Prod.snd]
  rcases h with h|h|h|h
  · left; rw [h.2.1,h.2.2]; omega
  · right; left; rw [h.2.1,h.2.2]; omega
  · right; right; left; rw [h.2.1,h.2.2]; omega
  · right; right; right; rw [h.2.1,h.2.2]; omega

def segBoundB (b : Int) (g : Seg) : Bool :=
  (g.evV.all (stripB b g.sx g.sy g.ux g.uy)) &&
  (g.evW.all (outB b (g.sx+g.ux) (g.sy+g.uy)))

theorem segBound_sound (b : Int) (g : Seg) (k : Nat) (h : segBoundB b g = true) :
    ∀ e ∈ segE k g, Bound (b+4*(k:Int)) e := by
  simp only [segBoundB,Bool.and_eq_true] at h
  intro e he
  rw [segE,List.mem_append] at he
  rcases he with he|he
  · obtain ⟨i,hi,hei⟩ := List.mem_flatMap.1 he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hei
    exact strip_sound _ _ _ _ _ _ _ _ (List.all_eq_true.1 h.1 _ hf)
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.1 he
    exact out_sound _ _ _ _ _ (List.all_eq_true.1 h.2 _ hf)

theorem segs_bound : segs.all (segBoundB 28) = true := by decide +kernel

theorem lap_far (m k : Nat) (hm : m ≤ k) :
    ReadsIn (Far (27+4*(m:Int))) (lapW k) (Z k) := by
  intro e he
  rw [evZ k (inv k).pos] at he
  obtain ⟨g,hg,hge⟩ := List.mem_flatMap.1 he
  have h := segBound_sound 28 g k (List.all_eq_true.1 segs_bound _ hg) e hge
  unfold Bound at h
  unfold Far
  rcases h with h|h|h|h <;> omega

theorem lap_pos_length (m : Nat) : 0 < (lapW m).length := by
  obtain ⟨rest,h⟩ := lapW_head m
  rw [h,List.length_append,reps_length]
  omega

theorem future_in_laps (P : Int → Int → Prop) (m : Nat)
    (h : ∀ k, m ≤ k → ReadsIn P (lapW k) (Z k)) :
    ∀ n, P (run n (Z m)).x (run n (Z m)).y := by
  have all : ∀ n k, m ≤ k → P (run n (Z k)).x (run n (Z k)).y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hk
      by_cases hn : n < (lapW k).length
      · exact h k hk _ (foll_read_mem _ _ (inv k).fol n hn)
      · have hp := lap_pos_length k
        have hlt : n-(lapW k).length<n := by omega
        have hn' : n=(lapW k).length+(n-(lapW k).length) := by omega
        rw [hn',run_add,← Z_succ]
        exact ih _ hlt (k+1) (by omega)
  exact fun n => all n m (Nat.le_refl _)

theorem spiral_lap_protected (m : Nat) (t : State)
    (h : SameOn (Far (27+4*(m:Int))) (Z m) t) : ¬ EventuallyPeriodic t := by
  have ht := same_turns _ _ _ h (future_in_laps _ m (lap_far m))
  intro hp
  obtain ⟨P,hP,N,hN⟩ := hp
  have hnp : ¬ EventuallyPeriodic (Z m) := original_suffix_nonperiodic (tm m)
  apply hnp
  refine ⟨P,hP,N,fun n hn => ?_⟩
  rw [ht (n+P),ht n]
  exact hN n hn

end ConvergenceBridge
