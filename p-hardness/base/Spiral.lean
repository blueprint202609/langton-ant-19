import Core
/-! South-west exit, part 1: every later double lap stays outside the square. -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- `(x,y)` is outside the square `|x| ≤ r`, `|y| ≤ r`. -/
def Far (r x y : Int) : Prop := x < -r ∨ r < x ∨ y < -r ∨ r < y
instance (r a c : Int) : Decidable (Far r a c) := by unfold Far; infer_instance

/-- some signed coordinate is at least `b` -/
def Bound (b : Int) (e : Ev) : Prop := b ≤ e.1 ∨ e.1 ≤ -b ∨ b ≤ e.2.1 ∨ e.2.1 ≤ -b

def outB (b sx sy : Int) (e : Ev) : Bool := decide
  ((b ≤ e.1 ∧ sx = 4) ∨ (e.1 ≤ -b ∧ sx = -4) ∨ (b ≤ e.2.1 ∧ sy = 4) ∨ (e.2.1 ≤ -b ∧ sy = -4))

def stripB (b sx sy ux uy : Int) (e : Ev) : Bool := decide
  ((b ≤ e.1 ∧ sx = 4 ∧ ux = 0) ∨ (e.1 ≤ -b ∧ sx = -4 ∧ ux = 0) ∨
   (b ≤ e.2.1 ∧ sy = 4 ∧ uy = 0) ∨ (e.2.1 ≤ -b ∧ sy = -4 ∧ uy = 0))

theorem out_sound (b sx sy : Int) (e : Ev) (k : Nat) (h : outB b sx sy e = true) :
    Bound (b+4*(k:Int)) (sh ((k:Int)*sx) ((k:Int)*sy) e) := by
  simp only [outB, decide_eq_true_eq] at h
  unfold Bound sh; simp only
  rcases h with h|h|h|h <;> rw [h.2] <;> omega

theorem strip_sound (b sx sy ux uy : Int) (e : Ev) (k i : Nat)
    (h : stripB b sx sy ux uy e = true) :
    Bound (b+4*(k:Int)) (sh ((k:Int)*sx+(i:Int)*ux) ((k:Int)*sy+(i:Int)*uy) e) := by
  simp only [stripB, decide_eq_true_eq] at h
  unfold Bound sh; simp only
  rcases h with h|h|h|h <;> rw [h.2.1, h.2.2] <;> omega

def segBoundB (b : Int) (g : Seg) : Bool :=
  (g.evV.all (stripB b g.sx g.sy g.ux g.uy)) &&
  (g.evW.all (outB b (g.sx+g.ux) (g.sy+g.uy)))

theorem segBound_sound (b : Int) (g : Seg) (k : Nat) (h : segBoundB b g = true) :
    ∀ e ∈ segE k g, Bound (b+4*(k:Int)) e := by
  simp only [segBoundB, Bool.and_eq_true] at h
  intro e he
  rw [segE, List.mem_append] at he
  rcases he with he|he
  · obtain ⟨i,_,hei⟩ := List.mem_flatMap.1 he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hei
    exact strip_sound _ _ _ _ _ _ _ _ (List.all_eq_true.1 h.1 _ hf)
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.1 he
    exact out_sound _ _ _ _ _ (List.all_eq_true.1 h.2 _ hf)

theorem segs_bound : segs.all (segBoundB 26) = true := by decide +kernel

/-- every read of double lap `k > m` is outside the square of radius `28+4m` -/
theorem lap_far (m k : Nat) (hm : m+1 ≤ k) :
    ReadsIn (Far (28+4*(m:Int))) (lapW k) (Z k) := by
  intro e he
  rw [evZ k (inv k).pos] at he
  obtain ⟨g,hg,hge⟩ := List.mem_flatMap.1 he
  have h := segBound_sound 26 g k (List.all_eq_true.1 segs_bound _ hg) e hge
  unfold Bound at h
  unfold Far
  rcases h with h|h|h|h <;> omega

theorem lap_pos_length (m : Nat) : 0 < (lapW m).length := by
  obtain ⟨rest,h⟩ := lapW_head m
  rw [h, List.length_append, reps_length]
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
        have hn' : n=(lapW k).length+(n-(lapW k).length) := by omega
        rw [hn', run_add, ← Z_succ]
        exact ih _ (by omega) (k+1) (by omega)
  exact fun n => all n m (Nat.le_refl _)

end Switch12
