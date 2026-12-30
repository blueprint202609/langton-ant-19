import OddLayer
namespace OddLayer.RowContrast
open OddLayer

/-- Row contrast between the two diagonal parity classes. The potential
accounts for the vertical heading at the unfinished final row. -/
def RowInv (s : WallState) : Prop :=
  (s.q00-s.q01-s.y-(if s.y%2=0 then 1-sign s.north else 1))%4=0 ∧
  (s.q10-s.q11-s.y+(if s.y%2=0 then 0 else sign s.north))%4=0

theorem origin_row : RowInv origin := by simp [RowInv,origin,sign]

theorem pair_row (s : WallState) (a b : Bool) (hs : RowInv s) :
    RowInv (pairStep s a b) := by
  rcases s with ⟨x,y,n,q00,q01,q10,q11⟩
  unfold RowInv at hs ⊢
  rcases hs with ⟨h0,h1⟩
  cases n <;> cases a <;> cases b <;>
    by_cases hy : y%2=0 <;>
    simp [pairStep,sign,hy] at h0 h1 ⊢ <;> split <;> omega

theorem runFrom_row (w : List (Bool×Bool)) (s : WallState) (hs : RowInv s) :
    RowInv (runFrom s w) := by
  induction w generalizing s with
  | nil => exact hs
  | cons p _ ih => exact ih _ (pair_row s p.1 p.2 hs)

theorem restored_row_contrasts (w : List (Bool×Bool))
    (hn : (run w).north=true) (hy : (run w).y%2=0) :
    ((run w).q00-(run w).q01-(run w).y)%4=0 ∧
    ((run w).q10-(run w).q11-(run w).y)%4=0 := by
  have hh := runFrom_row w origin origin_row
  change RowInv (run w) at hh
  unfold RowInv at hh
  simp [hn,hy,sign] at hh
  exact hh

/-- Pure horizontal wall words, not necessarily stride two. -/
def HorizontalEven (l : Layer) : Prop :=
  (run l.turns).north=true ∧ (run l.turns).y=0

theorem shifted_row_contrasts (l : Layer) (hl : HorizontalEven l) (a : Bool) :
    (shiftedCharge l a false - shiftedCharge l a true)%4=0 := by
  rcases hl with ⟨hn,hy⟩
  have hh := restored_row_contrasts l.turns hn (by omega)
  unfold shiftedCharge
  generalize hr : rowShift l = r
  generalize hd : diagShift l = d
  cases r <;> cases d <;> cases a <;> simp [charge,Bool.xor] at * <;> omega

theorem total_row_contrasts (ls : List Layer) (a : Bool)
    (hs : ∀ l ∈ ls, HorizontalEven l) :
    (totalCharge ls a false-totalCharge ls a true)%4=0 := by
  induction ls with
  | nil => rfl
  | cons l t ih =>
    have h0 := shifted_row_contrasts l (hs l (by simp)) a
    have h1 := ih (fun x hx => hs x (by simp [hx]))
    simp [totalCharge]
    omega

theorem total_disp_zero (ls : List Layer)
    (hs : ∀ l ∈ ls, displacementClass l %4=0) :
    totalDisplacement ls %4=0 := by
  induction ls with
  | nil => rfl
  | cons l t ih =>
    have h0 := hs l (by simp)
    have h1 := ih (fun x hx => hs x (by simp [hx]))
    simp [totalDisplacement]
    omega

/-- For stride 4 (or any horizontal displacement multiple of 4),
when each coarse parity bucket holds at most two fine cells, all four
coarse black counts coincide. This excludes every binary eight-phase
profile except 0, 4, or 8 black cells even before the fine stride-4 law. -/
theorem all_four_equal_stride4 (ls : List Layer)
    (hs : ∀ l ∈ ls, HorizontalEven l ∧ displacementClass l %4=0)
    (hb : ∀ a h, 0≤totalCharge ls a h ∧ totalCharge ls a h≤2) :
    totalCharge ls false false=totalCharge ls false true ∧
    totalCharge ls false false=totalCharge ls true false ∧
    totalCharge ls false false=totalCharge ls true true := by
  have hR0 := total_row_contrasts ls false (fun l hm => (hs l hm).1)
  have hR1 := total_row_contrasts ls true (fun l hm => (hs l hm).1)
  have he : ∀ l∈ls, RestoringEven l := by
    intro l hl
    have h := (hs l hl).1
    exact ⟨h.1,by rw [h.2]; decide⟩
  have hD := total_disp_zero ls (fun l hm => (hs l hm).2)
  have hC := total_general_mod ls false he
  have a := hb false false
  have b := hb false true
  have c := hb true false
  have d := hb true true
  omega

#print axioms total_row_contrasts
#print axioms all_four_equal_stride4

end OddLayer.RowContrast
