import Core
/-! One finite check for all cells: colour after a list of reads. -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem vl_empty (l : List Ev) (a c : Int) (h : ∀ e ∈ l, ¬(e.1=a ∧ e.2.1=c)) : vl l a c = [] := by
  rw [vl, List.filterMap_eq_nil_iff]
  intro e he; exact if_neg (h e he)

/-- `B` is what the board `A` (moved by `(-d,d)`) becomes after the reads `E` (moved by `(-p,p)`),
on all cells of the guard `g`; only cells of the three lists have to be looked at. -/
def tableB (g : Int → Int → Bool) (A B : List (Int × Int)) (E : List Ev) (d p : Int) : Bool :=
  (A.map (fun q => (q.1-d,q.2+d)) ++ B ++ E.map (fun e => (e.1-p,e.2.1+p))).all fun q =>
    !g q.1 q.2 || (par (A.contains (q.1+d,q.2-d)) (vl E (q.1+p) (q.2-p)) == B.contains (q.1,q.2))

theorem table_sound {g A B E d p} (h : tableB g A B E d p = true) (u v : Int) (hg : g u v = true) :
    par (A.contains (u+d,v-d)) (vl E (u+p) (v-p)) = B.contains (u,v) := by
  by_cases hm : (u,v) ∈ A.map (fun q => (q.1-d,q.2+d)) ++ B ++ E.map (fun e => (e.1-p,e.2.1+p))
  · have := List.all_eq_true.1 h _ hm
    simpa [hg] using this
  · simp only [List.mem_append, List.mem_map, not_or] at hm
    have h1 : (u+d,v-d) ∉ A := fun h => hm.1.1 ⟨_,h,by simp only [Prod.mk.injEq]; omega⟩
    have h3 : vl E (u+p) (v-p) = [] := vl_empty _ _ _ fun e he hh =>
      hm.2 ⟨e,he,by simp only [Prod.mk.injEq]; omega⟩
    rw [h3, par]
    simp [h1, hm.1.2]

end Switch12
