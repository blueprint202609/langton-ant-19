import Lean
namespace R5RayReversal
def runRay : Bool → List Bool → Option Bool
  | b, [] => some b
  | b, c::cs => if c=b then runRay (!b) cs else none
def invertWord (w : List Bool) : List Bool := w.reverse.map (!·)
theorem run_append (b : Bool) (w v : List Bool) :
    runRay b (w++v) = (runRay b w).bind (fun c => runRay c v) := by
  induction w generalizing b with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append,runRay]
    split <;> simp_all
theorem invert_ray (b c : Bool) (w : List Bool)
    (h : runRay b w = some c) : runRay c (invertWord w) = some b := by
  induction w generalizing b c with
  | nil =>
    simp [runRay] at h
    subst c
    rfl
  | cons x xs ih =>
    simp only [runRay] at h
    split at h
    next e =>
      subst x
      have hx := ih (!b) c h
      simp only [invertWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
      rw [run_append]
      change (runRay c (invertWord xs)).bind (fun q => runRay q [!b]) = some b
      rw [hx]
      cases b <;> decide
    next e => contradiction
-- The reversed-complement of the standard wall is a cyclic shift by 18.
def V : List Bool := [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false]
theorem wall_reverse_phase : invertWord V = V.drop 18 ++ V.take 18 := by decide
#print axioms run_append
#print axioms invert_ray
#print axioms wall_reverse_phase
end R5RayReversal
