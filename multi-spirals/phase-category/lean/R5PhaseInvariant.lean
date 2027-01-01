import Lean
namespace R5PhaseInvariant
abbrev Phase := List Nat
def Omega : List Phase :=
  [[0,2,0,1,0],[0,2,0,1,3],[0,2,0,2,0],[0,2,0,2,3],
   [0,2,3,1,0],[0,2,3,1,3],[0,2,3,2,0],[0,2,3,2,3]]
def PL : List Phase :=
  [[0,1,0,0],[0,1,0,3],[0,1,3,1],[0,1,3,2],
   [0,2,1,0],[0,2,1,3],[0,2,2,1],[0,2,2,2]]
def PR : List Phase :=
  [[0,1,2,1],[0,1,2,2],[0,1,3,0],[0,1,3,3]]
def PS : List Phase :=
  [[0,1,0,0],[0,1,0,1],[0,1,0,2],[0,1,0,3],[0,1,3,0],[0,1,3,1],
   [0,1,3,2],[0,1,3,3],[0,2,1,0],[0,2,1,3],[0,2,2,1],[0,2,2,2]]
def normPrefix (p : Phase) : Phase :=
  (p.take 4).map (fun x => Nat.xor x (p.headD 0))
def target (p : Phase) : Bool :=
  (PL ++ PR ++ PS).contains (normPrefix p)
theorem omega_target_disjoint : Omega.all (fun p => !target p) = true := by decide
theorem target_excluded {p : Phase} (hp : p ∈ Omega) : target p = false := by
  have h := (List.all_eq_true.mp omega_target_disjoint) p hp
  cases hq : target p <;> simp_all
inductive Path {A : Type} (R : A → A → Prop) : A → A → Prop
| nil (x : A) : Path R x x
| cons {x y z : A} : R x y → Path R y z → Path R x z
theorem closed_path {A : Type} (R : A → A → Prop) (S : A → Prop)
    (closed : ∀ x y, S x → R x y → S y) {x y : A} (h : Path R x y)
    (hx : S x) : S y := by
  induction h with
  | nil => exact hx
  | cons h1 h2 ih => exact ih (closed _ _ hx h1)
theorem no_target_under_composition (R : Phase → Phase → Prop)
    (closed : ∀ x y, x ∈ Omega → R x y → y ∈ Omega)
    {x y : Phase} (p : Path R x y) (hx : x ∈ Omega) : target y = false :=
  target_excluded (closed_path R (fun v => v ∈ Omega) closed p hx)
#print axioms omega_target_disjoint
#print axioms target_excluded
#print axioms closed_path
#print axioms no_target_under_composition
end R5PhaseInvariant
