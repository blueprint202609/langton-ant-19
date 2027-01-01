import Lean
namespace R5WeightedTrailCategory
abbrev Mask (A : Type) := A → Bool
def translate {A : Type} (d x : Mask A) : Mask A := fun a => Bool.xor (d a) (x a)
def bitDist (a b : Bool) : Nat := if a=b then 0 else 1
def dist {A : Type} (L : List A) (x y : Mask A) : Nat :=
  L.foldr (fun a n => bitDist (x a) (y a)+n) 0
theorem bit_isometry (d a b : Bool) :
    bitDist (Bool.xor d a) (Bool.xor d b) = bitDist a b := by
  cases d <;> cases a <;> cases b <;> decide
theorem bit_triangle (a b c : Bool) :
    bitDist a c ≤ bitDist a b + bitDist b c := by
  cases a <;> cases b <;> cases c <;> decide
theorem xor_involutive {A : Type} (d x : Mask A) (a : A) :
    translate d (translate d x) a = x a := by
  unfold translate
  cases d a <;> cases x a <;> rfl
theorem isometry {A : Type} (L : List A) (d x y : Mask A) :
    dist L (translate d x) (translate d y) = dist L x y := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold dist at *
    simp only [List.foldr_cons,translate]
    simp only [translate] at ih
    rw [bit_isometry,ih]
theorem triangle {A : Type} (L : List A) (x y z : Mask A) :
    dist L x z ≤ dist L x y + dist L y z := by
  induction L with
  | nil => simp [dist]
  | cons a L ih =>
    have hb := bit_triangle (x a) (y a) (z a)
    unfold dist at *
    simp only [List.foldr_cons]
    omega

-- Cost-graded relations are enriched in the additive cost monoid.
-- Existence of a path of cost zero is exactly ordinary exact composition.
abbrev WRel (A B : Type) := A → B → Nat → Prop
def comp {A B C : Type} (R : WRel A B) (S : WRel B C) : WRel A C :=
  fun a c n => ∃ b i j, R a b i ∧ S b c j ∧ n=i+j
theorem comp_assoc {A B C D : Type} (R : WRel A B) (S : WRel B C) (T : WRel C D) (a : A) (d : D) (n : Nat) :
    comp (comp R S) T a d n ↔ comp R (comp S T) a d n := by
  constructor
  · rintro ⟨c,k,l,⟨b,i,j,hR,hS,hk⟩,hT,hn⟩
    exact ⟨b,i,j+l,hR,⟨c,j,l,hS,hT,rfl⟩,by omega⟩
  · rintro ⟨b,i,k,hR,⟨c,j,l,hS,hT,hk⟩,hn⟩
    exact ⟨c,i+j,l,⟨b,i,j,hR,hS,rfl⟩,hT,by omega⟩
theorem zero_comp {A B C : Type} (R : WRel A B) (S : WRel B C) (a : A) (c : C) :
    comp R S a c 0 ↔ ∃ b, R a b 0 ∧ S b c 0 := by
  constructor
  · rintro ⟨b,i,j,hR,hS,h⟩
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    exact ⟨b,hi ▸ hR,hj ▸ hS⟩
  · rintro ⟨b,hR,hS⟩
    exact ⟨b,0,0,hR,hS,rfl⟩
#print axioms bit_isometry
#print axioms xor_involutive
#print axioms isometry
#print axioms triangle
#print axioms comp_assoc
#print axioms zero_comp
end R5WeightedTrailCategory
