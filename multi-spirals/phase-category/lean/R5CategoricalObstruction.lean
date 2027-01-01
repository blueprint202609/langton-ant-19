import Lean
namespace R5CategoricalObstruction
-- The free path category of a directed, rank-labelled graph.
-- Objects need not be finite. A path label is the chronological composite.
inductive Path {Obj Rank : Type}
    (E : Obj → Obj → (Rank → Rank) → Prop) :
    Obj → Obj → (Rank → Rank) → Prop
 | nil (a : Obj) : Path E a a id
 | cons {a b c : Obj} {f g : Rank → Rank} :
    E a b f → Path E b c g → Path E a c (g ∘ f)

theorem path_monotone {Obj Rank : Type}
    {E : Obj → Obj → (Rank → Rank) → Prop}
    (F : Obj → Nat)
    (mono : ∀ a b f, E a b f → F a≤F b)
    {a b : Obj} {f : Rank → Rank} (p : Path E a b f) :
    F a≤F b := by
  induction p with
  | nil a => exact Nat.le_refl _
  | @cons a b c f g e rest ih =>
    exact Nat.le_trans (mono a b f e) ih
-- A monotone functor to a poset forces every closed path into one fibre.
-- If that fibre has a common fixed rank, every closed rank action fixes it.
theorem fibre_fixed {Obj Rank : Type}
    {E : Obj → Obj → (Rank → Rank) → Prop}
    (F : Obj → Nat) (w : Nat → Rank)
    (mono : ∀ a b f, E a b f → F a≤F b)
    (fix : ∀ a b f, E a b f → F a=F b → f (w (F a))=w (F a))
    {a b : Obj} {f : Rank → Rank}
    (p : Path E a b f) (h : F a=F b) :
    f (w (F a))=w (F a) := by
  induction p with
  | nil a => rfl
  | @cons a b c f g e rest ih =>
    have h1 := mono a b f e
    have h2 := path_monotone F mono rest
    have h3 : F a=F b := by omega
    have h4 : F b=F c := by omega
    have hf := fix a b f e h3
    have hg := ih h4
    simp only [Function.comp_apply,hf]
    rw [h3]
    exact hg
theorem closed_fixed {Obj Rank : Type}
    {E : Obj → Obj → (Rank → Rank) → Prop}
    (F : Obj → Nat) (w : Nat → Rank)
    (mono : ∀ a b f, E a b f → F a≤F b)
    (fix : ∀ a b f, E a b f → F a=F b → f (w (F a))=w (F a))
    {a : Obj} {f : Rank → Rank} (p : Path E a a f) :
    f (w (F a))=w (F a) := fibre_fixed F w mono fix p rfl

-- Count exceptional edges by the telescoping potential.
-- s is marked drop count, m is exceptional-edge budget.
inductive GradedPath : Int → Int → Int → Int → Prop
 | nil (a : Int) : GradedPath a a 0 0
 | cons {a b c s m S M : Int} :
    s≤m+a-b → GradedPath b c S M →
    GradedPath a c (s+S) (m+M)
theorem graded_bound {a b S M : Int} (p : GradedPath a b S M) :
    S≤M+a-b := by
  induction p with
  | nil a => omega
  | cons h rest ih => omega
theorem closed_drop_budget {a S M : Int} (p : GradedPath a a S M) :
    S≤M := by have h:=graded_bound p; omega
#print axioms path_monotone
#print axioms fibre_fixed
#print axioms closed_fixed
#print axioms graded_bound
#print axioms closed_drop_budget
end R5CategoricalObstruction
