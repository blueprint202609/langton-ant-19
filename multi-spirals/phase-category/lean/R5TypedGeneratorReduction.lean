import Lean
namespace R5TypedGeneratorReduction
universe u v
variable {O : Type u} {A : Type v}
-- The generator relation remembers both phase objects and the exact word.
inductive Path (G : O → O → List A → Prop) : O → O → List A → Prop where
 | id (p : O) : Path G p p []
 | cons {p q r : O} {w v : List A} :
   G p q w → Path G q r v → Path G p r (w++v)
theorem append {G : O → O → List A → Prop} {p q r : O} {u v : List A}
 (h : Path G p q u) (k : Path G q r v) : Path G p r (u++v) := by
 induction h with
 | id => exact k
 | cons e path ih =>
   rw [List.append_assoc]
   exact Path.cons e (ih k)
theorem refines {G H : O → O → List A → Prop}
 (rewrite : ∀ p q w, G p q w → Path H p q w)
 {p q : O} {w : List A} (h : Path G p q w) : Path H p q w := by
 induction h with
 | id p => exact Path.id p
 | cons e path ih => exact append (rewrite _ _ _ e) ih
theorem generated_equiv {G H : O → O → List A → Prop}
 (sub : ∀ p q w, H p q w → G p q w)
 (factors : ∀ p q w, G p q w → Path H p q w)
 (p q : O) (w : List A) : Path G p q w ↔ Path H p q w := by
 constructor
 · exact refines factors
 · apply refines
   intro p q w hg
   have h : Path G p q (w++[]) := Path.cons (sub p q w hg) (Path.id q)
   simpa using h
#print axioms generated_equiv
end R5TypedGeneratorReduction
