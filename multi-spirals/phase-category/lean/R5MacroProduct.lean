import Lean
namespace R5MacroProduct
universe u v w
variable {S : Type u} {A : Type v} {Q : Type w}
def advance (R : S → A → S → Prop) (X : S → Prop) (m : A → Prop)
    (t : S) : Prop := ∃ s a, X s ∧ m a ∧ R s a t
def through (R : S → A → S → Prop) : (S → Prop) → List (A → Prop) → S → Prop
 | X, [], t => X t
 | X, m::L, t => through R (advance R X m) L t
inductive MaskedPath (R : S → A → S → Prop) : S → List (A → Prop) → S → Prop where
 | nil (s : S) : MaskedPath R s [] s
 | cons {s t q : S} {m : A → Prop} {L : List (A → Prop)} {a : A} :
   m a → R s a t → MaskedPath R t L q → MaskedPath R s (m::L) q
theorem through_exact (R : S → A → S → Prop) (X : S → Prop)
 (L : List (A → Prop)) (t : S) :
 through R X L t ↔ ∃ s, X s ∧ MaskedPath R s L t := by
 induction L generalizing X t with
 | nil =>
   constructor
   · intro h; exact ⟨t,h,MaskedPath.nil t⟩
   · rintro ⟨s,h,hp⟩
     cases hp
     exact h
 | cons m L ih =>
   change through R (advance R X m) L t ↔ _
   rw [ih]
   constructor
   · rintro ⟨s,⟨q,a,hq,ha,hr⟩,hp⟩
     exact ⟨q,hq,MaskedPath.cons ha hr hp⟩
   · rintro ⟨q,hq,hp⟩
     cases hp with
     | cons ha hr hp => exact ⟨_,⟨q,_,hq,ha,hr⟩,hp⟩
theorem through_union (R : S → A → S → Prop) (X Y : S → Prop)
 (L : List (A → Prop)) (t : S) :
 through R (fun s => X s ∨ Y s) L t ↔
  through R X L t ∨ through R Y L t := by
 rw [through_exact,through_exact,through_exact]
 constructor
 · rintro ⟨s,h,hp⟩
   cases h with
   | inl h => exact Or.inl ⟨s,h,hp⟩
   | inr h => exact Or.inr ⟨s,h,hp⟩
 · intro h
   cases h with
   | inl h => obtain ⟨s,h,hp⟩ := h; exact ⟨s,Or.inl h,hp⟩
   | inr h => obtain ⟨s,h,hp⟩ := h; exact ⟨s,Or.inr h,hp⟩
-- At each exact physical macro state, union of the input-NFA states
-- is lossless for existential intersection. No path multiplicity is used.
def macroProductStep (R : S → A → S → Prop)
 (M : Q → List (A → Prop) → Q → Prop)
 (x y : Q × S) : Prop :=
 ∃ L, M x.1 L y.1 ∧ MaskedPath R x.2 L y.2
theorem macro_image_exact (R : S → A → S → Prop)
 (M : Q → List (A → Prop) → Q → Prop) (X : S → Prop) (q q' : Q) (t : S) :
 (∃ L, M q L q' ∧ through R X L t) ↔
 (∃ s, X s ∧ macroProductStep R M (q,s) (q',t)) := by
 constructor
 · rintro ⟨L,hm,h⟩
   obtain ⟨s,hx,hp⟩ := (through_exact R X L t).mp h
   exact ⟨s,hx,L,hm,hp⟩
 · rintro ⟨s,hx,L,hm,hp⟩
   exact ⟨L,hm,(through_exact R X L t).mpr ⟨s,hx,hp⟩⟩
#print axioms through_exact
#print axioms through_union
#print axioms macro_image_exact
end R5MacroProduct
