import Lean
namespace R5LanguageBisimulation
universe u v w
def accepts {S : Type u} {A : Type v}
 (step : S → A → S → Prop) (final : S → Prop) : S → List A → Prop
 | s, [] => final s
 | s, a::xs => ∃ t, step s a t ∧ accepts step final t xs
-- A quotient with exact successor-class images and exact final labels
-- preserves and reflects every finite word, without a bound on length.
theorem quotient_exact {S : Type u} {A : Type v} {T : Type w}
 (f : S → T) (step : S → A → S → Prop) (qstep : T → A → T → Prop)
 (final : S → Prop) (qfinal : T → Prop)
 (hfinal : ∀ s, final s ↔ qfinal (f s))
 (hstep : ∀ s a q, qstep (f s) a q ↔ ∃ t, step s a t ∧ f t=q)
 (s : S) (word : List A) :
 accepts step final s word ↔ accepts qstep qfinal (f s) word := by
 induction word generalizing s with
 | nil => exact hfinal s
 | cons a xs ih =>
   constructor
   · intro h
     obtain ⟨t,ht,ha⟩ := h
     exact ⟨f t,(hstep s a (f t)).mpr ⟨t,ht,rfl⟩,(ih t).mp ha⟩
   · intro h
     obtain ⟨q,hq,ha⟩ := h
     obtain ⟨t,ht,heq⟩ := (hstep s a q).mp hq
     exact ⟨t,ht,(ih t).mpr (by rw [heq]; exact ha)⟩
-- Terminal phase is a parameter, so the theorem applies to every subset
-- of phase classes, rather than just the union of final states.
theorem phase_subset_exact {S : Type u} {A : Type v} {T : Type w} {P : Type}
 (f : S → T) (step : S → A → S → Prop) (qstep : T → A → T → Prop)
 (label : S → P → Prop) (qlabel : T → P → Prop) (allowed : P → Prop)
 (hlabel : ∀ s p, label s p ↔ qlabel (f s) p)
 (hstep : ∀ s a q, qstep (f s) a q ↔ ∃ t, step s a t ∧ f t=q)
 (s : S) (word : List A) :
 accepts step (fun s => ∃ p, allowed p ∧ label s p) s word ↔
 accepts qstep (fun t => ∃ p, allowed p ∧ qlabel t p) (f s) word := by
 apply quotient_exact f step qstep _ _ _ hstep
 intro s
 constructor
 · rintro ⟨p,hp,hl⟩
   exact ⟨p,hp,(hlabel s p).mp hl⟩
 · rintro ⟨p,hp,hl⟩
   exact ⟨p,hp,(hlabel s p).mpr hl⟩
#print axioms quotient_exact
#print axioms phase_subset_exact
end R5LanguageBisimulation
