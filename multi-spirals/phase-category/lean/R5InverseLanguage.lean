import Lean
namespace R5InverseLanguage
abbrev Rel (A B : Type) := A → B → Prop
def comp {A B C : Type} (R : Rel A B) (S : Rel B C) : Rel A C :=
  fun a c => ∃ b, R a b ∧ S b c
def pre {A B : Type} (R : Rel A B) (T : B → Prop) : A → Prop :=
  fun a => ∃ b, R a b ∧ T b
def image {A B : Type} (R : Rel A B) (X : A → Prop) : B → Prop :=
  fun b => ∃ a, X a ∧ R a b
def box {A B : Type} (R : Rel A B) (Y : B → Prop) : A → Prop :=
  fun a => ∀ b, R a b → Y b
theorem contravariant_pre {A B C : Type} (R : Rel A B) (S : Rel B C)
    (T : C → Prop) (a : A) :
    pre (comp R S) T a ↔ pre R (pre S T) a := by
  constructor
  · rintro ⟨c,⟨b,hr,hs⟩,ht⟩
    exact ⟨b,hr,c,hs,ht⟩
  · rintro ⟨b,hr,c,hs,ht⟩
    exact ⟨c,⟨b,hr,hs⟩,ht⟩
theorem galois {A B : Type} (R : Rel A B) (X : A → Prop) (Y : B → Prop) :
    (∀ b, image R X b → Y b) ↔ (∀ a, X a → box R Y a) := by
  constructor
  · intro h a ha b hr
    exact h b ⟨a,ha,hr⟩
  · rintro h b ⟨a,ha,hr⟩
    exact h a ha b hr
theorem pre_union {A B : Type} (R : Rel A B) (X Y : B → Prop) (a : A) :
    pre R (fun b => X b ∨ Y b) a ↔ pre R X a ∨ pre R Y a := by
  constructor
  · rintro ⟨b,hr,hx | hy⟩
    · exact Or.inl ⟨b,hr,hx⟩
    · exact Or.inr ⟨b,hr,hy⟩
  · rintro (⟨b,hr,hx⟩ | ⟨b,hr,hy⟩)
    · exact ⟨b,hr,Or.inl hx⟩
    · exact ⟨b,hr,Or.inr hy⟩

inductive Run {S C : Type} (T : S → C → S → Prop) : S → List C → S → Prop
| nil (s : S) : Run T s [] s
| cons {s t e : S} {c : C} {cs : List C} :
    T s c t → Run T t cs e → Run T s (c::cs) e
def accept {S C : Type} (T : S → C → S → Prop) (F : S → Prop)
    (s : S) (w : List C) : Prop := ∃ t, Run T s w t ∧ F t
def good {S C : Type} (T : S → C → S → Prop) (F : S → Prop)
    (s : S) : Prop := ∃ w, accept T F s w
def prune {S C : Type} (T : S → C → S → Prop) (F : S → Prop)
    (s : S) (c : C) (t : S) : Prop := T s c t ∧ good T F t
theorem accept_pruned {S C : Type} (T : S → C → S → Prop) (F : S → Prop)
    (s : S) (w : List C) :
    accept T F s w → accept (prune T F) F s w := by
  rintro ⟨t,hr,hf⟩
  induction hr with
  | nil => exact ⟨_, Run.nil _,hf⟩
  | cons h hr ih =>
    obtain ⟨q,hq,hfq⟩ := ih hf
    exact ⟨q,Run.cons ⟨h,⟨_,_,hr,hf⟩⟩ hq,hfq⟩
theorem forget_pruning {S C : Type} (T : S → C → S → Prop) (F : S → Prop)
    (s : S) (w : List C) :
    accept (prune T F) F s w → accept T F s w := by
  rintro ⟨t,hr,hf⟩
  induction hr with
  | nil => exact ⟨_,Run.nil _,hf⟩
  | cons h hr ih =>
    obtain ⟨q,hq,hfq⟩ := ih hf
    exact ⟨q,Run.cons h.1 hq,hfq⟩
theorem prune_exact {S C : Type} (T : S → C → S → Prop) (F : S → Prop)
    (s : S) (w : List C) :
    accept T F s w ↔ accept (prune T F) F s w :=
  ⟨accept_pruned T F s w,forget_pruning T F s w⟩

theorem run_split {S C : Type} {T : S → C → S → Prop}
    {s t : S} (a b : List C) (h : Run T s (a++b) t) :
    ∃ q, Run T s a q ∧ Run T q b t := by
  induction a generalizing s with
  | nil => exact ⟨s,Run.nil s,h⟩
  | cons c cs ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨q,hq,ht⟩ := ih h2
      exact ⟨q,Run.cons h1 hq,ht⟩
theorem empty_prefix_rejects {S C : Type} (T : S → C → S → Prop)
    (F : S → Prop) (s : S) (a : List C)
    (h : ∀ t, Run T s a t → ¬good T F t) (b : List C) :
    ¬accept T F s (a++b) := by
  rintro ⟨t,hr,hf⟩
  obtain ⟨q,hq,ht⟩ := run_split a b hr
  exact h q hq ⟨b,t,ht,hf⟩
#print axioms contravariant_pre
#print axioms galois
#print axioms pre_union
#print axioms prune_exact
#print axioms empty_prefix_rejects
end R5InverseLanguage
