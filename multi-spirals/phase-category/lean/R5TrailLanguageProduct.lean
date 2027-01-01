import Lean
namespace R5TrailLanguageProduct
universe u v w
abbrev Relation (X Y : Type) := X → Y → Prop
def compose {X Y Z : Type} (R : Relation X Y) (S : Relation Y Z) : Relation X Z :=
  fun x z => ∃ y, R x y ∧ S y z
theorem associative {X Y Z W : Type} (R : Relation X Y) (S : Relation Y Z) (T : Relation Z W) (x : X) (w : W) :
    compose (compose R S) T x w ↔ compose R (compose S T) x w := by
  constructor
  · rintro ⟨z,⟨y,hy,hz⟩,hw⟩
    exact ⟨y,hy,z,hz,hw⟩
  · rintro ⟨y,hy,z,hz,hw⟩
    exact ⟨z,⟨y,hy,hz⟩,hw⟩

-- A labelled transducer consumes one input column and produces one output
-- column at each step. Full state data includes mode, frontier and phase.
abbrev Step (S X Y : Type) := S → X → Y → S → Prop
inductive Run {S X Y : Type} (T : Step S X Y) : S → List X → List Y → S → Prop
  | nil (s : S) : Run T s [] [] s
  | cons {s t e x y xs ys} : T s x y t → Run T t xs ys e →
      Run T s (x::xs) (y::ys) e
def product {S T X Y Z : Type} (A : Step S X Y) (B : Step T Y Z) :
    Step (S × T) X Z := fun p x z q => ∃ y, A p.1 x y q.1 ∧ B p.2 y z q.2
theorem synchronize {S T X Y Z : Type} {A : Step S X Y} {B : Step T Y Z}
    {s t s' t' xs ys zs} (hA : Run A s xs ys s') (hB : Run B t ys zs t') :
    Run (product A B) (s,t) xs zs (s',t') := by
  induction hA generalizing t t' zs with
  | nil s =>
    cases hB
    exact Run.nil _
  | cons h hs ih =>
    cases hB with
    | cons hb ht =>
      refine Run.cons ?_ (ih ht)
      exact ⟨_,h,hb⟩

theorem project {S T X Y Z : Type} {A : Step S X Y} {B : Step T Y Z}
    {p q xs zs} (h : Run (product A B) p xs zs q) :
    ∃ ys, Run A p.1 xs ys q.1 ∧ Run B p.2 ys zs q.2 := by
  induction h with
  | nil s => exact ⟨[],Run.nil _,Run.nil _⟩
  | cons h hs ih =>
    obtain ⟨y,ha,hb⟩ := h
    obtain ⟨ys,hsa,hsb⟩ := ih
    exact ⟨y::ys,Run.cons ha hsa,Run.cons hb hsb⟩
theorem product_exact {S T X Y Z : Type} {A : Step S X Y} {B : Step T Y Z}
    {s s' t t' xs zs} :
    Run (product A B) (s,t) xs zs (s',t') ↔
      ∃ ys, Run A s xs ys s' ∧ Run B t ys zs t' := by
  constructor
  · exact project
  · rintro ⟨ys,ha,hb⟩
    exact synchronize ha hb

-- Set-valued states are exact existential projection with a shared
-- intermediate symbol. They are monotone under inclusion, useful for
-- antichain pruning of the reachable subsets.
def push {S X Y : Type} (A : Step S X Y) (U : S → Prop) (x : X) (y : Y) : S → Prop :=
  fun s' => ∃ s, U s ∧ A s x y s'
theorem push_mono {S X Y : Type} (A : Step S X Y) {U V : S → Prop} (h : ∀ s, U s → V s) (x : X) (y : Y) :
    ∀ s', push A U x y s' → push A V x y s' := by
  intro s' hs
  obtain ⟨s,hu,ha⟩ := hs
  exact ⟨s,h s hu,ha⟩
theorem fiber_product_push {S T X Y Z : Type} (A : Step S X Y) (B : Step T Y Z)
    (U : S → Prop) (V : T → Prop) (x : X) (z : Z) (s' : S) (t' : T) :
    push (product A B) (fun p => U p.1 ∧ V p.2) x z (s',t') ↔
      ∃ y, push A U x y s' ∧ push B V y z t' := by
  constructor
  · rintro ⟨⟨s,t⟩,⟨hu,hv⟩,y,ha,hb⟩
    exact ⟨y,⟨s,hu,ha⟩,⟨t,hv,hb⟩⟩
  · rintro ⟨y,⟨s,hu,ha⟩,⟨t,hv,hb⟩⟩
    exact ⟨(s,t),⟨hu,hv⟩,y,ha,hb⟩
#print axioms associative
#print axioms synchronize
#print axioms project
#print axioms product_exact
#print axioms push_mono
#print axioms fiber_product_push
end R5TrailLanguageProduct
