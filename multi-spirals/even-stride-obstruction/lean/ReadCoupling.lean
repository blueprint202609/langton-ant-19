import OddLayer
namespace ReadCoupling
open OddLayer

abbrev Read := Nat × Bool

def colors : List Read → List Bool := List.map Prod.snd

def selected (cut : Nat → Bool) : List Read → List Bool
  | [] => []
  | (i,b)::t => if cut i then b::selected cut t else selected cut t

def edges : List Read → List (Nat×Nat)
  | a::b::t => (a.1,b.1)::edges t
  | _ => []

def coherent (cut : Nat→Bool) (es : List Read) : Prop :=
  ∀ ij ∈ edges es, cut ij.1=cut ij.2

/-- Both complementary subsequences are legal exactly when no chronological
white/black read pair is split. The result does not use the stride, number
of layers, geometry, word length, or the individual net charges. -/
theorem split_iff_coherent (cut : Nat→Bool) (es : List Read)
    (h : Alternates true (colors es)) :
    (Alternates true (selected cut es) ∧
      Alternates true (selected (fun i => !cut i) es)) ↔ coherent cut es := by
  cases es with
  | nil => simp [selected,coherent,edges,Alternates]
  | cons a t =>
    rcases a with ⟨a,x⟩
    cases t with
    | nil =>
      have hx : x=true := by simpa [colors,Alternates] using h
      subst x
      cases ha : cut a <;> simp [selected,ha,coherent,edges,Alternates]
    | cons b t =>
      rcases b with ⟨b,y⟩
      have hh : x=true ∧ y=false ∧ Alternates true (colors t) := by
        simpa [colors,Alternates] using h
      rcases hh with ⟨hx,hy,ht⟩
      subst x
      subst y
      have ih := split_iff_coherent cut t ht
      cases ha : cut a <;> cases hb : cut b <;>
        simp [selected,ha,hb,coherent,edges,Alternates] at *
      · exact ih
      · exact ih
termination_by es.length

def legalSplit (cut : Nat→Bool) (rays : List (List Read)) : Prop :=
  ∀ es∈rays, Alternates true (selected cut es) ∧
              Alternates true (selected (fun i => !cut i) es)

def allCoherent (cut : Nat→Bool) (rays : List (List Read)) : Prop :=
  ∀ es∈rays, coherent cut es

theorem all_split_iff (rays : List (List Read))
    (h : ∀ es∈rays, Alternates true (colors es)) (cut : Nat→Bool) :
    legalSplit cut rays ↔ allCoherent cut rays := by
  constructor
  · intro hs es he
    exact (split_iff_coherent cut es (h es he)).mp (hs es he)
  · intro hs es he
    exact (split_iff_coherent cut es (h es he)).mpr (hs es he)

/-- A nontrivial cut separates two names belonging to the layer set. -/
def nontrivial (layers : List Nat) (cut : Nat→Bool) : Prop :=
  ∃ i∈layers, ∃ j∈layers, cut i≠cut j

def primitive (layers : List Nat) (rays : List (List Read)) : Prop :=
  ∀ cut, nontrivial layers cut → ¬ legalSplit cut rays

/-- Cut formulation of connectivity for the chronological coupling graph. -/
def connected (layers : List Nat) (rays : List (List Read)) : Prop :=
  ∀ cut, nontrivial layers cut → ¬ allCoherent cut rays

theorem primitive_iff_connected (layers : List Nat) (rays : List (List Read))
    (h : ∀ es∈rays, Alternates true (colors es)) :
    primitive layers rays ↔ connected layers rays := by
  constructor
  · intro hp cut hn hc
    exact hp cut hn ((all_split_iff rays h cut).mpr hc)
  · intro hc cut hn hp
    exact hc cut hn ((all_split_iff rays h cut).mp hp)

#print axioms split_iff_coherent
#print axioms primitive_iff_connected
end ReadCoupling
