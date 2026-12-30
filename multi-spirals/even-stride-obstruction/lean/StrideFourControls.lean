import StrideFour
open OddLayer
namespace StrideFour.Controls
open StrideFour

def eraseOne (b : Bool) : List Bool → Option (List Bool)
  | [] => none
  | c::t => if b=c then some t else (eraseOne b t).map (c::·)

theorem eraseOne_sound (b : Bool) (u v : List Bool)
    (h : eraseOne b u = some v) :
    ReadPermutation u (b::v) := by
  induction u generalizing v with
  | nil => simp [eraseOne] at h
  | cons c t ih =>
    by_cases hc : b=c
    · subst c
      simp [eraseOne] at h
      subst v
      -- reflexivity of the unchanged list
      have refl : ∀ w : List Bool, ReadPermutation w w := by
        intro w; induction w with
        | nil => exact ReadPermutation.nil
        | cons x _ hi => exact ReadPermutation.cons x hi
      exact refl _
    · simp [eraseOne, hc] at h
      cases he : eraseOne b t with
      | none => simp [he] at h
      | some t' =>
        simp [he] at h
        subst v
        exact ReadPermutation.trans (ReadPermutation.cons c (ih t' he))
          (ReadPermutation.swap c b t')

def permCheck (u : List Bool) : List Bool → Bool
  | [] => u == []
  | b::t => match eraseOne b u with
    | none => false
    | some v => permCheck v t

theorem permCheck_sound (u v : List Bool) (h : permCheck u v = true) :
    ReadPermutation u v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => exact ReadPermutation.nil
    | cons c t => simp [permCheck] at h
  | cons b t ih =>
    cases he : eraseOne b u with
    | none => simp [permCheck,he] at h
    | some v =>
      have hh : permCheck v t = true := by simpa [permCheck,he] using h
      exact ReadPermutation.trans (eraseOne_sound b u v he)
        (ReadPermutation.cons b (ih v hh))


def V : List Bool := ("RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR").toList.map (fun c => c=='R')

/-- Three widely separated V walls, each independently legal. This
is an exact counterexample to an unqualified odd-stride-four strip ban,
NOT a primitive triple spiral or a single-ant finite-seed realization. -/
def threeV : List Wall4 :=
  [⟨⟨0,0,.N⟩,V⟩,⟨⟨0,10,.N⟩,V⟩,⟨⟨0,20,.N⟩,V⟩]

def sampleRays (i : Nat) : List Bool :=
  if i=4 ∨ i=7 then [true,false,true,false,true,false,true,false,true,false]
  else if i=5 ∨ i=6 then
    [true,false,true,false,true,false,true,false,true,false,true,false,true,false]
  else [true,false,true,false,true,false,true,false,true,false,true,false]

theorem threeV_walls : ∀ l ∈ threeV, ValidWall4 l := by
  intro l h
  simp [threeV] at h
  rcases h with h|h|h <;> subst l <;>
    unfold ValidWall4 physical <;> decide

theorem threeV_legal : LegalStrip4 threeV sampleRays := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  constructor
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [sampleRays,Alternates]
  · apply permCheck_sound
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem threeV_clean : profile8 threeV = [0,0,0,0,0,0,0,0] := by decide

#print axioms threeV_walls
#print axioms threeV_legal
#print axioms threeV_clean
end StrideFour.Controls
