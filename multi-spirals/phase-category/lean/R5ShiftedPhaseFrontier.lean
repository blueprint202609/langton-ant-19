import Lean
namespace R5ShiftedPhaseFrontier
-- Two cuts of the 32-letter V period, virtual coordinate u-2m.
def virtualU (u : Int) (m : Bool) : Int := u - if m then 2 else 0
theorem A_zero (u : Int) : virtualU (u+2) true = virtualU u false := by simp [virtualU]
theorem B_four (u : Int) : virtualU (u-6) false = virtualU u true - 4 := by
 simp [virtualU]; omega
theorem same_mode (u d : Int) (m : Bool) :
 virtualU (u+d) m = virtualU u m+d := by cases m <;> simp [virtualU] <;> omega
-- Each core word is a closed interval of actual read u-coordinates,
-- with its support constrained by the virtual ports.
structure Arrow where
  inU : Int
  outU : Int
  monotone : outU <= inU
  reads : List Int
  support : ∀ x, x ∈ reads → outU-3 <= x ∧ x <= inU+4
-- A chain shares port coordinates. No restriction on number of arrows.
inductive Chain : Int → Int → List Int → Prop where
 | empty (u : Int) : Chain u u []
 | cons (a : Arrow) (v : Int) (R : List Int) :
   Chain a.outU v R → Chain a.inU v (a.reads ++ R)
theorem chain_monotone {u v : Int} {R : List Int} (h : Chain u v R) : v <= u := by
 induction h with
 | empty => omega
 | cons a v R h ih => exact Int.le_trans ih a.monotone
theorem chain_support {u v : Int} {R : List Int} (h : Chain u v R) :
  ∀ x, x ∈ R → v-3 <= x ∧ x <= u+4 := by
 induction h with
 | empty u => simp
 | cons a v R h ih =>
   intro x hx
   rw [List.mem_append] at hx
   have hm := chain_monotone h
   rcases hx with hx|hx
   · have hh := a.support x hx; omega
   · have hh := ih x hx
     have hd := a.monotone
     omega
-- All past reads at a cut lie above v-3; all future reads lie below v+4.
-- In particular, once a column has been retired it can never be revisited.
theorem past_below_empty {u v x : Int} {R : List Int} (h : Chain u v R)
    (hx : x < v-3) : x ∉ R := by
 intro hr; have hs := chain_support h x hr; omega
theorem future_above_empty {u v x : Int} {R : List Int} (h : Chain u v R)
    (hx : x > u+4) : x ∉ R := by
 intro hr; have hs := chain_support h x hr; omega
-- A genuine inverse-mode entry can be zero-progress but leaves mode0.
-- Every other arrow strictly decreases u. There is no zero-progress cycle.
inductive ModeStep : Bool → Bool → Int → Prop where
 | enter : ModeStep false true 0
 | forward (d : Int) (h : d < 0) : ModeStep false false d
 | backward (d : Int) (h : d < 0) : ModeStep true true d
 | exit : ModeStep true false (-4)
theorem zero_only_enter {m n : Bool} {d : Int} (h : ModeStep m n d) (hd : d=0) :
    m=false ∧ n=true := by cases h <;> simp_all <;> omega
theorem consecutive_zero_impossible {m n p : Bool}
    (h : ModeStep m n 0) (g : ModeStep n p 0) : False := by
 have h0:=zero_only_enter h rfl
 have g0:=zero_only_enter g rfl
 simp_all
#print axioms A_zero
#print axioms B_four
#print axioms chain_support
#print axioms past_below_empty
#print axioms future_above_empty
#print axioms consecutive_zero_impossible
end R5ShiftedPhaseFrontier
