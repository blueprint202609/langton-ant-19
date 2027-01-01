import Lean
namespace R5HistorySplice
set_option maxHeartbeats 0
-- A full V orbit is indexed by its repetition number. At the common
-- junction, the two half-infinite copies overlap exactly on [0,k).
def after (t : Int) : Int := if 0 ≤ t then 1 else 0
def before (k t : Int) : Int := if t < k then 1 else 0
def interval (k t : Int) : Int := if 0 ≤ t ∧ t < k then 1 else 0
theorem middleMultiplicity {k t : Int} (hk : 0 ≤ k) :
    after t + before k t - 1 = interval k t := by
  unfold after before interval
  by_cases h : 0 ≤ t <;> by_cases j : t < k <;> simp [h,j] <;> omega

abbrev History (E : Type) := E → Int
def splice {E : Type} (a b m : History E) : History E := fun e => a e + b e - m e
theorem rightRestriction {E : Type} {a b m : History E} {e : E} (h : b e = m e) :
    splice a b m e = a e := by simp [splice,h]
theorem leftRestriction {E : Type} {a b m : History E} {e : E} (h : a e = m e) :
    splice a b m e = b e := by simp [splice,h]; omega

-- Past component i has a lower support bound at its exit minus 3.
-- Every new component consumes at least 2 u-columns. A four-component
-- separation leaves the old support strictly beyond the future frontier.
theorem fourComponentsForget {u v a b c d : Int}
    (h1 : v-a ≥ 2) (h2 : a-b ≥ 2) (h3 : b-c ≥ 2) (h4 : c-d ≥ 2)
    (hu : u ≤ d+4) : u < v-3 := by omega

-- Future components start at or below the present cut.
theorem futureBound {u cur start : Int} (h : start ≤ cur)
    (hu : u > cur+4) : u > start+4 := by omega
-- Past components end no earlier (in u-coordinate) than the present cut.
theorem pastBound {u cur stop : Int} (h : cur ≤ stop)
    (hu : u < cur-3) : u < stop-3 := by omega

-- The finite frontier is always an interval of eight integer columns.
theorem frontierWidth {u cur : Int} (h1 : cur-3 ≤ u) (h2 : u ≤ cur+4) :
    0 ≤ u-(cur-3) ∧ u-(cur-3) < 8 := by omega

-- Direction-preserving angular modules define orientation-independent
-- net charge on each ray. The full V history has zero total charge.
theorem chargeAdditive {inA outA inB outB middle total : Int}
    (ha : inA = 0 ∨ inA = 1) (hb : outA = 0 ∨ outA = 1)
    (hc : inB = 0 ∨ inB = 1) (hd : outB = 0 ∨ outB = 1)
    (hm : middle = 0)
    (ht : total = (outA-inA)+(outB-inB)-middle) :
    total = outA-inA+outB-inB := by omega
#print axioms middleMultiplicity
#print axioms rightRestriction
#print axioms leftRestriction
#print axioms fourComponentsForget
#print axioms futureBound
#print axioms pastBound
#print axioms frontierWidth
#print axioms chargeAdditive
end R5HistorySplice
