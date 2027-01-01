import Lean
namespace R5FiniteLookback
-- Progress is measured in half-columns.  A block consists of at most z
-- zero-progress arrows, then one positive arrow.  The last block can
-- contain only zeros. This models any acyclic zero-progress graph with
-- z+1 objects.
inductive Run (z : Nat) : Nat → Nat → Prop where
 | tail (k : Nat) (hk : k <= z) : Run z k 0
 | block (k d n m : Nat) (hk : k <= z) (hd : 1 <= d) :
   Run z n m → Run z (k+1+n) (d+m)
theorem length_bound {z n m : Nat} (h : Run z n m) :
 n <= (z+1)*m+z := by
 induction h with
 | tail k hk => simp; exact hk
 | block k d n m hk hd h ih =>
   have ht : z+1 <= (z+1)*d := by
     calc
       z+1 = (z+1)*1 := by simp
       _ <= (z+1)*d := Nat.mul_le_mul_left (z+1) hd
   rw [Nat.mul_add]
   omega
-- At a cut, each retained event has u <= current+4 and its arrow's
-- virtual exit satisfies exit-3 <= u.  The suffix therefore has total
-- virtual progress at most 7; even progress means at most 3 half-units.
theorem suffix_half_progress (curr exit read : Int) (m : Nat)
 (h1 : read <= curr+4) (h2 : exit-3 <= read)
 (h3 : exit-curr=2*(m:Int)) : m <= 3 := by omega
theorem two_object_lookback {n m : Nat} (h : Run 1 n m) (hm : m<=3) :
 n+1<=8 := by have h0:=length_bound h; omega
theorem thirtytwo_object_lookback {n m : Nat} (h : Run 31 n m) (hm : m<=3) :
 n+1<=128 := by have h0:=length_bound h; omega
theorem safe32_half_progress (curr exit read : Int) (m : Nat)
 (h1 : read <= curr+8) (h2 : exit-5 <= read)
 (h3 : exit-curr=2*(m:Int)) : m <= 6 := by omega
theorem safe32_lookback {n m : Nat} (h : Run 31 n m) (hm : m<=6) :
 n+1<=224 := by have h0:=length_bound h; omega
#print axioms safe32_lookback
#print axioms length_bound
#print axioms suffix_half_progress
#print axioms two_object_lookback
#print axioms thirtytwo_object_lookback
end R5FiniteLookback
