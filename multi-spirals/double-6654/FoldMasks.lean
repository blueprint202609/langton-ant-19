import RowReplay
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

-- Compact bit masks for rows of the 512 × 512 finite certificate window.
def mask (n : Nat) : Nat := 2^n-1
def hPre (b : Nat) : Nat :=
  ((b >>> 4) &&& mask 251) |||
  (b &&& (mask 255 ^^^ mask 251)) |||
  ((b <<< 4) &&& (mask 512 ^^^ mask 255))
def yFold (j : Nat) : Nat := if j < 184 then j+4 else if 188 ≤ j then j-4 else j
def preRow (m : Rows 9) (j : Nat) : Nat := hPre (m.get (yFold j))
def certBand : Band := ⟨-5,-1,-200,-196⟩

theorem hPre_bit (b i : Nat) (hi : i < 512) :
    (hPre b).testBit i = b.testBit (if i < 251 then i+4 else if 255 ≤ i then i-4 else i) := by
  simp only [hPre,mask,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases hl : i<251
  · have h255 : i<255 := by omega
    have hh : ¬ 255≤i := by omega
    simp [hl,h255,hi,hh,Nat.add_comm]
  · by_cases hh : 255≤i
    · have h255 : ¬ i<255 := by omega
      have h4 : 4≤i := by omega
      simp [hl,hh,h255,h4,hi]
    · have h255 : i<255 := by omega
      simp [hl,hh,h255,hi]

theorem fold_insideR {x y : Int} (h : insideR x y) :
    insideR (fold certBand (x,y)).1 (fold certBand (x,y)).2 := by
  change -256 ≤ fold1 (-5) (-1) x ∧ fold1 (-5) (-1) x < 256 ∧ -384 ≤ fold1 (-200) (-196) y ∧ fold1 (-200) (-196) y < 128
  unfold insideR at h
  unfold fold1
  by_cases ax : x < -5 <;> by_cases bx : -1 ≤ x <;>
    by_cases ay : y < -200 <;> by_cases by' : -196 ≤ y <;>
      simp [ax,bx,ay,by'] <;> omega

theorem preRow_bit (m : Rows 9) (x y : Int) (h : insideR x y) :
    (preRow m (iy y)).testBit (ix x) =
        rowGrid m (fold certBand (x,y)).1 (fold certBand (x,y)).2 := by
  have hi : ix x < 512 := by unfold insideR at h; unfold ix; omega
  rw [preRow,hPre_bit _ _ hi]
  have hf := fold_insideR h
  simp only [rowGrid,hf,decide_true,Bool.true_and]
  have hx : ix (fold certBand (x,y)).1 =
      (if ix x < 251 then ix x + 4 else if 255 ≤ ix x then ix x-4 else ix x) := by
    change ix (fold1 (-5) (-1) x) = _
    unfold insideR at h
    have h1 : (ix x < 251) ↔ x < -5 := by unfold ix; omega
    have h2 : (255 ≤ ix x) ↔ -1 ≤ x := by unfold ix; omega
    simp only [h1,h2]
    unfold fold1 ix
    by_cases a:x < -5 <;> by_cases b:-1 ≤ x <;> simp [a,b] <;> omega
  have hy : iy (fold certBand (x,y)).2 = yFold (iy y) := by
    change iy (fold1 (-200) (-196) y) = _
    unfold insideR at h
    have h1 : (iy y < 184) ↔ y < -200 := by unfold iy; omega
    have h2 : (188 ≤ iy y) ↔ -196 ≤ y := by unfold iy; omega
    unfold yFold
    simp only [h1,h2]
    unfold fold1 iy
    by_cases a:y < -200 <;> by_cases b:-196 ≤ y <;> simp [a,b] <;> omega

  rw [hx,hy]

def rowAll (q : Nat → Bool) : Bool := (List.range 512).all q
theorem rowAll_ok (q : Nat → Bool) (h : rowAll q = true) (i : Nat) (hi : i < 512) : q i = true := by
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

-- E is the finite union of points reached after folding any difference point,
-- and closed under subsequent folds. Each condition is checked for 512 rows.
def certMasks (B0 B1 V E : Rows 9) : Bool := rowAll fun j =>
  let a := B0.get j
  let d := B1.get j ^^^ preRow B0 j
  let e := E.get j
  let preE := preRow E j
  -- B0 has margin four on the sides of the finite box.
  (if j<4 ∨ 508≤j then a==0 else (a &&& (mask 508 ^^^ mask 4))==a) &&
  ((d &&& preE)==d) &&
  ((e &&& preE)==e) &&
  ((e &&& V.get j)==0)

theorem mask_subset {a b i : Nat} (h : a &&& b = a) (hi : a.testBit i = true) :
    b.testBit i = true := by
  have h1 := congrArg (fun k : Nat => k.testBit i) h
  rw [Nat.testBit_and,hi,Bool.true_and] at h1
  exact h1

theorem mask_disjoint {a b i : Nat} (h : a &&& b = 0) (hi : a.testBit i = true) :
    b.testBit i = false := by
  have h1 := congrArg (fun k : Nat => k.testBit i) h
  rw [Nat.testBit_and,hi,Bool.true_and] at h1
  simpa using h1

theorem certRow {B0 B1 V E : Rows 9} (h : certMasks B0 B1 V E = true)
    (j : Nat) (hj : j < 512) :
    (if j<4 ∨ 508≤j then B0.get j=0 else (B0.get j &&& (mask 508 ^^^ mask 4))=B0.get j) ∧
    ((B1.get j ^^^ preRow B0 j) &&& preRow E j) = (B1.get j ^^^ preRow B0 j) ∧
    (E.get j &&& preRow E j)=E.get j ∧ (E.get j &&& V.get j)=0 := by
  have H := rowAll_ok _ h j hj
  simp only [certMasks, Bool.and_eq_true, beq_iff_eq] at H
  constructor
  · split <;> simp_all
  · exact ⟨H.1.1.2,H.1.2,H.2⟩

theorem cert_safe {B0 B1 V E : Rows 9} (h : certMasks B0 B1 V E = true) :
    (∀ z : Int × Int, rowGrid E z.1 z.2 = true → rowGrid E (fold certBand z).1 (fold certBand z).2 = true) ∧
    (∀ z : Int × Int, rowGrid E z.1 z.2 = true → rowGrid V z.1 z.2 = false) := by
  constructor
  · rintro ⟨x,y⟩ he
    simp only [rowGrid,Bool.and_eq_true,decide_eq_true_eq] at he
    have hi : insideR x y := he.1
    have hj : iy y < 512 := by unfold insideR at hi; unfold iy; omega
    have hr := (certRow h _ hj).2.2.1
    have he' : (E.get (iy y)).testBit (ix x) = true := he.2
    rw [← preRow_bit _ _ _ hi]
    exact mask_subset hr he'
  · rintro ⟨x,y⟩ he
    simp only [rowGrid,Bool.and_eq_true,decide_eq_true_eq] at he
    have hi : insideR x y := he.1
    have hj : iy y < 512 := by unfold insideR at hi; unfold iy; omega
    have hr := (certRow h _ hj).2.2.2
    have he' : (E.get (iy y)).testBit (ix x) = true := he.2
    simp [rowGrid,hi,mask_disjoint hr he']

theorem cert_diff_inside {B0 B1 V E : Rows 9} (h : certMasks B0 B1 V E = true) (x y : Int)
    (hi : insideR x y) (hne : rowGrid B1 x y ≠ rowGrid B0 (fold certBand (x,y)).1 (fold certBand (x,y)).2) :
    rowGrid E (fold certBand (x,y)).1 (fold certBand (x,y)).2 = true := by
  have hj : iy y < 512 := by unfold insideR at hi; unfold iy; omega
  have hr := (certRow h _ hj).2.1
  rw [← preRow_bit _ _ _ hi] at hne ⊢
  simp only [rowGrid,hi,decide_true,Bool.true_and] at hne
  apply mask_subset hr
  rw [Nat.testBit_xor]
  cases h1 : (B1.get (iy y)).testBit (ix x) <;>
    cases h2 : (preRow B0 (iy y)).testBit (ix x) <;> simp_all

theorem cert_margin {B0 B1 V E : Rows 9} (h : certMasks B0 B1 V E = true) (x y : Int)
    (hi : insideR x y)
    (hm : ix x < 4 ∨ 508 ≤ ix x ∨ iy y < 4 ∨ 508 ≤ iy y) :
    rowGrid B0 x y = false := by
  have hj : iy y < 512 := by unfold insideR at hi; unfold iy; omega
  have hx : ix x < 512 := by unfold insideR at hi; unfold ix; omega
  have hc := (certRow h _ hj).1
  by_cases he : iy y < 4 ∨ 508 ≤ iy y
  · rw [if_pos he] at hc
    simp [rowGrid,hi,hc]
  · rw [if_neg he] at hc
    have hxedge : ix x < 4 ∨ 508 ≤ ix x := by omega
    have ht := congrArg (fun b : Nat => b.testBit (ix x)) hc
    rw [Nat.testBit_and, Nat.testBit_xor] at ht
    simp only [mask,Nat.testBit_two_pow_sub_one] at ht
    rcases hxedge with hleft | hright
    · have h508 : ix x < 508 := by omega
      simp [hleft,h508] at ht
      simp [rowGrid,hi,← ht]
    · have hh : ¬ix x < 508 := by omega
      have hn : ¬ix x < 4 := by omega
      simp [hh,hn] at ht
      simp [rowGrid,hi,← ht]

theorem cert_outside {B0 B1 V E : Rows 9} (h : certMasks B0 B1 V E = true)
    (x y : Int) (hn : ¬insideR x y) :
    rowGrid B0 (fold certBand (x,y)).1 (fold certBand (x,y)).2 = false := by
  let p := fold certBand (x,y)
  by_cases hi : insideR p.1 p.2
  · apply cert_margin h _ _ hi
    have h' : -256 ≤ p.1 ∧ p.1 < 256 ∧ -384 ≤ p.2 ∧ p.2 < 128 := hi
    have hxx : p.1 = fold1 (-5) (-1) x := rfl
    have hyy : p.2 = fold1 (-200) (-196) y := rfl
    unfold insideR at hn
    unfold ix iy
    rw [hxx,hyy] at *
    unfold fold1 at *
    by_cases ax:x < -5 <;> by_cases bx:-1 ≤ x <;>
      by_cases ay:y < -200 <;> by_cases by':-196 ≤ y <;>
       simp [ax,bx,ay,by'] at * <;> omega
  · change ¬ insideR (fold certBand (x,y)).1 (fold certBand (x,y)).2 at hi
    simp [rowGrid,hi]

theorem cert_leftover {B0 B1 V E : Rows 9} (h : certMasks B0 B1 V E = true)
    (z : Int × Int) (k : Nat) (hv : rowGrid V (F certBand (k+1) z).1 (F certBand (k+1) z).2 = true) :
    rowGrid B1 z.1 z.2 = rowGrid B0 (fold certBand z).1 (fold certBand z).2 := by
  by_cases hn : rowGrid B1 z.1 z.2 = rowGrid B0 (fold certBand z).1 (fold certBand z).2
  · exact hn
  exfalso
  have hsafe := cert_safe h
  have hb : rowGrid E (fold certBand z).1 (fold certBand z).2 = true := by
    by_cases hi : insideR z.1 z.2
    · exact cert_diff_inside h _ _ hi hn
    · have he := cert_outside h z.1 z.2 hi
      change rowGrid B0 (fold certBand z).1 (fold certBand z).2 = false at he
      exact False.elim (hn (by rw [he]; simp [rowGrid,hi]))
  have loop : ∀ n (w : Int × Int), rowGrid E w.1 w.2 = true →
      rowGrid E (F certBand n w).1 (F certBand n w).2 = true := by
    intro n
    induction n with
    | zero => intro _ hw; exact hw
    | succ n ih => intro w hw; exact ih (fold certBand w) (hsafe.1 w hw)
  have he := loop k (fold certBand z) hb
  have hbad := hsafe.2 (F certBand k (fold certBand z)) he
  change rowGrid V (F certBand k (fold certBand z)).1 (F certBand k (fold certBand z)).2 = true at hv
  rw [hbad] at hv
  contradiction

#print axioms cert_safe
#print axioms cert_diff_inside
#print axioms cert_leftover
end LangtonAnt
