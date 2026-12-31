import BitReplay
import FoldMasks
namespace LangtonAnt
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def packedRow (M j:Nat) : Nat :=
  if j<256 then 0 else ((M >>> (256*(j-256))) &&& mask 256) <<<128
def packedRowsCheck (M:Nat) (R:Rows 9) : Bool :=
  rowAll (fun j=>packedRow M j == R.get j)
theorem packedRow_bit (M j k : Nat) :
  (packedRow M j).testBit k =
    (decide (256≤j) && decide (128≤k) &&
     decide (k-128<256) && M.testBit (256*(j-256)+(k-128))) := by
  by_cases hj:j<256
  · rw [packedRow,if_pos hj]
    have h:¬256≤j := by omega
    simp [h]
  · rw [packedRow,if_neg hj,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight]
    unfold mask
    rw [Nat.testBit_two_pow_sub_one]
    have h:256≤j := by omega
    simp only [h,decide_true,Bool.true_and]
    cases decide (128≤k) <;> cases decide (k-128<256) <;> cases M.testBit (256*(j-256)+(k-128)) <;> decide

theorem packedRows_ok (M:Nat) (R:Rows 9) (h:packedRowsCheck M R=true) :
  bitGrid M=rowGrid R := by
  funext x y
  by_cases hr:insideR x y
  · have hj:iy y<512 := by unfold iy; unfold insideR at hr; omega
    have heq:packedRow M (iy y)=R.get (iy y) := beq_iff_eq.mp (rowAll_ok _ h (iy y) hj)
    simp only [rowGrid,hr,decide_true,Bool.true_and,←heq,packedRow_bit]
    by_cases hb:inside x y
    · have hy:256≤iy y := by unfold iy; unfold inside at hb; omega
      have hx:128≤ix x := by unfold ix; unfold inside at hb; omega
      have hix:ix x-128=(x+128).toNat := by unfold ix; unfold inside at hb; omega
      have hiy:iy y-256=(y+128).toNat := by unfold iy; unfold inside at hb; omega
      have hx' : (x+128).toNat<256 := by unfold inside at hb; omega
      simp only [hy,hx,hx',decide_true,Bool.true_and,hix,hiy,bitGrid,hb,index]
      rw [Nat.add_comm]
    · have hn : ¬(256≤iy y ∧ 128≤ix x ∧ ix x-128<256) := by
        unfold ix iy inside at *
        omega
      simp only [bitGrid,hb,decide_false,Bool.false_and]
      by_cases h1:256≤iy y
      · by_cases h2:128≤ix x
        · have h3:¬ix x-128<256 := fun e=>hn ⟨h1,h2,e⟩
          simp [h1,h2,h3]
        · simp [h1,h2]
      · simp [h1]
  · have hn:¬inside x y := by unfold inside insideR at *; omega
    simp [rowGrid,bitGrid,hr,hn]
#print axioms packedRows_ok
end LangtonAnt
