import Spiral
namespace ConvergenceBridge
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def g14 : Seg := ⟨3,w7,3,-38,0,-1,0,-4⟩
def g15 : Seg := ⟨6,w1,37,-29,1,0,4,-4⟩
def early : List Seg := segs.take 14

theorem segs_split : segs = early ++ [g14,g15] := by rfl

def firstW (j : Nat) := early.flatMap (segW j)
def repW (j : Nat) := reps (3+j)
def cutPrefix (j : Nat) := (firstW j ++ repW j) ++ w7.take 204
def cutTail (j : Nat) := w7.drop 204 ++ segW j g15
def cutState (j : Nat) := run (cutPrefix j).length (Z j)

theorem lap_cut (j : Nat) : lapW j = cutPrefix j ++ cutTail j := by
  simp only [lapW,segs_split,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,segW,firstW,repW,cutPrefix,cutTail,g14]
  simp only [List.append_assoc]
  rw [← List.append_assoc (w7.take 204) (w7.drop 204),List.take_append_drop]

theorem cut_foll (j : Nat) : foll (cutPrefix j) (Z j) ∧ foll (cutTail j) (cutState j) := by
  apply foll_split
  rw [← lap_cut]
  exact (inv j).fol

theorem cut_end (j : Nat) : run (cutTail j).length (cutState j) = Z (j+1) := by
  rw [Z_succ,lap_cut,List.length_append,run_add,cutState]

theorem early_chain : chain early 33 1 1 0 4 0 (3,-38,0,-1,0,-4) = true := by decide +kernel

theorem early_fin (j : Nat) :
    finS (firstW j) (Z j) = (3,-38 + (j:Int)*(-4),0,-1) := by
  have hp := (inv j).pos
  obtain ⟨hx,hy,hdx,hdy⟩ := hp
  simp only [finS,hx,hy,hdx,hdy,firstW]
  simpa using (chain_spec j 3 (-38) 0 (-1) 0 (-4) early 33 1 1 0 4 0 early_chain).2

theorem first_follow (j : Nat) : foll (firstW j) (Z j) := by
  exact ((foll_split _ _ _ (foll_split _ _ _ (cut_foll j).1).1).1)

theorem early_pose (j : Nat) :
    pose (run (firstW j).length (Z j)) = (3,-38+(j:Int)*(-4),0,-1) := by
  exact (good_of_foll _ _ (first_follow j)).2.trans (early_fin j)

theorem rep_fin_south : ∀ x y : Int, fin V x y 0 (-1) = (x+4,y,0,-1) := by
  intro x y
  have h : fin V 0 0 0 (-1) = (4,0,0,-1) := by decide +kernel
  have h' := fin_shift V 0 0 0 (-1) x y
  rw [h] at h'
  simpa [Int.add_comm] using h'

theorem rep_fin_at (j : Nat) : fin (repW j) 3 (-38+(j:Int)*(-4)) 0 (-1) =
    (15+(j:Int)*4,-38+(j:Int)*(-4),0,-1) := by
  have h := (reps_ev 4 0 0 (-1) (by intro x y; simpa using rep_fin_south x y) (3+j) 3 (-38+(j:Int)*(-4))).2
  simp only [repW] 
  rw [h]
  simp
  omega

theorem before_connector_pose (j : Nat) :
    pose (run (firstW j ++ repW j).length (Z j)) =
    (15+(j:Int)*4,-38+(j:Int)*(-4),0,-1) := by
  have hf := (foll_split _ _ _ (foll_split _ _ _ (cut_foll j).1).1).2
  have hp := early_pose j
  rw [List.length_append,run_add]
  have he := (good_of_foll _ _ hf).2
  change pose _ = finS (repW j) (run (firstW j).length (Z j)) at he
  rw [he]
  simp only [pose,Prod.mk.injEq] at hp
  simp only [finS,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]
  exact rep_fin_at j

theorem partial_fin0 : fin (w7.take 204) 15 (-38) 0 (-1) = (29,-32,0,-1) := by decide +kernel

theorem cut_pose (j : Nat) : pose (cutState j) = (29+(j:Int)*4,-32+(j:Int)*(-4),0,-1) := by
  have hf := (foll_split _ _ _ (cut_foll j).1).2
  have he := (good_of_foll _ _ hf).2
  have hp := before_connector_pose j
  unfold cutState cutPrefix
  rw [List.length_append,run_add]
  change pose _ = finS (w7.take 204) (run (firstW j ++ repW j).length (Z j)) at he
  rw [he]
  simp only [pose,Prod.mk.injEq] at hp
  simp only [finS,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]
  have h := fin_shift (w7.take 204) 15 (-38) 0 (-1) ((j:Int)*4) ((j:Int)*(-4))
  rw [partial_fin0] at h
  exact h

end ConvergenceBridge
