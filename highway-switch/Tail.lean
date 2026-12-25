import Cut
namespace ConvergenceBridge
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def radius (j : Nat) : Int := 31+4*(j:Int)

def remainderEvents : List Ev := ev (w7.drop 204) 29 (-32) 0 (-1)

theorem remainder_bound : remainderEvents.all (outB 32 4 (-4)) = true := by decide +kernel
theorem remainder_fin : fin (w7.drop 204) 29 (-32) 0 (-1) = (37,-29,1,0) := by decide +kernel
theorem final_bound : segBoundB 33 g15 = true := by decide +kernel
theorem final_chain : chain [g15] 37 (-29) 1 0 4 (-4) (37,1,1,0,4,0) = true := by decide +kernel

theorem cut_tail_events (j : Nat) :
    evS (cutTail j) (cutState j) =
    remainderEvents.map (sh ((j:Int)*4) ((j:Int)*(-4))) ++ segE j g15 := by
  have hp := cut_pose j
  simp only [pose,Prod.mk.injEq] at hp
  simp only [evS,cutTail,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,ev_append]
  rw [ev_shift,fin_shift,remainder_fin]
  have h := (chain_spec j 37 1 1 0 4 0 [g15] 37 (-29) 1 0 4 (-4) final_chain).1
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
  congr 1

theorem cut_tail_far (j : Nat) : ReadsIn (Far (radius j)) (cutTail j) (cutState j) := by
  intro e he
  rw [cut_tail_events,List.mem_append] at he
  have hb : Bound (32+4*(j:Int)) e := by
    rcases he with he|he
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.1 he
      exact out_sound _ _ _ _ _ (List.all_eq_true.1 remainder_bound _ hf)
    · have h := segBound_sound 33 g15 j final_bound e he
      unfold Bound at h ⊢
      rcases h with h|h|h|h <;> omega
  unfold Bound at hb
  unfold Far radius
  rcases hb with h|h|h|h <;> omega

theorem cut_future_far (j : Nat) :
    ∀ n, Far (radius j) (run n (cutState j)).x (run n (cutState j)).y := by
  intro n
  by_cases hn : n < (cutTail j).length
  · exact cut_tail_far j _ (foll_read_mem _ _ (cut_foll j).2 n hn)
  · have hn' : n=(cutTail j).length+(n-(cutTail j).length) := by omega
    rw [hn',run_add,cut_end]
    have h := future_in_laps (Far (27+4*((j+1:Nat):Int))) (j+1) (lap_far (j+1))
    have hr : radius j = 27+4*((j+1:Nat):Int) := by unfold radius; omega
    rw [hr]
    exact h _

theorem cut_nonperiodic (j : Nat) : ¬ EventuallyPeriodic (cutState j) := by
  unfold cutState Z
  rw [← run_add]
  exact original_suffix_nonperiodic _

theorem south_exit (j : Nat) (t : State)
    (hs : SameOn (Far (radius j)) (cutState j) t) : ¬ EventuallyPeriodic t := by
  have ht := same_turns _ _ _ hs (cut_future_far j)
  rintro ⟨P,hP,N,hN⟩
  apply cut_nonperiodic j
  exact ⟨P,hP,N,fun n hn => by rw [ht (n+P),ht n]; exact hN n hn⟩

end ConvergenceBridge
