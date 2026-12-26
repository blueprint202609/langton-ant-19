import Spiral
/-! South-west exit, part 2: the cut of the 12-cell walk, just after it leaves the square
of radius `28+4j` for the last time (double lap `j`, segment 12, after 82 turns of `w10`). -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- segment 12 with its connecting word stopped after 82 turns -/
def gCut : Seg := ⟨5, w10.take 82, -36, -1, -1, 0, -4, 0⟩
def pre : List Seg := segs.take 12 ++ [gCut]
def post : List Seg := segs.drop 13

def cutPre (j : Nat) : List Bool := pre.flatMap (segW j)
def cutPost (j : Nat) : List Bool := w10.drop 82 ++ post.flatMap (segW j)
def cutState (j : Nat) : State := run (cutPre j).length (Z j)
def radius (j : Nat) : Int := 28+4*(j:Int)

theorem segs_split : segs = segs.take 12 ++ (⟨5, w10, -36, -1, -1, 0, -4, 0⟩ :: post) := by rfl

theorem lap_cut (j : Nat) : lapW j = cutPre j ++ cutPost j := by
  rw [lapW, segs_split]
  simp only [cutPre, cutPost, pre, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, segW, gCut]
  rw [← List.append_assoc (w10.take 82) (w10.drop 82), List.take_append_drop]

theorem cut_foll (j : Nat) : foll (cutPre j) (Z j) ∧ foll (cutPost j) (cutState j) := by
  apply foll_split
  rw [← lap_cut]
  exact (inv j).fol

theorem cut_end (j : Nat) : run (cutPost j).length (cutState j) = Z (j+1) := by
  rw [Z_succ, lap_cut, List.length_append, run_add, cutState]

theorem pre_chain : chain pre 33 4 1 0 4 0 (-29,-28,-1,0,-4,-4) = true := by decide +kernel
theorem post_chain : chain post (-27) (-35) 0 (-1) (-4) (-4) (37,4,1,0,4,0) = true := by
  decide +kernel

theorem pre_events (j : Nat) :
    evS (cutPre j) (Z j) = pre.flatMap (segE j) ∧
    finS (cutPre j) (Z j) = (-29+(j:Int)*(-4),-28+(j:Int)*(-4),-1,0) := by
  obtain ⟨hx,hy,hdx,hdy⟩ := (inv j).pos
  have h := chain_spec j (-29) (-28) (-1) 0 (-4) (-4) pre 33 4 1 0 4 0 pre_chain
  simp only [evS, finS, hx, hy, hdx, hdy, cutPre]
  exact h

theorem cut_pose (j : Nat) : pose (cutState j) = (-radius j-1,-radius j,-1,0) := by
  have h := (good_of_foll _ _ (cut_foll j).1).2.trans (pre_events j).2
  change pose (cutState j) = _ at h
  rw [h]; unfold radius
  simp only [Prod.mk.injEq, and_true]
  constructor <;> omega

def remEvents : List Ev := ev (w10.drop 82) (-29) (-28) (-1) 0
theorem rem_fin : fin (w10.drop 82) (-29) (-28) (-1) 0 = (-27,-35,0,-1) := by decide +kernel
theorem rem_bound : remEvents.all (outB 29 (-4) (-4)) = true := by decide +kernel
theorem post_bound : post.all (segBoundB 29) = true := by decide +kernel

theorem post_events (j : Nat) :
    evS (cutPost j) (cutState j) =
      remEvents.map (sh ((j:Int)*(-4)) ((j:Int)*(-4))) ++ post.flatMap (segE j) := by
  have hp : pose (cutState j) = (-29+(j:Int)*(-4),-28+(j:Int)*(-4),-1,0) :=
    (good_of_foll _ _ (cut_foll j).1).2.trans (pre_events j).2
  simp only [pose, Prod.mk.injEq] at hp
  simp only [evS, cutPost, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, ev_append]
  rw [ev_shift, fin_shift, rem_fin]
  congr 1
  exact (chain_spec j 37 4 1 0 4 0 post (-27) (-35) 0 (-1) (-4) (-4) post_chain).1

theorem cut_post_far (j : Nat) : ReadsIn (Far (radius j)) (cutPost j) (cutState j) := by
  intro e he
  rw [post_events, List.mem_append] at he
  have hb : Bound (29+4*(j:Int)) e := by
    rcases he with he|he
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.1 he
      exact out_sound _ _ _ _ _ (List.all_eq_true.1 rem_bound _ hf)
    · obtain ⟨g,hg,hge⟩ := List.mem_flatMap.1 he
      exact segBound_sound 29 g j (List.all_eq_true.1 post_bound _ hg) e hge
  unfold Bound at hb
  unfold Far radius
  rcases hb with h|h|h|h <;> omega

/-- After the cut the 12-cell walk never reads a cell of the square again. -/
theorem cut_future_far (j : Nat) :
    ∀ n, Far (radius j) (run n (cutState j)).x (run n (cutState j)).y := by
  intro n
  by_cases hn : n < (cutPost j).length
  · exact cut_post_far j _ (foll_read_mem _ _ (cut_foll j).2 n hn)
  · have hn' : n=(cutPost j).length+(n-(cutPost j).length) := by omega
    rw [hn', run_add, cut_end]
    exact future_in_laps (Far (radius j)) (j+1) (fun k hk => lap_far j k hk) _

theorem cut_nonperiodic (j : Nat) : ¬ EventuallyPeriodic (cutState j) := by
  unfold cutState Z
  rw [← run_add]
  exact original_suffix_nonperiodic _

theorem spiral_exit (j : Nat) (t : State)
    (hs : SameOn (Far (radius j)) (cutState j) t) : ¬ EventuallyPeriodic t := by
  have ht := same_turns _ _ _ hs (cut_future_far j)
  rintro ⟨P,hP,N,hN⟩
  exact cut_nonperiodic j ⟨P,hP,N,fun n hn => by rw [ht (n+P),ht n]; exact hN n hn⟩

end Switch12
