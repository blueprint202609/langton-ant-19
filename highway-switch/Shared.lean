import NEEvents
namespace ConvergenceBridge
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem Z0_rel : Rel B8 8417 1 (Z 0) := by
  have h0 : Rel B0 7612 0 start :=
    ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells (by decide +kernel) a c,
      by decide, by decide, by decide, by decide, by decide⟩
  have h1 := hop h0 hop0
  have h2 := hop h1 hop1
  have h3 := hop h2 hop2
  have h4 := hop h3 hop3
  have h5 := hop h4 hop4
  have h6 := hop h5 hop5
  have h7 := hop h6 hop6
  have h8 := hop h7 hop7
  simp only [← run_add] at h8
  exact h8

theorem B8_ne : (List.range 21).all (fun i => (List.range 20).all (fun j =>
    !(bd B8 (43+(i:Int)) (44+(j:Int))))) = true := by decide +kernel

theorem Z0_ne_white (a c : Int) (ha : 43≤a) (hc : 44≤c) :
    (Z 0).black a c = false := by
  rw [Z0_rel.b]
  by_cases hX : a<64
  · by_cases hY : c<64
    · let i := (a-43).toNat
      let j := (c-44).toNat
      have hi : (i:Int)=a-43 := Int.toNat_of_nonneg (by omega)
      have hj : (j:Int)=c-44 := Int.toNat_of_nonneg (by omega)
      have h := List.all_eq_true.1 (List.all_eq_true.1 B8_ne i (List.mem_range.2 (by omega))) j (List.mem_range.2 (by omega))
      rw [hi,hj] at h
      have ea : 43+(a-43)=a := by omega
      have ec : 44+(c-44)=c := by omega
      rw [ea,ec] at h
      simpa using h
    · unfold bd; simp [hY]
  · unfold bd; simp [hX]

theorem Z_color (k : Nat) (a c : Int) :
    (Z (k+1)).black a c = par ((Z k).black a c) (vl (segs.flatMap (segE k)) a c) := by
  rw [Z_succ,← evZ k (inv k).pos]
  exact (good_of_foll _ _ (inv k).fol).1 a c |>.2

theorem no_read_x (k : Nat) (a c : Int) (ha : 38+4*(k:Int)<a) :
    vl (segs.flatMap (segE k)) a c = [] := by
  apply vl_empty_off
  intro e he hh
  obtain ⟨g,hg,hge⟩ := List.mem_flatMap.1 he
  have := seg_xmax g hg k e hge
  omega

theorem Z_white_early (n k : Nat) (hk : k≤2+n) (a c : Int)
    (ha : 43+4*(n:Int)≤a) (hc : 44+4*(n:Int)≤c) :
    (Z k).black a c = false := by
  induction k with
  | zero => exact Z0_ne_white a c (by omega) (by omega)
  | succ k ih =>
    rw [Z_color, no_read_x k a c (by omega),par]
    exact ih (by omega)

theorem Z_before_white (n : Nat) (a c : Int)
    (ha : 43+4*(n:Int)≤a) (hc : 44+4*(n:Int)≤c) :
    (Z (3+n)).black a c = false := by
  rw [show 3+n=(2+n)+1 by omega,Z_color,lap_ne_nil n a c ha hc,par]
  exact Z_white_early n (2+n) (by omega) _ _ ha hc

theorem vl_filter_ne (l : List Ev) (a c : Int) (ha : 43≤a) (hc : 44≤c) :
    vl l a c = vl (l.filter neB) a c := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x,y,b⟩ := e
    by_cases h : neB (x,y,b) = true
    · simp [List.filter_cons,h,vl_cons,ih]
    · have hneq : ¬ (x=a ∧ y=c) := by
        intro he
        apply h
        simp [neB,he.1,he.2,ha,hc]
      simp [List.filter_cons,h,vl_cons,hneq,ih]

def neSupport : List (Int × Int) :=
  neEvents.map (fun e => (e.1,e.2.1)) ++ cornerCells.map (fun p => (p.1+43,p.2+43))

theorem ne_support_check : neSupport.all (fun p =>
    par false (vl neEvents p.1 p.2) ==
    cornerState.black (p.1-43) (p.2-43)) = true := by decide +kernel

theorem ne_par (a c : Int) :
    par false (vl neEvents a c) = cornerState.black (a-43) (c-43) := by
  by_cases h : (a,c) ∈ neSupport
  · exact of_decide_eq_true (by simpa using List.all_eq_true.1 ne_support_check (a,c) h)
  · have h0 : vl neEvents a c = [] := by
      apply vl_empty_off
      intro e he hh
      apply h
      have hm := List.mem_map_of_mem (f := fun e : Ev => (e.1,e.2.1)) he
      have eq : (e.1,e.2.1)=(a,c) := by simp [hh.1,hh.2]
      rw [eq] at hm
      simp [neSupport,hm]
    have h1 : (a-43,c-43) ∉ cornerCells := by
      intro hm
      apply h
      have hm' := List.mem_map_of_mem (f := fun p : Int × Int => (p.1+43,p.2+43)) hm
      have eq : (a-43+43,c-43+43)=(a,c) := by congr <;> omega
      change (a-43+43,c-43+43) ∈ _ at hm'
      rw [eq] at hm'
      simp [neSupport,hm']
    simp [h0,par,cornerState,h1]

theorem Z_corner (n : Nat) (a c : Int)
    (ha : 43+4*(n:Int)≤a) (hc : 44+4*(n:Int)≤c) :
    (Z ((3+n)+1)).black a c =
      cornerState.black (a-(43+4*(n:Int))) (c-(43+4*(n:Int))) := by
  rw [Z_color,Z_before_white n a c ha hc,lap_ne_stable n a c ha hc]
  rw [vl_filter_ne _ _ _ (by omega) (by omega),neEvents_eq,ne_par]
  rw [show a-4*(n:Int)-43=a-(43+4*(n:Int)) by omega,show c-4*(n:Int)-43=c-(43+4*(n:Int)) by omega]

theorem remainder_y : remainderEvents.all (fun e => decide (e.2.1 < 32)) = true := by decide +kernel
theorem final_wNo3 : wNoB 3 g15 = true := by decide +kernel
theorem g15_mem : g15∈segs := by
  rw [segs_split]
  simp

theorem tail_ne_nil (n : Nat) (a c : Int)
    (ha : 43+4*(n:Int)≤a) (hc : 44+4*(n:Int)≤c) :
    vl (evS (cutTail (3+n)) (cutState (3+n))) a c = [] := by
  rw [cut_tail_events,vl_append]
  have h1 : vl (remainderEvents.map (sh (((3+n:Nat):Int)*4) (((3+n:Nat):Int)*(-4)))) a c = [] := by
    apply vl_nil
    intro e he hh
    have h := of_decide_eq_true (List.all_eq_true.1 remainder_y e he)
    omega
  have h2 : vl (segE (3+n) g15) a c = [] := by
    change vl (vPartE (3+n) g15 ++ wPartE (3+n) g15) a c = []
    rw [vl_append,v_ne_nil 3 n g15 g15_mem (List.all_eq_true.1 vNo3 _ g15_mem) _ _ ha hc,
      w_ne_nil 3 n g15 g15_mem final_wNo3 _ _ ha hc]
    rfl
  rw [h1,h2]; rfl

theorem cut_corner (n : Nat) (a c : Int)
    (ha : radius (3+n)≤a) (hc : radius (3+n)+1≤c) :
    (cutState (3+n)).black a c =
      cornerState.black (a-radius (3+n)) (c-radius (3+n)) := by
  have hr : radius (3+n)=43+4*(n:Int) := by unfold radius; omega
  rw [hr] at ha hc ⊢
  have h := (good_of_foll _ _ (cut_foll (3+n)).2).1 a c |>.2
  rw [tail_ne_nil n a c ha (by omega),par,cut_end] at h
  rw [← h]
  exact Z_corner n a c ha (by omega)

instance (r a c : Int) : Decidable (Far r a c) := by unfold Far; infer_instance

def southState (j : Nat) (inside : Int → Int → Bool) : State :=
  let s := cutState j
  {s with black := fun a c => if Far (radius j) a c then s.black a c else inside a c}

def northState (j : Nat) (inside : Int → Int → Bool) : State :=
  {southState j inside with x := radius j, y := radius j+1, dx := 0, dy := 1}

/-- Same external and internal black board, with only the entry pose changed. -/
theorem shared_board (j : Nat) (inside : Int → Int → Bool) :
    (southState j inside).black = (northState j inside).black := rfl

theorem south_pose (j : Nat) (inside : Int → Int → Bool) :
    pose (southState j inside) = (radius j-2,-radius j-1,0,-1) := by
  change pose (cutState j) = _
  rw [cut_pose]
  unfold radius
  congr 1
  · omega
  · congr 1; omega

theorem south_nonperiodic (j : Nat) (inside : Int → Int → Bool) :
    ¬ EventuallyPeriodic (southState j inside) := by
  apply south_exit j
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro a c h
  simp [southState,h]

theorem north_highway (n : Nat) (inside : Int → Int → Bool) :
    ∀ t, readTurn (northState (3+n) inside) (t+104) = readTurn (northState (3+n) inside) t := by
  let j := 3+n
  let s := northState j inside
  let tr := translate (-radius j) (-radius j) s
  have h : SameOn (fun a c => 0≤a ∧ 1≤c) cornerState tr := by
    refine ⟨?_,?_,rfl,rfl,?_⟩
    · simp [tr,s,northState,translate,cornerState]; omega
    · simp [tr,s,northState,translate,cornerState]; omega
    · intro a c hc
      have hfar : Far (radius j) (a+radius j) (c+radius j) := by unfold Far; omega
      have hp := cut_corner n (a+radius j) (c+radius j) (by change radius j ≤ _; omega) (by change radius j+1 ≤ _; omega)
      change (cutState j).black (a+radius j) (c+radius j) = cornerState.black (a+radius j-radius j) (c+radius j-radius j) at hp
      have ea : a+radius j-radius j=a := by omega
      have ec : c+radius j-radius j=c := by omega
      rw [ea,ec] at hp
      change cornerState.black a c =
        (if Far (radius j) (a - -radius j) (c - -radius j) then (cutState j).black (a - -radius j) (c - -radius j) else inside (a - -radius j) (c - -radius j))
      rw [show a - -radius j=a+radius j by omega,show c - -radius j=c+radius j by omega,if_pos hfar]
      exact hp.symm
  intro t
  have hh := quadrant_highway tr h t
  simpa only [tr,translate_read,s,j] using hh
end ConvergenceBridge
