import Cut
import Table
/-! The board near the south-east corner of the square at the cut: 21 black cells,
the same for every size.  Coordinates are taken relative to the corner `(r,-r)`. -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- the cut happens at step `256j² + 4696j + 20933` of the 12-cell walk -/
theorem lap_length (j : Nat) : (lapW j).length = 4536 + 512*j := by
  rw [show lapW j = segs.flatMap (segW j) from rfl]
  simp only [segs, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, segW,
    reps_length]
  have h : w70.length=69 ∧ w1.length=76 ∧ w72.length=69 ∧ w123.length=32 ∧ w5.length=203 ∧
      w3.length=44 ∧ w10.length=211 ∧ w77.length=181 ∧ w79.length=181 ∧ w130.length=32 := by
    decide +kernel
  omega

theorem tm_eq : ∀ j : Nat, tm j = 256*(j*j) + 4280*j + 17393
  | 0 => by decide
  | j+1 => by
    rw [tm, lap_length, tm_eq j, Nat.mul_add, Nat.add_mul]; omega

theorem cut_time (j : Nat) : cutState j = run (256*(j*j) + 4696*j + 20933) start := by
  have hl : (cutPre j).length = 416*j+3540 := by
    simp only [cutPre, pre, segs, List.take, gCut, List.cons_append, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, segW, reps_length]
    have h : w70.length=69 ∧ w1.length=76 ∧ w72.length=69 ∧ w123.length=32 ∧ w5.length=203 ∧
      w3.length=44 ∧ w10.length=211 ∧ w77.length=181 ∧ w79.length=181 ∧ w130.length=32 := by
      decide +kernel
    simp only [List.length_take]
    omega
  rw [cutState, Z, ← run_add, hl, tm_eq]; congr 1; omega

/-! ### Reads of a double lap in the corner region -/

def three (v : Int) : Bool := decide (v = -4 ∨ v = 0 ∨ v = 4)
/-- largest value reached by a moving coordinate stays at most `28` further out -/
def lowB (v s u : Int) (a : Nat) (b : Int) : Bool :=
  decide ((u ≤ 0 ∧ v ≤ b) ∨ (u = 4 ∧ s ≤ 0 ∧ v+4*((a:Int)-1) ≤ b))

theorem low_sound {v s u b : Int} {a k i : Nat} (hs : three s = true) (hu : three u = true)
    (h : lowB v s u a b = true) (hi : i < a+k) :
    v+((k:Int)*s+(i:Int)*u) ≤ b+4*(k:Int) := by
  simp only [three, lowB, decide_eq_true_eq] at hs hu h
  rcases hs with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl <;> rcases h with h|h <;> omega

def quadB (g : Seg) : Bool :=
  three g.sx && three g.sy && three (-g.sy) && three g.ux && three g.uy && three (-g.uy) &&
  g.evV.all (fun e => lowB e.1 g.sx g.ux g.a 28 || lowB (-e.2.1) (-g.sy) (-g.uy) g.a 27) &&
  three (g.sx+g.ux) && three (g.sy+g.uy) &&
  g.evW.all (fun e => decide (e.1 ≤ 28 ∨ -e.2.1 ≤ 27 ∨ (g.sx+g.ux = 4 ∧ g.sy+g.uy = -4)))

def seB (e : Ev) : Bool := decide (29 ≤ e.1 ∧ e.2.1 ≤ -28)
def seW (l : List Seg) : List Ev := l.flatMap fun g => g.evW.filter seB

theorem vl_shift_se (sx sy : Int) (k : Nat) (a c : Int)
    (ha : 29+4*(k:Int) ≤ a) (hc : c ≤ -28-4*(k:Int))
    (h1 : three sx = true) (h2 : three sy = true) (l : List Ev)
    (h : ∀ e ∈ l, e.1 ≤ 28 ∨ -e.2.1 ≤ 27 ∨ (sx = 4 ∧ sy = -4)) :
    vl (l.map (sh ((k:Int)*sx) ((k:Int)*sy))) a c =
      vl (l.filter seB) (a-4*(k:Int)) (c+4*(k:Int)) := by
  simp only [three, decide_eq_true_eq] at h1 h2
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have he := h e (List.mem_cons_self ..)
    obtain ⟨x,y,b⟩ := e
    simp only [List.map_cons, sh, vl_cons]
    simp only at he
    by_cases hq : seB (x,y,b) = true
    · rw [List.filter_cons_of_pos hq, vl_cons]
      simp only [seB, decide_eq_true_eq] at hq
      have hsl : sx = 4 ∧ sy = -4 := by omega
      obtain ⟨rfl,rfl⟩ := hsl
      have hiff : (x+(k:Int)*4=a ∧ y+(k:Int)*(-4)=c) ↔ (x=a-4*(k:Int) ∧ y=c+4*(k:Int)) := by omega
      simp only [hiff]; rw [ih]
    · rw [List.filter_cons_of_neg hq]
      simp only [seB, decide_eq_true_eq] at hq
      rw [if_neg, ih]
      rcases h1 with rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl <;> omega

theorem seg_se (g : Seg) (h : quadB g = true) (k : Nat) (a c : Int)
    (ha : 29+4*(k:Int) ≤ a) (hc : c ≤ -28-4*(k:Int)) :
    vl (segE k g) a c = vl (g.evW.filter seB) (a-4*(k:Int)) (c+4*(k:Int)) := by
  simp only [quadB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,hV⟩,h7⟩,h8⟩,hW⟩ := h
  rw [segE, vl_append, vl_shift_se _ _ k a c ha hc h7 h8 _ hW]
  have : vl ((List.range (g.a+k)).flatMap fun j : Nat =>
      g.evV.map (sh (k*g.sx+j*g.ux) (k*g.sy+j*g.uy))) a c = [] := by
    apply vl_empty
    intro e he hh
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.1 he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hm
    have hi := List.mem_range.1 hi
    simp only [sh] at hh
    rcases hV f hf with hx|hy
    · have := low_sound h1 h4 hx hi; omega
    · have := low_sound h3 h6 hy hi
      rw [Int.mul_neg, Int.mul_neg] at this; omega
  rw [this]; rfl

theorem segs_se (l : List Seg) (h : l.all quadB = true) (k : Nat) (a c : Int)
    (ha : 29+4*(k:Int) ≤ a) (hc : c ≤ -28-4*(k:Int)) :
    vl (l.flatMap (segE k)) a c = vl (seW l) (a-4*(k:Int)) (c+4*(k:Int)) := by
  rw [vl_flatMap, seW, vl_flatMap]
  exact flatMap_congr' _ _ _ fun g hg => seg_se g (List.all_eq_true.1 h g hg) k a c ha hc

theorem segs_quad : segs.all quadB = true := by decide +kernel
theorem pre_quad : pre.all quadB = true := by decide +kernel

/-! ### The two tables -/

/-- black cells near the corner at the start of a double lap -/
def lapCells : List (Int × Int) := [(2,-1),(3,-2),(4,-2),(4,0),(5,-1),(5,0),(6,0)]
/-- black cells near the corner at the cut -/
def cornerCells : List (Int × Int) :=
  [(1,-4),(1,-3),(1,-2),(1,-1),(2,-4),(2,-3),(2,-2),(3,-3),(4,-3),(4,-1),(5,-4),(5,-1),(6,-4),
   (6,-2),(6,-1),(7,-3),(7,-2),(7,-1),(7,0),(8,-2),(8,-1)]

theorem step_table : tableB (fun u v => decide (1 ≤ u ∧ v ≤ 0)) lapCells lapCells (seW segs) 4 32
    = true := by decide +kernel
theorem cut_table : tableB (fun u v => decide (1 ≤ u ∧ v ≤ 0)) lapCells cornerCells (seW pre) 0 28
    = true := by decide +kernel

theorem Z0_rel : Rel B10 8801 1 (Z 0) := by
  have h0 : Rel B0 8256 0 start :=
    ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells (by decide +kernel) a c,
      by decide, by decide, by decide, by decide, by decide⟩
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (hop h0 hop0) hop1) hop2) hop3) hop4)
    hop5) hop6) hop7) hop8) hop9
  simp only [← run_add] at h
  exact h

theorem B10_se : (List.range 35).all (fun i => (List.range 37).all (fun j =>
    bd B10 (29+(i:Int)) (-28-(j:Int)) == lapCells.contains (1+(i:Int),-(j:Int)))) = true := by
  decide +kernel
theorem lapCells_small : lapCells.all (fun p => decide (p.1 ≤ 35 ∧ -36 ≤ p.2)) = true := by decide

theorem Z0_corner (a c : Int) (ha : 29 ≤ a) (hc : c ≤ -28) :
    (Z 0).black a c = lapCells.contains (a-28,c+28) := by
  rw [Z0_rel.b]
  by_cases h : a < 64 ∧ -64 ≤ c
  · have hi : ((a-29).toNat:Int)=a-29 := Int.toNat_of_nonneg (by omega)
    have hj : ((-28-c).toNat:Int)=-28-c := Int.toNat_of_nonneg (by omega)
    have h := List.all_eq_true.1 (List.all_eq_true.1 B10_se (a-29).toNat
      (List.mem_range.2 (by omega))) (-28-c).toNat (List.mem_range.2 (by omega))
    rw [hi, hj, beq_iff_eq] at h
    rw [show 29+(a-29)=a by omega, show -28-(-28-c)=c by omega, show 1+(a-29)=a-28 by omega,
      show -(-28-c)=c+28 by omega] at h
    exact h
  · rw [bd_out (by omega)]
    symm
    rw [Bool.eq_false_iff]
    intro hm
    have := of_decide_eq_true (List.all_eq_true.1 lapCells_small _ (List.contains_iff_mem.1 hm))
    simp only at this; omega

theorem Z_corner : ∀ (k : Nat) (a c : Int), 29+4*(k:Int) ≤ a → c ≤ -28-4*(k:Int) →
    (Z k).black a c = lapCells.contains (a-(28+4*(k:Int)),c+(28+4*(k:Int)))
  | 0, a, c, ha, hc => by simpa using Z0_corner a c (by omega) (by omega)
  | k+1, a, c, ha, hc => by
    have h := ((good_of_foll _ _ (inv k).fol).1 a c).2
    rw [← Z_succ, evZ k (inv k).pos, segs_se segs segs_quad k a c (by omega) (by omega),
      Z_corner k a c (by omega) (by omega)] at h
    rw [h]
    have ht := table_sound step_table (a-(28+4*((k+1:Nat):Int))) (c+(28+4*((k+1:Nat):Int)))
      (decide_eq_true (by omega))
    rw [show a-(28+4*((k+1:Nat):Int))+4 = a-(28+4*(k:Int)) by omega,
      show c+(28+4*((k+1:Nat):Int))-4 = c+(28+4*(k:Int)) by omega,
      show a-(28+4*((k+1:Nat):Int))+32 = a-4*(k:Int) by omega,
      show c+(28+4*((k+1:Nat):Int))-32 = c+4*(k:Int) by omega] at ht
    exact ht

/-- At the cut the region `x > r`, `y ≤ -r` has exactly the 21 black cells of `cornerCells`. -/
theorem cut_corner (j : Nat) (a c : Int) (ha : radius j < a) (hc : c ≤ -radius j) :
    (cutState j).black a c = cornerCells.contains (a-radius j,c+radius j) := by
  unfold radius at *
  have h := ((good_of_foll _ _ (cut_foll j).1).1 a c).2
  rw [(pre_events j).1, segs_se pre pre_quad j a c (by omega) (by omega),
    Z_corner j a c (by omega) (by omega)] at h
  rw [cutState, h]
  have ht := table_sound cut_table (a-(28+4*(j:Int))) (c+(28+4*(j:Int))) (decide_eq_true (by omega))
  rw [Int.add_zero, Int.sub_zero, show a-(28+4*(j:Int))+28 = a-4*(j:Int) by omega,
    show c+(28+4*(j:Int))-28 = c+4*(j:Int) by omega] at ht
  exact ht

end Switch12
