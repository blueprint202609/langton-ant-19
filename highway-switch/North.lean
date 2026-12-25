import Tail
import Highway
namespace ConvergenceBridge
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- x or y endpoint upper bound, uniform in the number of repetitions. -/
theorem endpoint_le (v s u : Int) (a k i q n : Nat)
    (hk : k=q+n) (hi : i<a+k) (hs : s+max u 0≤4) :
    v+(k:Int)*s+(i:Int)*u ≤ v+(q:Int)*s+((a:Int)+(q:Int)-1)*max u 0+4*(n:Int) := by
  have h0 : 0≤max u 0 := Int.le_max_right _ _
  have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_max_left u 0) (show 0≤(i:Int) by omega)
  have h2 := Int.mul_le_mul_of_nonneg_right (show (i:Int)≤(a:Int)+(k:Int)-1 by omega) h0
  have h3 := Int.mul_le_mul_of_nonneg_left hs (show 0≤(n:Int) by omega)
  subst k
  simp only [Int.natCast_add,Int.add_mul,Int.sub_mul,Int.one_mul,Int.mul_add] at h1 h2 h3 ⊢
  omega

theorem fixed_le (v s : Int) (q n : Nat) (hs : s≤4) :
    v+((q+n:Nat):Int)*s ≤ v+(q:Int)*s+4*(n:Int) := by
  have h := Int.mul_le_mul_of_nonneg_left hs (show 0≤(n:Int) by omega)
  simp only [Int.natCast_add,Int.add_mul]
  omega

def slopesB (g : Seg) : Bool := decide
  (g.sx+max g.ux 0≤4 ∧ g.sy+max g.uy 0≤4 ∧ g.sx+g.ux≤4 ∧ g.sy+g.uy≤4)
theorem slopes_ok : segs.all slopesB = true := by decide +kernel

def vX (q : Nat) (g : Seg) (e : Ev) : Int := e.1+(q:Int)*g.sx+((g.a:Int)+(q:Int)-1)*max g.ux 0
def vY (q : Nat) (g : Seg) (e : Ev) : Int := e.2.1+(q:Int)*g.sy+((g.a:Int)+(q:Int)-1)*max g.uy 0
def wX (q : Nat) (g : Seg) (e : Ev) : Int := e.1+(q:Int)*(g.sx+g.ux)
def wY (q : Nat) (g : Seg) (e : Ev) : Int := e.2.1+(q:Int)*(g.sy+g.uy)

def xBoundB (g : Seg) : Bool :=
  (g.evV.all fun e => decide (vX 0 g e ≤ 38)) &&
  (g.evW.all fun e => decide (wX 0 g e ≤ 38))
theorem xBound_ok : segs.all xBoundB = true := by decide +kernel

theorem seg_xmax (g : Seg) (hg : g∈segs) (k : Nat) (e : Ev) (he : e∈segE k g) :
    e.1≤38+4*(k:Int) := by
  have hs := List.all_eq_true.1 slopes_ok g hg
  simp only [slopesB,decide_eq_true_eq] at hs
  have hb := List.all_eq_true.1 xBound_ok g hg
  simp only [xBoundB,Bool.and_eq_true] at hb
  rw [segE,List.mem_append] at he
  rcases he with he|he
  · obtain ⟨i,hi,hm⟩ := List.mem_flatMap.1 he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hm
    have h := endpoint_le f.1 g.sx g.ux g.a k i 0 k (by omega) (List.mem_range.1 hi) hs.1
    have hb' := of_decide_eq_true (List.all_eq_true.1 hb.1 _ hf)
    simp only [vX] at hb'
    simp only [sh,Prod.fst]
    omega
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.1 he
    have h := fixed_le f.1 (g.sx+g.ux) 0 k hs.2.2.1
    simp at h
    have hb' := of_decide_eq_true (List.all_eq_true.1 hb.2 _ hf)
    simp only [wX] at hb'
    simp only [sh,Prod.fst]
    omega

theorem vl_flat_nil {α : Type} (l : List α) (f : α → List Bool)
    (h : ∀ x∈l, f x = []) : l.flatMap f = [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons,h x (by simp),List.nil_append]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

def vNoB (q : Nat) (g : Seg) : Bool :=
  g.evV.all fun e => decide (vX q g e < 43 ∨ vY q g e < 44)
def wNoB (q : Nat) (g : Seg) : Bool :=
  g.evW.all fun e => decide (wX q g e < 43 ∨ wY q g e < 44)
def wStableB (g : Seg) : Bool :=
  g.evW.all fun e => decide (wX 3 g e < 43 ∨ wY 3 g e < 44 ∨
    (g.sx+g.ux=4 ∧ g.sy+g.uy=4))
theorem vNo2 : segs.all (vNoB 2) = true := by decide +kernel
theorem vNo3 : segs.all (vNoB 3) = true := by decide +kernel
theorem wNo2 : segs.all (wNoB 2) = true := by decide +kernel
theorem wStable : segs.all wStableB = true := by decide +kernel

def vPartE (k : Nat) (g : Seg) :=
  (List.range (g.a+k)).flatMap fun i : Nat =>
    g.evV.map (sh (k*g.sx+i*g.ux) (k*g.sy+i*g.uy))
def wPartE (k : Nat) (g : Seg) :=
  g.evW.map (sh (k*(g.sx+g.ux)) (k*(g.sy+g.uy)))

theorem v_ne_nil (q n : Nat) (g : Seg) (hg : g∈segs)
    (hv : vNoB q g = true) (a c : Int)
    (ha : 43+4*(n:Int)≤a) (hc : 44+4*(n:Int)≤c) :
    vl (vPartE (q+n) g) a c = [] := by
  have hs := List.all_eq_true.1 slopes_ok g hg
  simp only [slopesB,decide_eq_true_eq] at hs
  unfold vPartE
  rw [vl_flatMap]
  apply vl_flat_nil
  intro i hi
  apply vl_nil
  intro f hf hh
  have hx := endpoint_le f.1 g.sx g.ux g.a (q+n) i q n rfl (List.mem_range.1 hi) hs.1
  have hy := endpoint_le f.2.1 g.sy g.uy g.a (q+n) i q n rfl (List.mem_range.1 hi) hs.2.1
  have hb := of_decide_eq_true (List.all_eq_true.1 hv _ hf)
  unfold vX vY at hb
  rcases hb with hb|hb <;> omega

theorem w_ne_nil (q n : Nat) (g : Seg) (hg : g∈segs)
    (hw : wNoB q g = true) (a c : Int)
    (ha : 43+4*(n:Int)≤a) (hc : 44+4*(n:Int)≤c) :
    vl (wPartE (q+n) g) a c = [] := by
  have hs := List.all_eq_true.1 slopes_ok g hg
  simp only [slopesB,decide_eq_true_eq] at hs
  unfold wPartE
  apply vl_nil
  intro f hf hh
  have hx := fixed_le f.1 (g.sx+g.ux) q n hs.2.2.1
  have hy := fixed_le f.2.1 (g.sy+g.uy) q n hs.2.2.2
  have hb := of_decide_eq_true (List.all_eq_true.1 hw _ hf)
  unfold wX wY at hb
  rcases hb with hb|hb <;> omega

theorem w_ne_stable (n : Nat) (g : Seg) (hg : g∈segs) (a c : Int)
    (ha : 43+4*(n:Int)≤a) (hc : 44+4*(n:Int)≤c) :
    vl (wPartE (3+n) g) a c = vl (wPartE 3 g) (a-4*(n:Int)) (c-4*(n:Int)) := by
  have hs := List.all_eq_true.1 slopes_ok g hg
  simp only [slopesB,decide_eq_true_eq] at hs
  unfold wPartE
  apply vl_congr
  intro f hf
  have hb := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 wStable g hg) _ hf)
  have hx := fixed_le f.1 (g.sx+g.ux) 3 n hs.2.2.1
  have hy := fixed_le f.2.1 (g.sy+g.uy) 3 n hs.2.2.2
  unfold wX wY at hb
  rcases hb with hb|hb|hb
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega
  · rw [hb.1,hb.2]; simp only [Int.natCast_add]; constructor <;> intro h <;> omega

theorem lap_ne_nil (n : Nat) (a c : Int)
    (ha : 43+4*(n:Int)≤a) (hc : 44+4*(n:Int)≤c) :
    vl (segs.flatMap (segE (2+n))) a c = [] := by
  rw [vl_flatMap]
  apply vl_flat_nil
  intro g hg
  change vl (vPartE (2+n) g ++ wPartE (2+n) g) a c = []
  rw [vl_append,v_ne_nil 2 n g hg (List.all_eq_true.1 vNo2 g hg) _ _ ha hc,
    w_ne_nil 2 n g hg (List.all_eq_true.1 wNo2 g hg) _ _ ha hc]
  rfl

theorem lap_ne_stable (n : Nat) (a c : Int)
    (ha : 43+4*(n:Int)≤a) (hc : 44+4*(n:Int)≤c) :
    vl (segs.flatMap (segE (3+n))) a c =
    vl (segs.flatMap (segE 3)) (a-4*(n:Int)) (c-4*(n:Int)) := by
  rw [vl_flatMap,vl_flatMap]
  apply flatMap_congr'
  intro g hg
  change vl (vPartE (3+n) g ++ wPartE (3+n) g) a c =
    vl (vPartE 3 g ++ wPartE 3 g) (a-4*(n:Int)) (c-4*(n:Int))
  rw [vl_append,vl_append]
  rw [v_ne_nil 3 n g hg (List.all_eq_true.1 vNo3 g hg) _ _ ha hc]
  have h := v_ne_nil 3 0 g hg (List.all_eq_true.1 vNo3 g hg) (a-4*(n:Int)) (c-4*(n:Int)) (by omega) (by omega)
  rw [show 3+0=3 by decide] at h
  rw [h,w_ne_stable n g hg a c ha hc]

end ConvergenceBridge
