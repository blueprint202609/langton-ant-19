import Thm12.NoWall
/-
定理12のLean化 5: 壁の向き (補題A、付録D.3) と、角の近くで読む色 (補題B、付録D.4)
-/
namespace Thm12

/-! ## 整数の不等式 -/

theorem natAbs_mul_le {a b A B : Nat} {x y : Int} (hx : x.natAbs ≤ A) (hy : y.natAbs ≤ B)
    (_ : a = a) (_ : b = b) : (x * y).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy

/-- `x |D|² ≤ D·v`、`|v| ≤ B` なら `x ≤ 2 |D| B` -/
theorem dot_bound {D v : V} {x B L : Nat} (hD : D ≠ 0) (hL : D.nrm ≤ L) (hv : v.nrm ≤ B)
    (h : (x:Int) * (D.x * D.x + D.y * D.y) ≤ D.x * v.x + D.y * v.y) : x ≤ 2 * (L * B) := by
  have h1 : 1 ≤ D.x * D.x + D.y * D.y := by
    have a1 : 0 ≤ D.x * D.x := by rcases Int.le_total 0 D.x with g | g
                                  · exact Int.mul_nonneg g g
                                  · exact Int.mul_nonneg_of_nonpos_of_nonpos g g
    have a2 : 0 ≤ D.y * D.y := by rcases Int.le_total 0 D.y with g | g
                                  · exact Int.mul_nonneg g g
                                  · exact Int.mul_nonneg_of_nonpos_of_nonpos g g
    by_cases c : D.x = 0
    · by_cases c' : D.y = 0
      · exact absurd (V.ext' c c') hD
      · have : D.y * D.y ≠ 0 := Int.mul_ne_zero c' c'
        omega
    · have : D.x * D.x ≠ 0 := Int.mul_ne_zero c c
      omega
  have h2 : (x:Int) * 1 ≤ (x:Int) * (D.x * D.x + D.y * D.y) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
  simp only [V.nrm_le] at hL hv
  have h3 := natAbs_mul_le (a := 0) (b := 0) (x := D.x) (y := v.x) (A := L) (B := B) (by omega) (by omega) rfl rfl
  have h4 := natAbs_mul_le (a := 0) (b := 0) (x := D.y) (y := v.y) (A := L) (B := B) (by omega) (by omega) rfl rfl
  generalize D.x * v.x = α at *
  generalize D.y * v.y = β at *
  omega

theorem dot_self (x : Nat) (D : V) :
    (x:Int) * (D.x * D.x + D.y * D.y) ≤ D.x * (V.sm x D).x + D.y * (V.sm x D).y := by
  simp only [V.sm_x, V.sm_y]; apply Int.le_of_eq; grind

/-- 正反対でない2つの向きには、打ち消し合いがない -/
theorem no_cancel {D E v : V} {x y B L : Nat} (hD : D ≠ 0) (hL : D.nrm ≤ L) (hL' : E.nrm ≤ L)
    (ho : ¬ Opposite D E) (hv : v.nrm ≤ B) (e : v = V.sm x D + V.sm y E) : x ≤ 2 * (L * B) := by
  have ex : v.x = x * D.x + y * E.x := by rw [e]; rfl
  have ey : v.y = x * D.y + y * E.y := by rw [e]; rfl
  by_cases hc : D.x * E.y = D.y * E.x
  · have hdot : 0 ≤ D.x * E.x + D.y * E.y := by
      rcases Int.lt_or_le (D.x * E.x + D.y * E.y) 0 with g | g
      · exact absurd ⟨hc, g⟩ ho
      · exact g
    apply dot_bound hD hL hv
    have h1 : 0 ≤ (y:Int) * (D.x * E.x + D.y * E.y) := Int.mul_nonneg (by omega) hdot
    have h2 : D.x * v.x + D.y * v.y = x * (D.x * D.x + D.y * D.y) + y * (D.x * E.x + D.y * E.y) := by
      rw [ex, ey]; grind
    omega
  · have h1 : v.x * E.y - v.y * E.x = x * (D.x * E.y - D.y * E.x) := by rw [ex, ey]; grind
    simp only [V.nrm_le] at hL' hv
    have h3 := natAbs_mul_le (a := 0) (b := 0) (x := v.x) (y := E.y) (A := B) (B := L) (by omega) (by omega) rfl rfl
    have h4 := natAbs_mul_le (a := 0) (b := 0) (x := v.y) (y := E.x) (A := B) (B := L) (by omega) (by omega) rfl rfl
    have h5 : x ≤ (v.x * E.y - v.y * E.x).natAbs := by
      rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
      have : 1 ≤ (D.x * E.y - D.y * E.x).natAbs := by omega
      have := Nat.mul_le_mul_left x this; omega
    rw [Nat.mul_comm L B]
    generalize v.x * E.y = α at *
    generalize v.y * E.x = β at *
    omega

theorem Opposite.symm {v w : V} (h : Opposite v w) : Opposite w v := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [Int.mul_comm w.x, Int.mul_comm w.y]; exact h1.symm
  · rw [Int.mul_comm w.x, Int.mul_comm w.y]; exact h2

/-! ## 回転 -/

theorem turnRel {v w : V} (hv : U v) (hw : U w) :
    w = v ∨ w = tv true v ∨ w = tv false v ∨ w = tv true (tv true v) := by
  rcases hv with h | h | h | h <;> rcases hw with g | g | g | g <;> subst h <;> subst g <;> simp [tv]

theorem shift_rot (s : State) (ρ : V → V) (h1 : ∀ c v, ρ (tv c v) = tv c (ρ v)) (h2 : ∀ v w, ρ (v + w) = ρ v + ρ w)
    (h0 : ρ 0 = 0) {t t' : Nat} (hd : d s t' = ρ (d s t)) : ∀ n,
    (∀ j, j < n → b s (t + j) = b s (t' + j)) →
    d s (t' + n) = ρ (d s (t + n)) ∧ p s (t' + n) - p s t' = ρ (p s (t + n) - p s t) := by
  intro n
  induction n with
  | zero =>
    intro _; refine ⟨hd, ?_⟩
    simp only [Nat.add_zero]
    have : ∀ v : V, v - v = 0 := fun v => by vomega
    rw [this, this, h0]
  | succ n ih =>
    intro h
    obtain ⟨a1, a2⟩ := ih (fun j hj => h j (by omega))
    have a3 : d s (t'+n+1) = ρ (d s (t+n+1)) := by
      rw [d_succ, d_succ, a1, h1, h n (by omega)]
    refine ⟨a3, ?_⟩
    have e1 := p_succ s (t+n); have e2 := p_succ s (t'+n)
    have a4 : p s (t+n+1) - p s t = (p s (t+n) - p s t) + d s (t+n+1) := by vomega
    rw [show t + (n+1) = t+n+1 by omega, show t' + (n+1) = t'+n+1 by omega, a4, h2, ← a2, ← a3]
    vomega

theorem at_add (s : State) (t k : Nat) : at_ s (t + k) = at_ (at_ s t) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show t + (k+1) = t + k + 1 by omega]; simp only [at_, ih]

/-- いつかの状態に戻ることはない -/
theorem no_return {s : State} (hs : Unit4 s) {t P : Nat} (hP : 0 < P) (h : at_ s (t+P) = at_ s t) : False := by
  have per : ∀ k, p s (t+P+k) = p s (t+k) := fun k => by
    simp only [p]; rw [at_add s (t+P), h, ← at_add s t]
  have bd : ∀ u, (p s u - p s 0).nrm ≤ t+P := by
    intro u
    induction u using Nat.strongRecOn with
    | _ u ih =>
      by_cases hu : u < t+P
      · exact p_near' hs (by omega) (by omega)
      · have := per (u-(t+P)); rw [show t+P+(u-(t+P)) = u by omega] at this
        rw [this]; exact ih _ (by omega)
  obtain ⟨u, hu⟩ := unbounded hs (t+P)
  have := bd u; omega

/-! ## 部分への分け方の、番号だけの形 -/

structure Raw (s : State) (m : Nat) where
  S : Nat → Nat
  e : Nat → Nat
  a : Nat → Nat
  L : Nat → Nat
  ℓ : Nat
  Lm : Nat
  K0 : Nat
  C : Nat
  hm : 0 < m
  e1 : ∀ n, S n ≤ e n
  e2 : ∀ n, e n ≤ S n + ℓ
  S1 : ∀ n, S (n+1) = e n + a n * L n
  L0 : ∀ n, 0 < L n
  L1 : ∀ n, L n ≤ Lm
  Lp : ∀ n, L (n+m) = L n
  a2 : ∀ n, 2 ≤ a n
  perb : ∀ n t, e n ≤ t → t + L n < S (n+1) → b s (t + L n) = b s t
  perd : ∀ n, d s (e n + L n) = d s (e n)
  same : ∀ n j, j < L n → b s (e (n+m) + j) = b s (e n + j)
  inf : ∀ B, ∃ N, ∀ n, N ≤ n → B ≤ a n
  close : ∀ n, (p s (S (n+m)) - p s (S n)).nrm ≤ C
  reads : ∃ q N, ∀ n, N ≤ n → ∀ t, S n ≤ t → t < S (n+1) →
    s.black (p s t).x (p s t).y = false ∧
    ∀ v, v < t → p s v = p s t → ∃ n' r, S n' ≤ v ∧ v < S (n'+1) ∧ r ≤ q ∧
      (n' + r*m = n ∨ n' + r*m = n+1 ∨ n' + r*m + 1 = n)
  opp : ∀ n, ¬ Opposite (p s (e n + L n) - p s (e n)) (p s (e (n+1) + L (n+1)) - p s (e (n+1)))
  brk : ∀ n, ∃ z, z ≤ K0 ∧ b s (S (n+1) + z) ≠ b s (S (n+1) + z - L n)

namespace Raw
variable {s : State} {m : Nat} (A : Raw s m)

/-- 壁1回分のずれ -/
def D (n : Nat) : V := p s (A.e n + A.L n) - p s (A.e n)

/-- 番号をずらす -/
def shiftBy (N : Nat) : Raw s m where
  S n := A.S (n+N)
  e n := A.e (n+N)
  a n := A.a (n+N)
  L n := A.L (n+N)
  ℓ := A.ℓ
  Lm := A.Lm
  K0 := A.K0
  C := A.C
  hm := A.hm
  e1 n := A.e1 _
  e2 n := A.e2 _
  S1 n := by have := A.S1 (n+N); rwa [show n+N+1 = n+1+N by omega] at this
  L0 n := A.L0 _
  L1 n := A.L1 _
  Lp n := by have := A.Lp (n+N); rwa [show n+N+m = n+m+N by omega] at this
  a2 n := A.a2 _
  perb n t h1 h2 := A.perb (n+N) t h1 (by rwa [show n+N+1 = n+1+N by omega])
  perd n := A.perd _
  same n j h := by have := A.same (n+N) j h; rwa [show n+N+m = n+m+N by omega] at this
  inf B := by obtain ⟨K, h⟩ := A.inf B; exact ⟨K, fun n hn => h _ (by omega)⟩
  close n := by have := A.close (n+N); rwa [show n+N+m = n+m+N by omega] at this
  reads := by
    obtain ⟨q, K, h⟩ := A.reads
    refine ⟨q, K + q*m + 1, fun n hn t h1 h2 => ?_⟩
    obtain ⟨g1, g2⟩ := h (n+N) (by omega) t h1 (by rwa [show n+N+1 = n+1+N by omega])
    refine ⟨g1, fun v hv e => ?_⟩
    obtain ⟨n', r, k1, k2, k3, k4⟩ := g2 v hv e
    have := Nat.mul_le_mul_right m k3
    refine ⟨n'-N, r, ?_, ?_, k3, ?_⟩
    · rwa [show n'-N+N = n' by omega]
    · rwa [show n'-N+1+N = n'+1 by omega]
    · omega
  opp n := by have := A.opp (n+N); rwa [show n+N+1 = n+1+N by omega] at this
  brk n := by have := A.brk (n+N); rwa [show n+N+1 = n+1+N by omega] at this

theorem S_lt (n : Nat) : A.S n < A.S (n+1) := by
  have := A.S1 n; have := A.e1 n; have := Nat.mul_le_mul (A.a2 n) (A.L0 n); omega

theorem S_mono {i j : Nat} (h : i ≤ j) : A.S i ≤ A.S j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); have := A.S_lt j; omega

theorem per (n t : Nat) (h1 : A.e n ≤ t) (h2 : t + A.L n ≤ A.S (n+1)) :
    d s (t + A.L n) = d s t ∧ p s (t + A.L n) = p s t + A.D n := by
  have := shift s (A.perd n).symm (t - A.e n) (fun j hj => by
    have := A.perb n (A.e n + j) (by omega) (by omega)
    rw [show A.e n + A.L n + j = A.e n + j + A.L n by omega]; exact this.symm)
  rw [show A.e n + (t - A.e n) = t by omega, show A.e n + A.L n + (t - A.e n) = t + A.L n by omega] at this
  exact ⟨this.1.symm, this.2⟩

theorem perx (n j : Nat) : ∀ x : Nat, A.e n + j + x * A.L n ≤ A.S (n+1) →
    p s (A.e n + j + x * A.L n) = p s (A.e n + j) + V.sm x (A.D n)
  | 0, _ => by simp only [Nat.zero_mul, Nat.add_zero, V.eq_iff, V.add_x, V.add_y, V.sm_x, V.sm_y]; simp
  | x+1, h => by
    rw [Nat.succ_mul] at h ⊢
    have a1 := perx n j x (by omega)
    have a2 := (A.per n (A.e n + j + x * A.L n) (by omega) (by omega)).2
    rw [show A.e n + j + (x * A.L n + A.L n) = A.e n + j + x * A.L n + A.L n by omega, a2, a1]
    simp only [V.eq_iff, V.add_x, V.add_y, V.sm_x, V.sm_y, Int.natCast_succ, Int.add_mul]
    omega

theorem D_nrm (hs : Unit4 s) (n : Nat) : (A.D n).nrm ≤ A.Lm :=
  Nat.le_trans (p_near hs _ _) (A.L1 n)

/-- 補題A の1: 壁1回分のずれは 0 でない -/
theorem D_ne (hs : Unit4 s) (n : Nat) : A.D n ≠ 0 := by
  intro h0
  have hS := A.S1 n
  have h2 : 2 * A.L n ≤ A.a n * A.L n := Nat.mul_le_mul_right _ (A.a2 n)
  have hL := A.L0 n
  have hp : ∀ j, j < A.L n → p s (A.e n + A.L n + j) = p s (A.e n + j) := fun j hj => by
    have := (A.per n (A.e n + j) (by omega) (by omega)).2
    rw [h0] at this
    rw [show A.e n + A.L n + j = A.e n + j + A.L n by omega, this]; vomega
  have hb : ∀ c : V, (at_ s (A.e n + A.L n)).black c.x c.y = (at_ s (A.e n)).black c.x c.y := by
    intro c
    by_cases hv : ∃ j, j < A.L n ∧ p s (A.e n + j) = c
    · obtain ⟨j, ⟨hj, hc⟩, hmin⟩ := least _ hv
      have k1 := cnt_const s c (A.e n) j (fun v h1 h2 e => hmin (v - A.e n) (by omega)
        ⟨by omega, by rw [show A.e n + (v - A.e n) = v by omega]; exact e⟩)
      have k2 := cnt_const s c (A.e n + A.L n) j (fun v h1 h2 e => hmin (v - (A.e n + A.L n)) (by omega)
        ⟨by omega, by rw [← hp _ (by omega), show A.e n + A.L n + (v - (A.e n + A.L n)) = v by omega]; exact e⟩)
      have b1 : b s (A.e n + j) = (at_ s (A.e n + j)).black c.x c.y := by rw [← hc]; rfl
      have b2 : b s (A.e n + A.L n + j) = (at_ s (A.e n + A.L n + j)).black c.x c.y := by
        rw [← hc, ← hp j hj]; rfl
      have b3 := A.perb n (A.e n + j) (by omega) (by omega)
      rw [show A.e n + j + A.L n = A.e n + A.L n + j by omega, b1, b2, black_eq, black_eq, k1, k2, ← black_eq,
        ← black_eq] at b3
      exact b3
    · have k1 := cnt_const s c (A.e n) (A.L n) (fun v h1 h2 e => hv ⟨v - A.e n, by omega, by
        rw [show A.e n + (v - A.e n) = v by omega]; exact e⟩)
      rw [black_eq, black_eq, k1]
  apply no_return hs hL (t := A.e n)
  have hp0 : p s (A.e n + A.L n) = p s (A.e n) := hp 0 hL
  have hd0 := A.perd n
  have hb' : (at_ s (A.e n + A.L n)).black = (at_ s (A.e n)).black := by
    funext x y; exact hb ⟨x, y⟩
  simp only [p, d, V.eq_iff] at hp0 hd0
  revert hb' hp0 hd0
  generalize at_ s (A.e n + A.L n) = σ
  generalize at_ s (A.e n) = σ'
  cases σ; cases σ'
  simp only [State.mk.injEq]
  intro h1 h2 h3
  exact ⟨h1, h2.1, h2.2, h3.1, h3.2⟩

/-- 部分の中の位置: 始点から `x` 回分、終点まで `y` 回分 -/
theorem locate (hs : Unit4 s) (n t : Nat) (h1 : A.S n ≤ t) (h2 : t ≤ A.S (n+1)) :
    ∃ x y : Nat, x + y = A.a n ∧
      ((p s t - p s (A.S n)) - V.sm x (A.D n)).nrm ≤ A.ℓ + A.Lm ∧
      ((p s (A.S (n+1)) - p s t) - V.sm y (A.D n)).nrm ≤ A.ℓ + A.Lm ∧
      t ≤ A.S n + A.ℓ + (x+1) * A.Lm ∧ A.S (n+1) ≤ t + A.ℓ + y * A.Lm := by
  have e1 := A.e1 n; have e2 := A.e2 n; have hS := A.S1 n; have hL := A.L1 n; have hL0 := A.L0 n
  have hend := A.perx n 0 (A.a n) (by omega)
  rw [Nat.add_zero, ← hS] at hend
  by_cases ht : t < A.e n
  · refine ⟨0, A.a n, by omega, ?_, ?_, ?_, ?_⟩
    · have := p_near' hs (t := t) (u := A.S n) (n := A.ℓ) (by omega) (by omega)
      simp only [V.nrm_le, V.sub_x, V.sub_y, V.sm_x, V.sm_y] at *; simp; omega
    · have := p_near' hs (t := t) (u := A.e n) (n := A.ℓ) (by omega) (by omega)
      rw [hend]
      simp only [V.nrm_le, V.sub_x, V.sub_y, V.add_x, V.add_y, V.sm_x, V.sm_y] at *; omega
    · omega
    · have := Nat.mul_le_mul_left (A.a n) hL; omega
  · let x := (t - A.e n) / A.L n
    let j := (t - A.e n) % A.L n
    have hj : j < A.L n := Nat.mod_lt _ hL0
    have hdiv : x * A.L n + j = t - A.e n := by
      have := Nat.div_add_mod (t - A.e n) (A.L n); rw [Nat.mul_comm] at this; exact this
    have hx : x ≤ A.a n := by
      rcases Nat.lt_or_ge (A.a n) x with g | g
      · have := Nat.mul_le_mul_right (A.L n) (Nat.succ_le_of_lt g); rw [Nat.succ_mul] at this; omega
      · exact g
    have hpt := A.perx n j x (by omega)
    rw [show A.e n + j + x * A.L n = t by omega] at hpt
    have n1 := p_near' hs (t := A.e n + j) (u := A.S n) (n := A.ℓ + A.Lm) (by omega) (by omega)
    have n2 := p_near' hs (t := A.e n + j) (u := A.e n) (n := A.Lm) (by omega) (by omega)
    refine ⟨x, A.a n - x, by omega, ?_, ?_, ?_, ?_⟩
    · rw [hpt]
      simp only [V.nrm_le, V.sub_x, V.sub_y, V.add_x, V.add_y, V.sm_x, V.sm_y] at *; omega
    · rw [hpt, hend]
      simp only [V.nrm_le, V.sub_x, V.sub_y, V.add_x, V.add_y, V.sm_x, V.sm_y, Int.natCast_sub hx, Int.sub_mul] at *; omega
    · have := Nat.mul_le_mul_left x hL; rw [Nat.succ_mul]; omega
    · have := Nat.mul_le_mul_left (A.a n - x) hL
      have q : (A.a n - x) * A.L n = A.a n * A.L n - x * A.L n := Nat.sub_mul _ _ _
      omega

/-- 始点の近くにいるのは、始まってすぐの間だけ -/
theorem near_start (hs : Unit4 s) (B n t : Nat) (h1 : A.S n ≤ t) (h2 : t ≤ A.S (n+1))
    (h : (p s t - p s (A.S n)).nrm ≤ B) :
    t ≤ A.S n + A.ℓ + (2 * (A.Lm * (A.ℓ + A.Lm + B)) + 1) * A.Lm := by
  obtain ⟨x, y, _, a2, _, a4, _⟩ := A.locate hs n t h1 h2
  have := dot_bound (D := A.D n) (v := V.sm x (A.D n)) (x := x) (B := A.ℓ + A.Lm + B) (A.D_ne hs n) (A.D_nrm hs n)
    (by simp only [V.nrm_le, V.sub_x, V.sub_y] at *; omega)
    (dot_self _ _)
  generalize 2 * (A.Lm * (A.ℓ + A.Lm + B)) = X at *
  have : (x+1) * A.Lm ≤ (X+1) * A.Lm := Nat.mul_le_mul_right A.Lm (by omega)
  omega

/-- 終点の近くにいるのは、終わる直前だけ -/
theorem near_end (hs : Unit4 s) (B n t : Nat) (h1 : A.S n ≤ t) (h2 : t ≤ A.S (n+1))
    (h : (p s (A.S (n+1)) - p s t).nrm ≤ B) :
    A.S (n+1) ≤ t + A.ℓ + (2 * (A.Lm * (A.ℓ + A.Lm + B)) + 1) * A.Lm := by
  obtain ⟨x, y, _, _, a3, _, a5⟩ := A.locate hs n t h1 h2
  have := dot_bound (D := A.D n) (v := V.sm y (A.D n)) (x := y) (B := A.ℓ + A.Lm + B) (A.D_ne hs n) (A.D_nrm hs n)
    (by simp only [V.nrm_le, V.sub_x, V.sub_y] at *; omega)
    (dot_self _ _)
  generalize 2 * (A.Lm * (A.ℓ + A.Lm + B)) = X at *
  have : y * A.Lm ≤ (X+1) * A.Lm := Nat.mul_le_mul_right A.Lm (by omega)
  omega

/-- 補題A の2と3: 十分先では、壁の向きは周によらず、長さの差は有界 -/
theorem dir_const (hs : Unit4 s) : ∃ B N, ∀ n, N ≤ n → A.D (n+m) = A.D n ∧
    A.a (n+m) ≤ A.a n + B ∧ A.a n ≤ A.a (n+m) + B := by
  let B0 := 2 * A.C + 2 * (A.ℓ + A.Lm)
  obtain ⟨N, hN⟩ := A.inf (2 * (A.Lm * B0) + 1)
  refine ⟨2 * (A.Lm * B0), N, fun n hn => ?_⟩
  have ha := hN n hn
  -- a D - a' D' は有界
  have q1 : (p s (A.S (n+1)) - p s (A.S n) - V.sm (A.a n) (A.D n)).nrm ≤ A.ℓ := by
    have h1 := A.perx n 0 (A.a n) (by have := A.S1 n; omega)
    rw [Nat.add_zero, ← A.S1 n] at h1
    have h2 := p_near' hs (t := A.e n) (u := A.S n) (n := A.ℓ) (by have := A.e2 n; omega) (by have := A.e1 n; omega)
    rw [h1]; simp only [V.nrm_le, V.sub_x, V.sub_y, V.add_x, V.add_y] at *; omega
  have q2 : (p s (A.S (n+m+1)) - p s (A.S (n+m)) - V.sm (A.a (n+m)) (A.D (n+m))).nrm ≤ A.ℓ := by
    have h1 := A.perx (n+m) 0 (A.a (n+m)) (by have := A.S1 (n+m); omega)
    rw [Nat.add_zero, ← A.S1 (n+m)] at h1
    have h2 := p_near' hs (t := A.e (n+m)) (u := A.S (n+m)) (n := A.ℓ) (by have := A.e2 (n+m); omega)
      (by have := A.e1 (n+m); omega)
    rw [h1]; simp only [V.nrm_le, V.sub_x, V.sub_y, V.add_x, V.add_y] at *; omega
  have c1 := A.close n
  have c2 := A.close (n+1)
  rw [show n+1+m = n+m+1 by omega] at c2
  have bd : (V.sm (A.a n) (A.D n) - V.sm (A.a (n+m)) (A.D (n+m))).nrm ≤ B0 := by
    simp only [V.nrm_le, V.sub_x, V.sub_y, B0] at *; omega
  clear q1 q2 c1 c2
  have hne := A.D_ne hs n
  have hnr := A.D_nrm hs n
  have hw : ∀ j, j < A.L n → b s (A.e n + j) = b s (A.e (n+m) + j) := fun j hj => (A.same n j hj).symm
  have hDL : A.D (n+m) = p s (A.e (n+m) + A.L n) - p s (A.e (n+m)) := by rw [D, A.Lp]
  have hD : A.D (n+m) = A.D n := by
    have bad : (A.D n).x * (A.D (n+m)).x + (A.D n).y * (A.D (n+m)).y ≤ 0 → False := by
      intro hdot
      have := dot_bound (x := A.a n) hne hnr bd (by
        have h1 : 0 ≤ (A.a (n+m) : Int) * -((A.D n).x * (A.D (n+m)).x + (A.D n).y * (A.D (n+m)).y) :=
          Int.mul_nonneg (by omega) (by omega)
        have h2 : (A.D n).x * (V.sm (A.a n) (A.D n) - V.sm (A.a (n+m)) (A.D (n+m))).x
          + (A.D n).y * (V.sm (A.a n) (A.D n) - V.sm (A.a (n+m)) (A.D (n+m))).y
          = (A.a n : Int) * ((A.D n).x * (A.D n).x + (A.D n).y * (A.D n).y)
            + (A.a (n+m) : Int) * -((A.D n).x * (A.D (n+m)).x + (A.D n).y * (A.D (n+m)).y) := by
          simp only [V.sub_x, V.sub_y, V.sm_x, V.sm_y]; grind
        omega)
      omega
    rcases turnRel (U_d hs (A.e n)) (U_d hs (A.e (n+m))) with h | h | h | h
    · have := (shift s h.symm (A.L n) hw).2
      rw [hDL, this, D]; vomega
    · exfalso; apply bad
      have := (shift_rot s (tv true) (by intro c v; cases c <;> simp [tv]) (by intro v w; simp [tv, V.eq_iff]; omega)
        (by simp [tv, V.eq_iff]) h (A.L n) hw).2
      rw [hDL, this, ← D]; simp only [tv, if_true]; apply Int.le_of_eq; grind
    · exfalso; apply bad
      have := (shift_rot s (tv false) (by intro c v; cases c <;> simp [tv]) (by intro v w; simp [tv, V.eq_iff]; omega)
        (by simp [tv, V.eq_iff]) h (A.L n) hw).2
      rw [hDL, this, ← D]; simp only [tv]; apply Int.le_of_eq; simp; grind
    · exfalso; apply bad
      have := (shift_rot s (fun v => tv true (tv true v)) (by intro c v; cases c <;> simp [tv])
        (by intro v w; simp [tv, V.eq_iff]; omega) (by simp [tv, V.eq_iff]) h (A.L n) hw).2
      rw [hDL, this, ← D]; simp only [tv, if_true]
      have a1 : 0 ≤ (A.D n).x * (A.D n).x := by
        rcases Int.le_total 0 (A.D n).x with g | g
        · exact Int.mul_nonneg g g
        · exact Int.mul_nonneg_of_nonpos_of_nonpos g g
      have a2 : 0 ≤ (A.D n).y * (A.D n).y := by
        rcases Int.le_total 0 (A.D n).y with g | g
        · exact Int.mul_nonneg g g
        · exact Int.mul_nonneg_of_nonpos_of_nonpos g g
      rw [Int.mul_neg, Int.mul_neg]; omega
  rw [hD] at bd
  refine ⟨hD, ?_, ?_⟩
  · rcases Nat.le_total (A.a (n+m)) (A.a n) with g | g
    · omega
    · have := dot_bound (x := A.a (n+m) - A.a n) (v := V.sm (A.a (n+m) - A.a n : Nat) (A.D n)) (B := B0) hne hnr
        (by simp only [V.nrm_le, V.sub_x, V.sub_y, V.sm_x, V.sm_y, Int.natCast_sub g, Int.sub_mul] at *; omega)
        (dot_self _ _)
      omega
  · rcases Nat.le_total (A.a n) (A.a (n+m)) with g | g
    · omega
    · have := dot_bound (x := A.a n - A.a (n+m)) (v := V.sm (A.a n - A.a (n+m) : Nat) (A.D n)) (B := B0) hne hnr
        (by simp only [V.nrm_le, V.sub_x, V.sub_y, V.sm_x, V.sm_y, Int.natCast_sub g, Int.sub_mul] at *; omega)
        (dot_self _ _)
      omega

theorem close_r (n : Nat) : ∀ r, (p s (A.S (n + r*m)) - p s (A.S n)).nrm ≤ r * A.C
  | 0 => by simp [V.nrm]
  | r+1 => by
    have h1 := close_r n r
    have h2 := A.close (n + r*m)
    rw [show n + r*m + m = n + (r+1)*m by rw [Nat.succ_mul]; omega] at h2
    rw [Nat.succ_mul r A.C]
    vomega

/-- （＊）: 種類が隣の2つの部分がどちらも踏むマスは、間の角の近くにしかない -/
theorem star (hs : Unit4 s) (B : Nat) : ∃ M, ∀ j j' t v,
    (A.D j' = A.D (j+1)) → (p s (A.S (j+1)) - p s (A.S j')).nrm ≤ B →
    A.S j ≤ t → t ≤ A.S (j+1) → A.S j' ≤ v → v ≤ A.S (j'+1) → p s t = p s v →
    A.S (j+1) ≤ t + M ∧ v ≤ A.S j' + M := by
  let B1 := B + 2 * (A.ℓ + A.Lm)
  let X := 2 * (A.Lm * B1)
  refine ⟨A.ℓ + (X+1) * A.Lm, fun j j' t v hd hc h1 h2 h3 h4 he => ?_⟩
  obtain ⟨_, y, _, _, a3, _, a5⟩ := A.locate hs j t h1 h2
  obtain ⟨x, _, _, a2, _, a4, _⟩ := A.locate hs j' v h3 h4
  rw [hd] at a2
  have hv : (V.sm y (A.D j) + V.sm x (A.D (j+1))).nrm ≤ B1 := by
    rw [he] at a3
    simp only [V.nrm_le, V.sub_x, V.sub_y, V.add_x, V.add_y, B1] at *; omega
  have b1 := no_cancel (A.D_ne hs j) (A.D_nrm hs j) (A.D_nrm hs (j+1)) (A.opp j) hv rfl
  have b2 := no_cancel (x := x) (y := y) (A.D_ne hs (j+1)) (A.D_nrm hs (j+1)) (A.D_nrm hs j) (fun h => A.opp j h.symm) hv
    (by simp only [V.eq_iff, V.add_x, V.add_y]; constructor <;> omega)
  have c1 : y * A.Lm ≤ (X+1) * A.Lm := Nat.mul_le_mul_right _ (by omega)
  have c2 : (x+1) * A.Lm ≤ (X+1) * A.Lm := Nat.mul_le_mul_right _ (by omega)
  constructor <;> omega

theorem D_r (hD : ∀ n, A.D (n+m) = A.D n) (n : Nat) : ∀ r, A.D (n + r*m) = A.D n
  | 0 => by simp
  | r+1 => by rw [Nat.succ_mul, ← Nat.add_assoc, hD]; exact D_r hD n r

/-- 十分先では部分は長い -/
theorem long (B : Nat) : ∃ N, ∀ n, N ≤ n → A.S n + B ≤ A.S (n+1) := by
  obtain ⟨N, hN⟩ := A.inf B
  refine ⟨N, fun n hn => ?_⟩
  have := A.S1 n; have := A.e1 n; have := Nat.mul_le_mul (hN n hn) (A.L0 n); omega

/-- 補題B: 角の近くで読む色は、`q` 周前までの同じ角の近くの跡だけで決まる -/
theorem lemmaB (hs : Unit4 s) (hD : ∀ n, A.D (n+m) = A.D n) : ∃ q, ∀ ρ, ∃ M N, ∀ n, N ≤ n → ∀ t,
    t ≤ A.S n + ρ → A.S n ≤ t + ρ → s.black (p s t).x (p s t).y = false ∧
    ∀ v, v < t → p s v = p s t → ∃ r n', r ≤ q ∧ n' + r*m = n ∧ v ≤ A.S n' + M ∧ A.S n' ≤ v + M := by
  obtain ⟨q, N1, hr⟩ := A.reads
  refine ⟨q, fun ρ => ?_⟩
  obtain ⟨M2, hstar⟩ := A.star hs (q * A.C)
  let F := A.ℓ + (2 * (A.Lm * (A.ℓ + A.Lm + (ρ + q * A.C))) + 1) * A.Lm
  obtain ⟨N2, hlong⟩ := A.long (ρ + M2 + 1)
  refine ⟨F, N1 + N2 + 1, fun n hn t h1 h2 => ?_⟩
  have l1 := hlong n (by omega)
  have l2 := hlong (n-1) (by omega)
  rw [show n-1+1 = n by omega] at l2
  have hpt := p_near' hs h1 h2
  have clos : ∀ r n0 n1, r ≤ q → n0 + r*m = n1 → (p s (A.S n1) - p s (A.S n0)).nrm ≤ q * A.C := by
    intro r n0 n1 g1 g2
    have := A.close_r n0 r; rw [g2] at this
    exact Nat.le_trans this (Nat.mul_le_mul_right _ g1)
  by_cases ht : A.S n ≤ t
  · obtain ⟨w, hv⟩ := hr n (by omega) t ht (by omega)
    refine ⟨w, fun v hvt e => ?_⟩
    obtain ⟨n', r, k1, k2, k3, k4⟩ := hv v hvt e
    rcases k4 with k4 | k4 | k4
    · have c := clos r n' n k3 k4
      have := A.near_start hs (ρ + q * A.C) n' v k1 (by omega) (by rw [e]; exact V.tri hpt c)
      exact ⟨r, n', k3, k4, by omega, by omega⟩
    · exfalso
      have c := clos r n' (n+1) k3 k4
      have := (hstar n n' t v (by rw [← k4, A.D_r hD]) c ht (by omega) k1 (by omega) e.symm).1
      omega
    · have c := clos r (n'+1) n k3 (by omega)
      have := A.near_end hs (ρ + q * A.C) n' v k1 (by omega) (by rw [e]; exact V.comm (V.tri hpt c))
      exact ⟨r, n'+1, k3, by omega, by omega, by omega⟩
  · obtain ⟨w, hv⟩ := hr (n-1) (by omega) t (by omega) (by rw [show n-1+1 = n by omega]; omega)
    refine ⟨w, fun v hvt e => ?_⟩
    obtain ⟨n', r, k1, k2, k3, k4⟩ := hv v hvt e
    rcases k4 with k4 | k4 | k4
    · have c := clos r (n'+1) n k3 (by omega)
      have := A.near_end hs (ρ + q * A.C) n' v k1 (by omega) (by rw [e]; exact V.comm (V.tri hpt c))
      exact ⟨r, n'+1, k3, by omega, by omega, by omega⟩
    · have k4 : n' + r*m = n := by omega
      have c := clos r n' n k3 k4
      have := A.near_start hs (ρ + q * A.C) n' v k1 (by omega) (by rw [e]; exact V.tri hpt c)
      exact ⟨r, n', k3, k4, by omega, by omega⟩
    · exfalso
      have k5 : n'+1 + r*m = n-1 := by omega
      have c := clos r (n'+1) (n-1) k3 k5
      have := (hstar n' (n-1) v t (by rw [← k5, A.D_r hD]) (V.comm c) k1 (by omega) (by omega)
        (by rw [show n-1+1 = n by omega]; omega) e).2
      omega

end Raw
end Thm12
