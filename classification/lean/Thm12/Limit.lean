import Thm12.Couple
/-
定理12のLean化 7: 状態の周期性から R(t)/√t の収束まで (付録D.7)
-/
namespace Thm12

/-! ## 数の列の補題 -/

/-- `G` が2次式で、`G J ≤ t ≤ G (J+1)` の間の `R t` が `J ρ` から有界の範囲なら、`R²/t → 2ρ²/Λ` -/
theorem quad_limit (R G : Nat → Nat) (ρ Λ c : Nat) (β γ : Int) (hΛ : 0 < Λ)
    (hG : ∀ J : Nat, 2 * (G J : Int) = Λ * ((J:Int) * J) + β * J + γ)
    (hR : ∀ J t, G J ≤ t → t ≤ G (J+1) → R t ≤ J*ρ + c ∧ J*ρ ≤ R t + c)
    (cover : ∀ t, G 0 ≤ t → ∃ J, G J ≤ t ∧ t < G (J+1)) (mono : ∀ i j, i ≤ j → G i ≤ G j) (q : Nat) :
    ∃ T, ∀ t, T ≤ t → ((Λ : Int) * (R t : Int)^2 - ((2 * (ρ*ρ) : Nat) : Int) * t).natAbs * q ≤ t := by
  obtain ⟨bb, hbb⟩ : ∃ bb : Nat, bb = β.natAbs + γ.natAbs := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c4 : Nat, c4 = Λ * (2*(ρ*c) + c*c) + (ρ*ρ) * (2*Λ + bb) := ⟨_, rfl⟩
  refine ⟨G (4*(c4*q) + bb + 1), fun t ht => ?_⟩
  obtain ⟨J, hJ1, hJ2⟩ := cover t (Nat.le_trans (mono _ _ (Nat.zero_le _)) ht)
  have hJ : 4*(c4*q) + bb + 1 ≤ J := by
    rcases Nat.lt_or_ge J (4*(c4*q) + bb + 1) with h | h
    · have := mono _ _ (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
    · exact h
  obtain ⟨r1, r2⟩ := hR J t hJ1 (Nat.le_of_lt hJ2)
  have g1 := hG J; have g2 := hG (J+1)
  -- 誤差の2つの部分
  obtain ⟨δ, hδ⟩ : ∃ δ : Int, δ = (R t : Int) - J*ρ := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : Int, ε = 2*(t:Int) - Λ * ((J:Int)*J) := ⟨_, rfl⟩
  have hδ' : δ.natAbs ≤ c := by
    have : ((J*ρ : Nat) : Int) = (J:Int)*ρ := Int.natCast_mul _ _
    omega
  have hβ1 : (β * J).natAbs ≤ β.natAbs * J := by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_refl _
  have hbJ : bb * J = β.natAbs * J + γ.natAbs * J := by rw [hbb, Nat.add_mul]
  have hγJ : γ.natAbs * 1 ≤ γ.natAbs * J := Nat.mul_le_mul_left _ (by omega)
  have hε' : ε.natAbs ≤ (2*Λ + bb) * (J+1) := by
    have e1 : (Λ:Int) * (((J+1:Nat):Int) * ((J+1:Nat):Int)) = Λ * ((J:Int)*J) + 2*(Λ*J) + Λ := by
      rw [Int.natCast_succ]; grind
    have e2 : β * ((J+1:Nat):Int) = β * J + β := by rw [Int.natCast_succ]; grind
    have e3 : (2*Λ + bb) * (J+1) = 2*(Λ*J) + 2*Λ + bb*J + bb := by grind
    have e4 : ((Λ*J:Nat):Int) = (Λ:Int)*J := Int.natCast_mul _ _
    rw [e1, e2] at g2
    rw [e3]
    omega
  have key : (Λ : Int) * (R t : Int)^2 - ((2 * (ρ*ρ) : Nat) : Int) * t
      = Λ * (2*((J:Int)*(ρ*δ)) + δ*δ) - ((ρ*ρ : Nat):Int) * ε := by
    have : (R t : Int) = J*ρ + δ := by omega
    rw [this, hε]
    push_cast
    grind
  have b1 : (Λ * (2*((J:Int)*(ρ*δ)) + δ*δ)).natAbs ≤ Λ * (2*(ρ*c) + c*c) * (J+1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have k1 : ((J:Int)*(ρ*δ)).natAbs ≤ J*(ρ*c) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hδ')
    have k2 : (δ*δ).natAbs ≤ c*c := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hδ' hδ'
    have k3 : (2*(ρ*c) + c*c) * (J+1) = 2*(J*(ρ*c)) + c*c*J + 2*(ρ*c) + c*c := by grind
    rw [k3]
    generalize (J:Int)*(ρ*δ) = α at *
    generalize δ*δ = α' at *
    omega
  have b2 : (((ρ*ρ : Nat):Int) * ε).natAbs ≤ ρ*ρ * (2*Λ+bb) * (J+1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc (ρ*ρ)]
    exact Nat.mul_le_mul_left _ hε'
  have b3 : ((Λ : Int) * (R t : Int)^2 - ((2 * (ρ*ρ) : Nat) : Int) * t).natAbs ≤ c4 * (J+1) := by
    rw [key, hc4, Nat.add_mul]
    generalize Λ * (2*((J:Int)*(ρ*δ)) + δ*δ) = α at *
    generalize ((ρ*ρ : Nat):Int) * ε = α' at *
    omega
  have b4 := Nat.mul_le_mul_right q b3
  refine Nat.le_trans b4 ?_
  -- c4 (J+1) q ≤ t
  have d1 : (4*(c4*q) + bb + 1) * J ≤ J * J := Nat.mul_le_mul_right _ hJ
  have d2 : 1 * (J*J) ≤ Λ * (J*J) := Nat.mul_le_mul_right _ hΛ
  have d3 : (4*(c4*q) + bb + 1) * J = 4*(c4*q*J) + bb*J + J := by grind
  have d4 : c4*(J+1)*q = c4*q*J + c4*q := by grind
  have d5 : ((Λ*(J*J) : Nat) : Int) = (Λ:Int) * ((J:Int)*J) := by push_cast; rfl
  have d6 : c4*q*1 ≤ c4*q*J := Nat.mul_le_mul_left _ (by omega)
  rw [d4]
  omega

/-- 2階の差が周期的な列は、`P` 個おきに2次式になる -/
theorem second_diff (G : Nat → Int) (m P p0 : Nat) (hP : P = p0*m)
    (h : ∀ n, G (n+m+1+P) + G (n+m) + G (n+1) + G (n+P) = G (n+m+1) + G (n+m+P) + G (n+1+P) + G n) :
    ∃ Λ : Int, ∀ n, G (n+P+P) - G (n+P) = G (n+P) - G n + Λ := by
  have e1 : ∀ r n, G (n+r*m+1+P) - G (n+r*m+1) - (G (n+r*m+P) - G (n+r*m)) =
      G (n+1+P) - G (n+1) - (G (n+P) - G n) := by
    intro r
    induction r with
    | zero => intro n; simp
    | succ r ih =>
      intro n
      have a := h (n+r*m); have b := ih n
      rw [show n+(r+1)*m = n+r*m+m by rw [Nat.succ_mul]; omega]; omega
  refine ⟨G (0+P+P) - G (0+P) - (G (0+P) - G 0), fun n => ?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    have := e1 p0 n
    rw [← hP] at this
    rw [show n+P+1+P = n+1+P+P by omega, show n+P+1 = n+1+P by omega] at this
    omega

theorem conv {q d : Int} {x a : Nat} (h : x ≤ a) {B : Nat} (h1 : q.natAbs ≤ B) (h2 : (q + a*d).natAbs ≤ B) :
    (q + x*d).natAbs ≤ B := by
  have hx : (x:Int) ≤ a := by omega
  rcases Int.le_total 0 d with g | g
  · have a1 : 0 ≤ (x:Int)*d := Int.mul_nonneg (by omega) g
    have a2 := Int.mul_le_mul_of_nonneg_right hx g
    omega
  · have a1 := Int.mul_le_mul_of_nonpos_right hx g
    have a2 := Int.mul_le_mul_of_nonpos_right (show (0:Int) ≤ x by omega) g
    omega

theorem convV {q D : V} {x a B : Nat} (h : x ≤ a) (h1 : q.nrm ≤ B) (h2 : (q + V.sm a D).nrm ≤ B) :
    (q + V.sm x D).nrm ≤ B := by
  have cx := conv (q := q.x) (d := D.x) h (B := B) (by simp only [V.nrm] at h1; omega)
    (by simp only [V.nrm, V.add_x, V.add_y, V.sm_x, V.sm_y] at h2; omega)
  have cy := conv (q := q.y) (d := D.y) h (B := B) (by simp only [V.nrm] at h1; omega)
    (by simp only [V.nrm, V.add_x, V.add_y, V.sm_x, V.sm_y] at h2; omega)
  simp only [V.nrm, V.add_x, V.add_y, V.sm_x, V.sm_y]; omega

theorem nrm_lower {u v w : V} (h : u = v + w) (o : V) : w.nrm ≤ (u - o).nrm + (v - o).nrm := by
  rw [h, V.nrm_le]
  have h1 := V.nrm_le.1 (Nat.le_refl (v + w - o).nrm)
  have h2 := V.nrm_le.1 (Nat.le_refl (v - o).nrm)
  simp only [V.add_x, V.add_y, V.sub_x, V.sub_y] at h1 h2
  omega

/-- 始点側と終点側のずれをまとめる -/
theorem conv_end {g0 g1 o u u' t D : V} {x a B K : Nat} (h : x ≤ a) (b1 : (g0 - o).nrm ≤ B) (b2 : (g1 - o).nrm ≤ B)
    (n1 : (u - g0).nrm ≤ K) (n2 : (u' - g0).nrm ≤ K) (w1 : t = u + V.sm x D) (w2 : g1 = u' + V.sm a D) :
    (t - o).nrm ≤ B + 3 * K := by
  have k : (g0 - o + V.sm a D).nrm ≤ B + K := by
    rw [w2] at b2; clear w1 w2 b1 n1; generalize V.sm a D = Y at *; vomega
  have := convV (q := g0 - o) (D := D) h (B := B + K) (by omega) k
  rw [w1]; clear w1 w2 k b1 b2 n2; generalize V.sm x D = X at *; vomega

namespace Frame
variable {s : State} {m : Nat} (F : Frame s m)

/-- 状態はいつか周期的になる -/
theorem periodic (hs : Unit4 s) : ∃ p0 P n0, P = p0*m ∧ 0 < P ∧ m ≤ n0 ∧ ∀ n, n0 ≤ n → F.σ n = F.σ (n+P) ∧
    F.g (n+P) + F.g (n-1) + F.g (n-m) + F.g (n-1-m+P) = F.g n + F.g (n-1+P) + F.g (n-m+P) + F.g (n-1-m) := by
  have hm := F.hm
  obtain ⟨N, hC⟩ := F.lemmaC
  obtain ⟨C, hclose⟩ := F.close
  let l : List (List Bool × V × V × Nat) :=
    (tuples [true,false] (F.K1+F.Lm)).flatMap fun w => units.flatMap fun u => (box C).flatMap fun v =>
      (List.range F.Lm).map fun r => (w, u, v, r)
  have hl : ∀ n, m ≤ n → F.σ n ∈ l := by
    intro n hn
    simp only [l, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨_, turns_mem s (F.g n) _, _, mem_units (U_d hs (F.g n)), _, mem_box (C := C) (v := p s (F.g n) - p s (F.g (n-m))) ?_,
      _, ?_, rfl⟩
    · have := hclose (n-m); rwa [show n-m+m = n by omega] at this
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (F.L0 _)) (F.L1 _)
  obtain ⟨i, j, hij, hf⟩ := pigeon _ (tuples l ((F.q+2)*m))
    (fun k => (List.range ((F.q+2)*m)).map fun j => F.σ (N+m+k*m+j)) (Nat.le_refl _) (fun k => by
      have := mem_tuples l ((List.range ((F.q+2)*m)).map fun j => F.σ (N+m+k*m+j)) (fun c hc => by
        rw [List.mem_map] at hc
        obtain ⟨a, _, ha⟩ := hc
        rw [← ha]; exact hl _ (by omega))
      rwa [List.length_map, List.length_range] at this)
  have hfj : ∀ x, x < (F.q+2)*m → F.σ (N+m+i*m+x) = F.σ (N+m+i*m+x+(j-i)*m) := by
    intro x hx
    have h1 := List.map_inj_left.1 hf x (List.mem_range.2 hx)
    rw [h1]; congr 1
    have : j*m = i*m + (j-i)*m := by rw [← Nat.add_mul]; congr 1; omega
    omega
  have all : ∀ n, N+m+i*m ≤ n → F.σ n = F.σ (n+(j-i)*m) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      by_cases h : n < N+m+i*m+(F.q+2)*m
      · have := hfj (n-(N+m+i*m)) (by omega)
        rwa [show N+m+i*m+(n-(N+m+i*m)) = n by omega] at this
      · exact (hC (j-i) _ n rfl (by omega) (fun k h1 h2 => ih k h1 (by omega))).1
  refine ⟨j-i, _, N+m+i*m+(F.q+2)*m, rfl, Nat.mul_pos (by omega) hm, by omega, fun n hn => ?_⟩
  exact hC (j-i) _ n rfl (by omega) (fun k h1 h2 => all k (by omega))

/-- 部分の途中の位置は、両端の角より遠くへは有界しか出ない -/
theorem between (hs : Unit4 s) (n t B : Nat) (h1 : F.g n ≤ t) (h2 : t ≤ F.g (n+1))
    (b1 : (p s (F.g n) - p s 0).nrm ≤ B) (b2 : (p s (F.g (n+1)) - p s 0).nrm ≤ B) :
    (p s t - p s 0).nrm ≤ B + 3 * (F.K1 + F.Lm) := by
  have hL := F.L0 n; have hLm := F.L1 n
  by_cases h : t < F.g n + F.K1
  · have := p_near' hs (t := t) (u := F.g n) (n := F.K1) (by omega) (by omega)
    exact Nat.le_trans (V.tri this b1) (by omega)
  · -- t = g n + K1 + r + x L, g (n+1) = g n + K1 + r' + a L
    have e1 := Nat.mod_add_div (t - F.g n - F.K1) (F.L n)
    have e2 := Nat.mod_add_div (F.g (n+1) - F.g n - F.K1) (F.L n)
    have r1 := Nat.mod_lt (t - F.g n - F.K1) hL
    have r2 := Nat.mod_lt (F.g (n+1) - F.g n - F.K1) hL
    have hxa : (t - F.g n - F.K1) / F.L n ≤ (F.g (n+1) - F.g n - F.K1) / F.L n := Nat.div_le_div_right (by omega)
    generalize (t - F.g n - F.K1) / F.L n = x at *
    generalize (F.g (n+1) - F.g n - F.K1) / F.L n = a at *
    generalize (t - F.g n - F.K1) % F.L n = r at *
    generalize (F.g (n+1) - F.g n - F.K1) % F.L n = r' at *
    rw [Nat.mul_comm] at e1 e2
    have lg := F.long n
    have w1 := (F.wall n (F.g n + F.K1 + r) (by omega) x (by omega)).2.2
    have w2 := (F.wall n (F.g n + F.K1 + r') (by omega) a (by omega)).2.2
    rw [show F.g n + F.K1 + r + x * F.L n = t by omega] at w1
    rw [show F.g n + F.K1 + r' + a * F.L n = F.g (n+1) by omega] at w2
    have n1 := p_near' hs (t := F.g n + F.K1 + r) (u := F.g n) (n := F.K1 + F.Lm) (by omega) (by omega)
    have n2 := p_near' hs (t := F.g n + F.K1 + r') (u := F.g n) (n := F.K1 + F.Lm) (by omega) (by omega)
    exact conv_end hxa b1 b2 n1 n2 w1 w2

set_option maxHeartbeats 1000000 in
include F in
/-- **壁が残る場合の結論** -/
theorem sqrt_limit (hs : Unit4 s) : SqrtLimit s := by
  have hm := F.hm
  obtain ⟨p0, P, n0, hP, hP0, hn0, hper⟩ := F.periodic hs
  -- n0 から先の番号で書き直す
  obtain ⟨G, hG⟩ : ∃ G : Nat → Nat, ∀ n, G n = F.g (n0+n) := ⟨_, fun _ => rfl⟩
  have Gm : ∀ i j, i ≤ j → G i ≤ G j := fun i j h => by rw [hG, hG]; exact F.g_mono (by omega)
  -- 時刻の2階の差
  obtain ⟨Λ, hΛ⟩ := second_diff (fun n => (G n : Int)) m P p0 hP (fun n => by
    have := (hper (n0+n+m+1) (by omega)).2
    rw [show n0+n+m+1-1 = n0+n+m by omega, show n0+n+m+1-m = n0+n+1 by omega, show n0+n+m-m = n0+n by omega] at this
    rw [hG, hG, hG, hG, hG, hG, hG, hG]
    simp only [← Nat.add_assoc]
    omega)
  have f1 : ∀ n (J : Nat), (G (n+J*P+P) : Int) - G (n+J*P) = G (n+P) - G n + J*Λ := by
    intro n J
    induction J with
    | zero => simp
    | succ J ih =>
      have := hΛ (n+J*P)
      rw [show n+(J+1)*P = n+J*P+P by rw [Nat.succ_mul]; omega, this, ih, Int.natCast_succ, Int.add_mul]; omega
  -- 時刻は2次式
  obtain ⟨β, hβ⟩ : ∃ β : Int, β = 2*((G P : Int) - G 0) - Λ := ⟨_, rfl⟩
  have f2 : ∀ J : Nat, 2 * (G (J*P) : Int) = Λ * ((J:Int)*J) + β*J + 2*(G 0 : Int) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have := f1 0 J
      simp only [Nat.zero_add] at this
      rw [show (J+1)*P = J*P+P by rw [Nat.succ_mul], Int.natCast_succ]
      have e : Λ * (((J:Int)+1)*((J:Int)+1)) + β*((J:Int)+1) = Λ*((J:Int)*J) + β*J + 2*(J*Λ) + Λ + β := by grind
      rw [e]; omega
  have hΛ0 : 0 < Λ := by
    rcases Int.lt_or_le 0 Λ with h | h
    · exact h
    · exfalso
      obtain ⟨N, hN⟩ := F.inf (G P + 1)
      have a1 := f1 0 N
      simp only [Nat.zero_add] at a1
      have a2 := hN (n0+N*P) (by have := Nat.mul_le_mul_left N hP0; omega)
      have a3 := Gm (N*P+1) (N*P+P) (by omega)
      have a4 : (N:Int)*Λ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h
      rw [hG (N*P+1)] at a3
      have a5 := hG (N*P)
      rw [← Nat.add_assoc] at a3
      omega
  -- 角の位置は1次式
  have pg : ∀ n, p s (G (n+m)) - p s (G n) = p s (G (n+m+P)) - p s (G (n+P)) := by
    intro n
    have := congrArg (fun z => z.2.2.1) (hper (n0+n+m) (by omega)).1
    simp only [σ] at this
    rw [show n0+n+m-m = n0+n by omega, show n0+n+m+P-m = n0+n+P by omega] at this
    simp only [hG, ← Nat.add_assoc]; exact this
  have wr : ∀ r n, p s (G (n+r*m+P)) - p s (G (n+r*m)) = p s (G (n+P)) - p s (G n) := by
    intro r
    induction r with
    | zero => intro n; simp
    | succ r ih =>
      intro n
      have a := pg (n+r*m); have b := ih n
      rw [show n+(r+1)*m = n+r*m+m by rw [Nat.succ_mul]; omega]; vomega
  have wP : ∀ n, p s (G (n+P+P)) - p s (G (n+P)) = p s (G (n+P)) - p s (G n) := fun n => by
    have := wr p0 n; rwa [← hP] at this
  have w1 : ∀ n (J : Nat), p s (G (n+J*P+P)) - p s (G (n+J*P)) = p s (G (n+P)) - p s (G n) := by
    intro n J
    induction J with
    | zero => simp
    | succ J ih => rw [show n+(J+1)*P = n+J*P+P by rw [Nat.succ_mul]; omega, wP, ih]
  have w2 : ∀ n (J : Nat), p s (G (n+J*P)) = p s (G n) + V.sm J (p s (G (n+P)) - p s (G n)) := by
    intro n J
    induction J with
    | zero => simp [V.eq_iff]
    | succ J ih =>
      have := w1 n J
      rw [show n+(J+1)*P = n+J*P+P by rw [Nat.succ_mul]; omega]
      simp only [V.eq_iff, V.add_x, V.add_y, V.sub_x, V.sub_y, V.sm_x, V.sm_y, Int.natCast_succ, Int.add_mul] at *
      omega
  have smn : ∀ (J : Nat) (v : V), (V.sm J v).nrm = J * v.nrm := by
    intro J v
    simp only [V.nrm, V.sm_x, V.sm_y, Int.natAbs_mul, Int.natAbs_natCast]
    rw [Nat.mul_max_mul_left]
  -- いちばん速い角
  obtain ⟨i0, hi0, hmax⟩ := max_index (fun n => (p s (G (n+P)) - p s (G n)).nrm) P hP0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (p s (G (i0+P)) - p s (G i0)).nrm := ⟨_, rfl⟩
  rw [← hρ] at hmax
  obtain ⟨c0, hc0⟩ := bound_index (fun n => (p s (G n) - p s 0).nrm) P
  -- 上から
  have upc : ∀ J n, n ≤ J*P → (p s (G n) - p s 0).nrm ≤ c0 + J*ρ := by
    intro J n hn
    have e := Nat.mod_add_div n P
    have hlt := Nat.mod_lt n hP0
    have hd : n / P ≤ J := by
      have := Nat.div_le_div_right (c := P) hn; rwa [Nat.mul_div_cancel _ hP0] at this
    rw [Nat.mul_comm] at e
    have a1 := w2 (n%P) (n/P)
    rw [e] at a1
    have a2 := hc0 (n%P) hlt
    have a3 : (V.sm (n/P : Nat) (p s (G (n%P+P)) - p s (G (n%P)))).nrm ≤ J*ρ := by
      rw [smn]; exact Nat.mul_le_mul hd (hmax _ hlt)
    vomega
  have up : ∀ J t, t ≤ G (J*P) → (p s t - p s 0).nrm ≤ (G 0 + c0 + 3*(F.K1+F.Lm)) + J*ρ := by
    intro J t ht
    by_cases h : t ≤ G 0
    · have := p_near' hs (t := t) (u := 0) (n := G 0) (by omega) (by omega)
      exact Nat.le_trans this (by omega)
    · obtain ⟨n, k1, k2⟩ := least (fun n => t ≤ G n) ⟨_, ht⟩
      have hn : n ≠ 0 := fun e => by subst e; exact h k1
      have hnJ : n ≤ J*P := by
        rcases Nat.lt_or_ge (J*P) n with g | g
        · exact absurd ht (k2 _ g)
        · exact g
      have k3 := k2 (n-1) (by omega)
      have b1 := upc J (n-1) (by omega); have b2 := upc J n hnJ
      rw [hG] at k1 k3 b1 b2
      have := F.between hs (n0+(n-1)) t (c0+J*ρ) (by omega) (by rw [show n0+(n-1)+1 = n0+n by omega]; exact k1) b1
        (by rw [show n0+(n-1)+1 = n0+n by omega]; exact b2)
      omega
  obtain ⟨c, hc⟩ : ∃ c, c = (G 0 + c0 + 3*(F.K1+F.Lm)) + ρ := ⟨_, rfl⟩
  have hR : ∀ J t, G (J*P) ≤ t → t ≤ G ((J+1)*P) → R s t ≤ J*ρ + c ∧ J*ρ ≤ R s t + c := by
    intro J t h1 h2
    constructor
    · apply R_le
      intro u hu
      have := up (J+1) u (by omega)
      rw [Nat.succ_mul J ρ] at this
      rw [dist_eq]; omega
    · rcases Nat.eq_zero_or_pos J with h | h
      · subst h; omega
      · obtain ⟨K, hK⟩ : ∃ K, J = K+1 := ⟨J-1, by omega⟩
        subst hK
        have a1 := w2 i0 K
        have a2 := hc0 i0 hi0
        have a3 := smn K (p s (G (i0+P)) - p s (G i0))
        rw [← hρ] at a3
        have a4 : K*ρ ≤ (p s (G (i0+K*P)) - p s 0).nrm + c0 := by
          rw [← a3]; exact Nat.le_trans (nrm_lower a1 (p s 0)) (by omega)
        have a5 : G (i0+K*P) ≤ t := Nat.le_trans (Gm _ _ (by rw [Nat.succ_mul]; omega)) h1
        have a6 := dist_le_R s a5
        rw [dist_eq] at a6
        rw [Nat.succ_mul]; omega
  have cover : ∀ t, G (0*P) ≤ t → ∃ J, G (J*P) ≤ t ∧ t < G ((J+1)*P) := by
    intro t ht
    obtain ⟨J, k1, k2⟩ := least (fun J => t < G (J*P)) ⟨t+1, by
      have := F.g_ge (n0+(t+1)*P); rw [hG]
      have := Nat.mul_le_mul_left (t+1) hP0; omega⟩
    have hJ : J ≠ 0 := fun e => by subst e; omega
    have k3 := k2 (J-1) (by omega)
    refine ⟨J-1, by omega, ?_⟩; rw [show J-1+1 = J by omega]; exact k1
  -- ρ > 0
  have hρ0 : 0 < ρ := by
    rcases Nat.eq_zero_or_pos ρ with h | h
    · exfalso
      obtain ⟨t, ht⟩ := unbounded hs (c + G 0)
      by_cases g : t ≤ G 0
      · have := p_near' hs (t := t) (u := 0) (n := G 0) (by omega) (by omega)
        omega
      · obtain ⟨J, k1, k2⟩ := cover t (by simp; omega)
        have := (hR J t k1 (Nat.le_of_lt k2)).1
        have a6 := dist_le_R s (Nat.le_refl t)
        rw [dist_eq] at a6
        rw [h] at this; simp at this; omega
    · exact h
  refine ⟨2*(ρ*ρ), Λ.toNat, Nat.mul_pos (by omega) (Nat.mul_pos hρ0 hρ0), by omega, fun q => ?_⟩
  exact quad_limit (R s) (fun J => G (J*P)) ρ Λ.toNat c β (2*(G 0:Int)) (by omega)
    (fun J => by rw [f2 J, Int.toNat_of_nonneg (by omega)]) hR cover
    (fun i j h => Gm _ _ (Nat.mul_le_mul_right _ h)) q

end Frame
end Thm12
