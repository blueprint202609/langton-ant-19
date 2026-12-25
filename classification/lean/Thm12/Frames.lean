import Thm12.Limit
/-
定理12のLean化 8: 番号だけの形から角の印の形へ、分け方から番号だけの形へ (付録D.1とD.5)
-/
namespace Thm12

namespace Raw
variable {s : State} {m : Nat} (A : Raw s m)

/-- 壁の向きが周によらず、部分が十分長ければ、角の印でまとめられる -/
theorem frame (hs : Unit4 s) (hD : ∀ n, A.D (n+m) = A.D n) (B : Nat)
    (hB : ∀ n, A.a (n+m) ≤ A.a n + B ∧ A.a n ≤ A.a (n+m) + B)
    (hlong : ∀ n, A.S n + (A.ℓ + A.Lm + 2*A.K0 + 1) ≤ A.S (n+1)) : Nonempty (Frame s m) := by
  -- 周期が初めて破れる所
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice (fun n => least _ (A.brk n))
  have hz1 : ∀ n, z n ≤ A.K0 := fun n => (hz n).1.1
  have hz2 : ∀ n, b s (A.S (n+1) + z n) ≠ b s (A.S (n+1) + z n - A.L n) := fun n => (hz n).1.2
  have hz3 : ∀ n y, y < z n → b s (A.S (n+1) + y) = b s (A.S (n+1) + y - A.L n) := fun n y hy =>
    Classical.byContradiction fun h => (hz n).2 y hy ⟨by have := hz1 n; omega, h⟩
  clear hz
  have perb : ∀ n t, A.e n ≤ t → t + A.L n < A.S (n+1) + z n → b s (t + A.L n) = b s t := by
    intro n t h1 h2
    by_cases h : t + A.L n < A.S (n+1)
    · exact A.perb n t h1 h
    · have := hz3 n (t + A.L n - A.S (n+1)) (by omega)
      rwa [show A.S (n+1) + (t + A.L n - A.S (n+1)) = t + A.L n by omega, show t + A.L n - A.L n = t by omega] at this
  have per : ∀ n t, A.e n ≤ t → t + A.L n ≤ A.S (n+1) + z n →
      d s (t + A.L n) = d s t ∧ p s (t + A.L n) = p s t + A.D n := by
    intro n t h1 h2
    have := shift s (A.perd n).symm (t - A.e n) (fun j hj => by
      have := perb n (A.e n + j) (by omega) (by omega)
      rw [show A.e n + A.L n + j = A.e n + j + A.L n by omega]; exact this.symm)
    rw [show A.e n + (t - A.e n) = t by omega, show A.e n + A.L n + (t - A.e n) = t + A.L n by omega] at this
    exact ⟨this.1.symm, this.2⟩
  obtain ⟨q, hq⟩ := A.lemmaB hs hD
  have e1 := A.e1; have e2 := A.e2; have L1 := A.L1; have S1 := A.S1
  have lenB : ∀ n, A.a (n+m) * A.L n ≤ A.a n * A.L n + B*A.Lm ∧ A.a n * A.L n ≤ A.a (n+m) * A.L n + B*A.Lm := by
    intro n
    have a1 := Nat.mul_le_mul_right (A.L n) (hB n).1
    have a2 := Nat.mul_le_mul_right (A.L n) (hB n).2
    have a3 := Nat.mul_le_mul_left B (L1 n)
    rw [Nat.add_mul] at a1 a2
    omega
  exact ⟨{
    g := fun n => A.S (n+1) + z n
    L := fun n => A.L (n+1)
    K1 := A.ℓ
    Lm := A.Lm
    E := B*A.Lm + 2*A.ℓ + 4*A.K0
    q := q
    hm := A.hm
    L0 := fun n => A.L0 _
    L1 := fun n => A.L1 _
    Lp := fun n => by have := A.Lp (n+1); rwa [show n+1+m = n+m+1 by omega] at this
    long := fun n => by have := hlong (n+1); have := hz1 n; have := L1 (n+1); omega
    perb := fun n t h1 h2 => perb (n+1) t (by have := e2 (n+1); omega) h2
    perd := fun n t h1 h2 => (per (n+1) t (by have := e2 (n+1); omega) h2).1
    brk := fun n => hz2 (n+1)
    Dp := fun n => by
      have a1 := hlong (n+1); have a2 := hz1 n; have a3 := L1 (n+1); have a4 := e2 (n+1)
      have b1 := hlong (n+m+1); have b2 := hz1 (n+m); have b3 := L1 (n+m+1); have b4 := e2 (n+m+1)
      have c1 := (per (n+1) (A.S (n+1) + z n + A.ℓ) (by omega) (by omega)).2
      have c2 := (per (n+m+1) (A.S (n+m+1) + z (n+m) + A.ℓ) (by omega) (by omega)).2
      have hL := A.Lp (n+1); have hDD := hD (n+1)
      rw [show n+1+m = n+m+1 by omega] at hL hDD
      rw [hL, hDD] at c2
      rw [c1, c2]; vomega
    inf := fun K => by
      obtain ⟨N, hN⟩ := A.long (K + A.K0)
      refine ⟨N, fun n hn => ?_⟩
      have := hN (n+1) (by omega); have := hz1 n; omega
    close := ⟨A.C + 2*A.K0, fun n => by
      have a1 := A.close (n+1); rw [show n+1+m = n+m+1 by omega] at a1
      have a2 := p_near' hs (t := A.S (n+1) + z n) (u := A.S (n+1)) (n := A.K0) (by have := hz1 n; omega) (by omega)
      have a3 := p_near' hs (t := A.S (n+m+1) + z (n+m)) (u := A.S (n+m+1)) (n := A.K0)
        (by have := hz1 (n+m); omega) (by omega)
      exact Nat.le_trans (V.tri a3 (V.tri a1 (V.comm a2))) (by omega)⟩
    len1 := fun n => by
      have a1 := (lenB (n+1)).1; have a2 := S1 (n+1); have a3 := S1 (n+m+1); have a4 := A.Lp (n+1)
      rw [show n+1+m = n+m+1 by omega] at a1 a4
      rw [a4] at a3
      have := hz1 n; have := hz1 (n+1); have := hz1 (n+m); have := hz1 (n+m+1)
      have := e1 (n+1); have := e2 (n+1); have := e1 (n+m+1); have := e2 (n+m+1)
      omega
    len2 := fun n => by
      have a1 := (lenB (n+1)).2; have a2 := S1 (n+1); have a3 := S1 (n+m+1); have a4 := A.Lp (n+1)
      rw [show n+1+m = n+m+1 by omega] at a1 a4
      rw [a4] at a3
      have := hz1 n; have := hz1 (n+1); have := hz1 (n+m); have := hz1 (n+m+1)
      have := e1 (n+1); have := e2 (n+1); have := e1 (n+m+1); have := e2 (n+m+1)
      omega
    reads := fun ρ => by
      obtain ⟨M, N, h⟩ := hq (ρ + A.K0)
      refine ⟨M + A.K0, N + q*m, fun n hn t h1 h2 => ?_⟩
      have := hz1 n
      obtain ⟨g1, g2⟩ := h (n+1) (by omega) t (by omega) (by omega)
      refine ⟨g1, fun v hv e => ?_⟩
      obtain ⟨r, n', k1, k2, k3, k4⟩ := g2 v hv e
      have hrm := Nat.mul_le_mul_right m k1
      have := hz1 (n'-1)
      refine ⟨r, n'-1, k1, by omega, ?_, ?_⟩ <;> rw [show n'-1+1 = n' by omega] <;> omega }⟩

include A in
/-- 番号だけの形からの結論 -/
theorem sqrt_limit (hs : Unit4 s) : SqrtLimit s := by
  obtain ⟨B, N1, h1⟩ := A.dir_const hs
  obtain ⟨N2, h2⟩ := A.long (A.ℓ + A.Lm + 2*A.K0 + 1)
  have sh : ∀ n, n + m + (N1+N2) = n + (N1+N2) + m := fun n => by omega
  obtain ⟨F⟩ := (A.shiftBy (N1+N2)).frame hs
    (fun n => by have := (h1 (n+(N1+N2)) (by omega)).1; rw [← sh] at this; exact this) B
    (fun n => by have := (h1 (n+(N1+N2)) (by omega)).2; rw [← sh] at this; exact this)
    (fun n => by
      have := h2 (n+(N1+N2)) (by omega)
      rw [show n+(N1+N2)+1 = n+1+(N1+N2) by omega] at this; exact this)
  exact F.sqrt_limit hs

end Raw

/-! ## 語から -/

/-- 本物の角では、左の壁の周期がどこかで破れる -/
theorem genuine_break {l u r : List Bool} (hl : l ≠ []) (h : Genuine l u r) :
    ∃ z : Nat, biinf l u r z ≠ biinf l u r ((z:Int) - l.length) := by
  apply Classical.byContradiction
  intro hno
  have hl0 : 0 < l.length := List.length_pos_iff.2 hl
  apply h
  refine ⟨l.length, hl0, fun z => ?_⟩
  by_cases hz : 0 ≤ z + l.length
  · have := Classical.byContradiction fun g => hno ⟨(z + l.length).toNat, g⟩
    rw [Int.toNat_of_nonneg hz] at this
    rw [this]; congr 1; omega
  · unfold biinf
    rw [if_pos (by omega), if_pos (by omega), Int.add_emod_right]

namespace Laps
variable {s : State} {m : Nat} (L : Laps s m)

theorem S_eq (n : Nat) : L.S (n+1) = L.e n + L.a n * (L.W (n % m)).length := by
  rw [L.succ, List.length_append, rep_length, e]; omega

theorem b_word (n x : Nat) (h : x < (L.u n).length + L.a n * (L.W (n % m)).length) :
    b s (L.S n + x) = (L.u n ++ rep (L.a n) (L.W (n % m))).getD x false := by
  have h1 := L.S_eq n; have h2 : L.e n = L.S n + (L.u n).length := rfl
  rw [← L.word n, turns_get _ _ _ _ (by omega)]

theorem b_u (n x : Nat) (h : x < (L.u n).length) : b s (L.S n + x) = (L.u n).getD x false := by
  rw [L.b_word n x (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem b_wall (n j : Nat) (h : j < L.a n * (L.W (n % m)).length) :
    b s (L.e n + j) = (L.W (n % m)).getD (j % (L.W (n % m)).length) false := by
  rw [e, Nat.add_assoc, L.b_word n _ (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left, rep_get _ _ _ h]

/-- 角の先の読みは、両側無限の列と一致する -/
theorem b_right (n z : Nat) (h : z < (L.u n).length + L.a n * (L.W (n % m)).length) (l : List Bool) :
    b s (L.S n + z) = biinf l (L.u n) (L.W (n % m)) z := by
  unfold biinf
  rw [if_neg (by omega)]
  by_cases hz : z < (L.u n).length
  · rw [if_pos (by omega), L.b_u n z hz, Int.toNat_natCast]
  · rw [if_neg (by omega)]
    have := L.b_wall n (z - (L.u n).length) (by omega)
    rw [e, show L.S n + (L.u n).length + (z - (L.u n).length) = L.S n + z by omega] at this
    rw [this]; congr 1
    rw [show ((z:Int) - ((L.u n).length : Int)) = ((z - (L.u n).length : Nat) : Int) by omega, ← Int.natCast_emod,
      Int.toNat_natCast]

theorem S_mono {i j : Nat} (h : i ≤ j) : L.S i ≤ L.S j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); have := L.succ j; omega

/-- 隣どうしの種類を、番号の差で書き直す -/
theorem near_index {q n n' : Nat} (hm : 0 < m) (h1 : n' ≤ n) (h2 : n ≤ n' + q*m) (h : Near m n n') :
    ∃ r, r ≤ q+1 ∧ (n' + r*m = n ∨ n' + r*m = n+1 ∨ n' + r*m + 1 = n) := by
  have key : ∀ x y, x ≤ y → y ≤ x + (q+1)*m → x % m = y % m → ∃ r, r ≤ q+1 ∧ x + r*m = y := by
    intro x y k1 k2 k3
    have e1 := Nat.mod_add_div x m; have e2 := Nat.mod_add_div y m
    have hd : x / m ≤ y / m := Nat.div_le_div_right k1
    refine ⟨y/m - x/m, ?_, ?_⟩
    · have : y / m ≤ (x + (q+1)*m) / m := Nat.div_le_div_right k2
      rw [Nat.add_mul_div_right _ _ hm] at this; omega
    · rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right m hd
      rw [Nat.mul_comm m] at e1 e2; omega
  have hq : (q+1)*m = q*m + m := Nat.succ_mul _ _
  by_cases e : n' = n
  · exact ⟨0, by omega, Or.inl (by omega)⟩
  · rcases h with h | h | h
    · obtain ⟨r, a, c⟩ := key n' n h1 (by omega) h; exact ⟨r, a, Or.inl c⟩
    · obtain ⟨r, a, c⟩ := key n' (n+1) (by omega) (by omega) h; exact ⟨r, a, Or.inr (Or.inl c)⟩
    · obtain ⟨r, a, c⟩ := key (n'+1) n (by omega) (by omega) h; exact ⟨r, a, Or.inr (Or.inr (by omega))⟩

/-- 6つの仮定から、番号だけの形へ -/
theorem raw (hm : 0 < m) (h1 : L.H1) (h2 : L.H2) (h3 : L.H3) (h4 : L.H4) (h5 : L.H5) (h6 : L.H6) :
    Nonempty (Raw s m) := by
  obtain ⟨l, hl⟩ := h1
  obtain ⟨ℓ, hℓ⟩ := len_bound l
  obtain ⟨Lm, hLm⟩ := bound_index (fun i => (L.W i).length) m
  obtain ⟨C, hC⟩ := h3
  obtain ⟨q, N4, h4⟩ := h4
  obtain ⟨N5, h5⟩ := h5
  obtain ⟨N6, h6⟩ := h6
  have hmod : ∀ n, n % m < m := fun n => Nat.mod_lt _ hm
  have hpos : ∀ n, 0 < (L.W (n % m)).length := fun n => List.length_pos_iff.2 (L.W_ne _ (hmod n))
  -- 破れる所の一様な上界
  obtain ⟨K0, hK0⟩ := list_bound
    (fun (x : Nat × List Bool × Nat) z => Genuine (L.W x.1) x.2.1 (L.W x.2.2) →
      biinf (L.W x.1) x.2.1 (L.W x.2.2) (z:Nat) ≠ biinf (L.W x.1) x.2.1 (L.W x.2.2) ((z:Int) - (L.W x.1).length))
    ((List.range m).flatMap fun i => l.flatMap fun u => (List.range m).map fun i' => (i, u, i')) (fun x hx => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, u, _, i', _, rfl⟩ := hx
      by_cases hg : Genuine (L.W i) u (L.W i')
      · obtain ⟨z, hz⟩ := genuine_break (L.W_ne i hi) hg; exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h => absurd h hg⟩)
  obtain ⟨N2, h2⟩ := h2 (K0+2)
  obtain ⟨N, hN⟩ : ∃ N, N = N2 + N5 + N6 := ⟨_, rfl⟩
  have bn : ∀ n, K0 + 2 ≤ L.a (n+N) := fun n => h2 _ (by omega)
  have aL : ∀ n k, k ≤ L.a (n+N) → k * (L.W ((n+N) % m)).length ≤ L.a (n+N) * (L.W ((n+N) % m)).length :=
    fun n k h => Nat.mul_le_mul_right _ h
  have modm : ∀ n, (n+m+N) % m = (n+N) % m := fun n => by
    rw [show n+m+N = n+N+m by omega, Nat.add_mod_right]
  have eS : ∀ n, L.e n = L.S n + (L.u n).length := fun _ => rfl
  exact ⟨{
    S := fun n => L.S (n+N)
    e := fun n => L.e (n+N)
    a := fun n => L.a (n+N)
    L := fun n => (L.W ((n+N) % m)).length
    ℓ := ℓ
    Lm := Lm
    K0 := K0
    C := C
    hm := hm
    e1 := fun n => by have := eS (n+N); omega
    e2 := fun n => by have := eS (n+N); have := hℓ _ (hl (n+N)); omega
    S1 := fun n => by have := L.S_eq (n+N); rwa [show n+N+1 = n+1+N by omega] at this
    L0 := fun n => hpos _
    L1 := fun n => hLm _ (hmod _)
    Lp := fun n => by rw [modm]
    a2 := fun n => by have := bn n; omega
    perb := fun n t g1 g2 => by
      have := L.S_eq (n+N); rw [show n+N+1 = n+1+N by omega] at this
      have k1 := L.b_wall (n+N) (t - L.e (n+N)) (by omega)
      have k2 := L.b_wall (n+N) (t - L.e (n+N) + (L.W ((n+N)%m)).length) (by omega)
      rw [show L.e (n+N) + (t - L.e (n+N)) = t by omega] at k1
      rw [show L.e (n+N) + (t - L.e (n+N) + (L.W ((n+N)%m)).length) = t + (L.W ((n+N)%m)).length by omega,
        Nat.add_mod_right] at k2
      rw [k1, k2]
    perd := fun n => by
      have := aL n 1 (by have := bn n; omega)
      rw [d_word s (L.W ((n+N)%m)) (L.e (n+N)) (fun j hj => by
        rw [L.b_wall (n+N) j (by omega), Nat.mod_eq_of_lt hj]), L.W_keeps _ (hmod _)]
    same := fun n j hj => by
      have a1 := aL n 1 (by have := bn n; omega)
      have a2 := aL (n+m) 1 (by have := bn (n+m); omega)
      rw [L.b_wall (n+N) j (by omega), L.b_wall (n+m+N) j (by rw [modm] at a2 ⊢; omega), modm]
    inf := fun B => by
      obtain ⟨K, h⟩ := ‹L.H2› B
      exact ⟨K, fun n hn => h _ (by omega)⟩
    close := fun n => by have := hC (n+N); rwa [show n+N+m = n+m+N by omega] at this
    reads := by
      refine ⟨q+1, N4 + q*m, fun n hn t g1 g2 => ?_⟩
      obtain ⟨k1, k2⟩ := h4 (n+N) (by omega) t ⟨g1, by rwa [show n+N+1 = n+1+N by omega]⟩
      refine ⟨k1, fun v hv e => ?_⟩
      obtain ⟨n', ⟨j1, j2⟩, j3, j4⟩ := k2 v hv e
      have hn' : n' ≤ n+N := by
        rcases Nat.lt_or_ge (n+N) n' with g | g
        · have := L.S_mono (i := n+1+N) (j := n') (by omega); omega
        · exact g
      obtain ⟨r, i1, i2⟩ := near_index hm hn' j3 j4
      refine ⟨n'-N, r, ?_, ?_, i1, by omega⟩
      · rwa [show n'-N+N = n' by omega]
      · rwa [show n'-N+1+N = n'+1 by omega]
    opp := fun n => by have := h5 (n+N) (by omega); rwa [show n+N+1 = n+1+N by omega] at this
    brk := fun n => by
      have hg := h6 (n+N) (by omega)
      rw [show n+N+1 = n+1+N by omega] at hg
      obtain ⟨z, hz, hne⟩ := hK0 ((n+N)%m, L.u (n+1+N), (n+1+N)%m) (by
        simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨_, hmod _, _, hl _, _, hmod _, rfl⟩)
      have hne := hne hg
      dsimp only at hne
      refine ⟨z, hz, ?_⟩
      have p1 := hpos (n+N); have p2 := hpos (n+1+N)
      have big : z < L.a (n+1+N) * (L.W ((n+1+N)%m)).length := by
        have a1 := aL (n+1) (z+1) (by have := bn (n+1); omega)
        have := Nat.mul_le_mul_left (z+1) p2
        omega
      rw [L.b_right (n+1+N) z (by omega) (L.W ((n+N)%m))]
      by_cases hzL : z < (L.W ((n+N)%m)).length
      · -- 前の壁の中
        have hS := L.S_eq (n+N); rw [show n+N+1 = n+1+N by omega] at hS
        have a1 := aL n 1 (by have := bn n; omega)
        obtain ⟨k, hk⟩ : ∃ k, L.a (n+N) = k+1 := ⟨L.a (n+N) - 1, by have := bn n; omega⟩
        have hk' : L.a (n+N) * (L.W ((n+N)%m)).length = k * (L.W ((n+N)%m)).length + (L.W ((n+N)%m)).length := by
          rw [hk, Nat.succ_mul]
        have w := L.b_wall (n+N) (z + k * (L.W ((n+N)%m)).length) (by omega)
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hzL] at w
        rw [show L.S (n+1+N) + z - (L.W ((n+N)%m)).length = L.e (n+N) + (z + k * (L.W ((n+N)%m)).length) by omega, w]
        have : biinf (L.W ((n+N)%m)) (L.u (n+1+N)) (L.W ((n+1+N)%m)) ((z:Int) - (L.W ((n+N)%m)).length)
            = (L.W ((n+N)%m)).getD z false := by
          unfold biinf
          rw [if_pos (by omega), Int.sub_emod_right, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hzL]
        rwa [this] at hne
      · have := L.b_right (n+1+N) (z - (L.W ((n+N)%m)).length) (by omega) (L.W ((n+N)%m))
        rw [show L.S (n+1+N) + z - (L.W ((n+N)%m)).length = L.S (n+1+N) + (z - (L.W ((n+N)%m)).length) by omega, this,
          show ((z - (L.W ((n+N)%m)).length : Nat) : Int) = (z:Int) - (L.W ((n+N)%m)).length by omega]
        exact hne }⟩

/-- **定理12、壁が残る場合** -/
theorem _root_.Thm12.theorem12_walls {s : State} (hs : Unit4 s) {m : Nat} (hm : 0 < m) (L : Laps s m)
    (h1 : L.H1) (h2 : L.H2) (h3 : L.H3) (h4 : L.H4) (h5 : L.H5) (h6 : L.H6) : SqrtLimit s := by
  obtain ⟨A⟩ := L.raw hm h1 h2 h3 h4 h5 h6
  exact A.sqrt_limit hs

end Laps
end Thm12
#print axioms Thm12.theorem12_walls
#print axioms Thm12.theorem12_no_wall
