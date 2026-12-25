import Thm12.Frames
/-
定理12のLean化 9: 有界な壁を角の語に含める手順 (付録D.1) と、1つにまとめた定理12
-/
namespace Thm12

section blk
variable {long : Nat → Bool} {M : Nat}

theorem blk_mono {i j : Nat} (h : i ≤ j) : blk long M i ≤ blk long M j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); simp only [blk]; omega

theorem blk_le (n : Nat) : blk long M n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [blk]; split <;> omega

theorem blk_lt {n n' : Nat} (h : n < n') (hn : long (n % M) = true) : blk long M n < blk long M n' := by
  have h1 : blk long M (n+1) = blk long M n + 1 := by simp only [blk, if_pos hn]
  have := blk_mono (long := long) (M := M) (i := n+1) (j := n') h; omega

theorem blk_add (n : Nat) : blk long M (n+M) = blk long M n + blk long M M := by
  induction n with
  | zero => simp [blk]
  | succ n ih =>
    rw [show n+1+M = n+M+1 by omega]
    simp only [blk, Nat.add_mod_right, ih]; omega

theorem blk_add_mul (n : Nat) : ∀ r, blk long M (n+r*M) = blk long M n + r * blk long M M
  | 0 => by simp
  | r+1 => by rw [Nat.succ_mul, ← Nat.add_assoc, blk_add, blk_add_mul n r, Nat.succ_mul]; omega

theorem blk_const {n : Nat} : ∀ j, (∀ k, n ≤ k → k < n+j → long (k % M) = false) → blk long M (n+j) = blk long M n
  | 0, _ => rfl
  | j+1, h => by
    have := h (n+j) (by omega) (by omega)
    rw [show n+(j+1) = n+j+1 by omega, blk, blk_const j (fun k h1 h2 => h k h1 (by omega))]
    simp [this]

/-- 残る壁の番号の列 -/
theorem enum (hM : 0 < M) {i0 : Nat} (hi : i0 < M) (h0 : long i0 = true) :
    ∃ ν : Nat → Nat, ∀ k, long (ν k % M) = true ∧ blk long M (ν k) = k := by
  have next : ∀ n0, ∃ n, n0 ≤ n ∧ long (n % M) = true ∧ blk long M n = blk long M n0 := by
    intro n0
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := least (fun n => n0 ≤ n ∧ long (n % M) = true)
      ⟨i0 + n0*M, by have := Nat.mul_le_mul_left n0 hM; omega,
        by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]; exact h0⟩
    refine ⟨n, h1, h2, ?_⟩
    have := blk_const (long := long) (M := M) (n := n0) (n-n0) (fun k g1 g2 => by
      cases e : long (k % M)
      · rfl
      · exact absurd ⟨g1, e⟩ (h3 k (by omega)))
    rwa [show n0+(n-n0) = n by omega] at this
  have ex : ∀ k, ∃ n, long (n % M) = true ∧ blk long M n = k := by
    intro k
    induction k with
    | zero => obtain ⟨n, _, h1, h2⟩ := next 0; exact ⟨n, h1, h2⟩
    | succ k ih =>
      obtain ⟨n, h1, h2⟩ := ih
      obtain ⟨n', _, h3, h4⟩ := next (n+1)
      refine ⟨n', h3, ?_⟩
      rw [h4]; simp only [blk, if_pos h1, h2]
  exact Classical.axiomOfChoice ex

end blk

namespace Laps

/-- もとの番号で隣の種類なら、含めた後の番号でも同じか隣の種類 (付録D.1の最後の段落) -/
theorem near_absorb {M n n' : Nat} (long : Nat → Bool) (h : Near M n n') :
    Near (blk long M M) (blk long M n) (blk long M n') := by
  have key : ∀ x y, x % M = y % M → blk long M x % blk long M M = blk long M y % blk long M M := by
    have k0 : ∀ x, blk long M x % blk long M M = blk long M (x % M) % blk long M M := fun x => by
      have e := Nat.mod_add_div x M
      have := blk_add_mul (long := long) (M := M) (x % M) (x / M)
      rw [Nat.mul_comm M, ] at e
      rw [e] at this; rw [this, Nat.add_mul_mod_self_right]
    intro x y h; rw [k0 x, k0 y, h]
  have st : ∀ x, blk long M (x+1) = blk long M x ∨ blk long M (x+1) = blk long M x + 1 := fun x => by
    simp only [blk]; split <;> omega
  rcases h with h | h | h
  · exact Or.inl (key _ _ h)
  · have := key _ _ h
    rcases st n with g | g <;> rw [g] at this
    · exact Or.inl this
    · exact Or.inr (Or.inl this)
  · have := key _ _ h
    rcases st n' with g | g <;> rw [g] at this
    · exact Or.inl this
    · exact Or.inr (Or.inr this)

variable {s : State} {M : Nat} (L : Laps s M)

theorem S_add (K : Nat) (n : Nat) : ∀ j, (∀ k, n ≤ k → k < n+j → L.S (k+1) ≤ L.S k + K) → L.S (n+j) ≤ L.S n + j*K
  | 0, _ => by simp
  | j+1, h => by
    have h1 := S_add K n j (fun k h1 h2 => h k h1 (by omega))
    have h2 := h (n+j) (by omega) (by omega)
    rw [show n+(j+1) = n+j+1 by omega, Nat.succ_mul]; omega

/-- 時刻を含む部分 -/
theorem find {t : Nat} (h0 : L.S 0 ≤ t) (hc : ∃ n, t < L.S n) : ∃ n, L.In n t := by
  obtain ⟨n, h1, h2⟩ := least _ hc
  have hn : n ≠ 0 := fun e => by subst e; omega
  have h3 := h2 (n-1) (by omega)
  exact ⟨n-1, by omega, by rw [show n-1+1 = n by omega]; exact h1⟩

end Laps

/-- 長さが `K` 以下の列の表 -/
theorem mem_short (s : State) (t : Nat) {n K : Nat} (h : n ≤ K) :
    turns s t n ∈ (List.range (K+1)).flatMap fun j => tuples [true,false] j :=
  List.mem_flatMap.2 ⟨n, List.mem_range.2 (by omega), turns_mem s t n⟩

theorem turns_append (s : State) (t a c : Nat) : turns s t (a+c) = turns s t a ++ turns s (t+a) c := by
  simp only [turns, List.range_add, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left; intro i _; simp only [Function.comp, Nat.add_assoc]

section
variable {s : State} {M : Nat} {L : Laps s M} {long : Nat → Bool}

/-- 壁が残らない場合: 1周を1つの部分とみなす -/
theorem absorb_none (hM : 0 < M) (H : Hyp L long) (hno : ∀ i, i < M → long i = false) :
    ∃ L0 : Laps0 s, L0.H1 ∧ L0.H4 := by
  obtain ⟨l, hl⟩ := H.h1
  obtain ⟨ℓ, hℓ⟩ := len_bound l
  obtain ⟨Lm, hLm⟩ := bound_index (fun i => (L.W i).length) M
  obtain ⟨B, hB⟩ := list_bound (fun i z => ∀ n, n % M = i → L.a n ≤ z) (List.range M)
    (fun i hi => H.h2' i (List.mem_range.1 hi) (hno i (List.mem_range.1 hi)))
  have hmod : ∀ n, n % M < M := fun n => Nat.mod_lt _ hM
  have stp : ∀ k, L.S (k+1) ≤ L.S k + (ℓ + B*Lm) := fun k => by
    have h1 := L.S_eq k; have h2 : L.e k = L.S k + (L.u k).length := rfl
    have h3 := hℓ _ (hl k)
    obtain ⟨z, h4, h5⟩ := hB (k % M) (List.mem_range.2 (hmod k))
    have h6 := Nat.mul_le_mul (Nat.le_trans (h5 k rfl) h4) (hLm _ (hmod k)); omega
  let L0 : Laps0 s := {
    u := fun k => turns s (L.S (k*M)) (L.S ((k+1)*M) - L.S (k*M))
    S := fun k => L.S (k*M)
    succ := fun k => by
      rw [turns_length]
      have := L.S_mono (i := k*M) (j := (k+1)*M) (Nat.mul_le_mul_right _ (by omega)); omega
    word := fun k => rfl
    cover := fun t => by
      obtain ⟨n, hn⟩ := H.cover t
      exact ⟨n, Nat.lt_of_lt_of_le hn (L.S_mono (Nat.le_mul_of_pos_right n hM))⟩ }
  refine ⟨L0, ⟨_, fun k => mem_short s _ (K := M*(ℓ + B*Lm)) ?_⟩, ?_⟩
  · have := L.S_add (ℓ + B*Lm) (k*M) M (fun k _ _ => stp k)
    rw [show (k+1)*M = k*M+M from Nat.succ_mul _ _]; omega
  · obtain ⟨q, N, h4⟩ := H.h4
    refine ⟨q+1, N, fun k hk t ht => ?_⟩
    obtain ⟨n, hn⟩ := L.find (t := t) (Nat.le_trans (L.S_mono (Nat.zero_le _)) ht.1) (H.cover t)
    have hkM : k ≤ k*M := Nat.le_mul_of_pos_right k hM
    have hn1 : k*M ≤ n := by
      rcases Nat.lt_or_ge n (k*M) with g | g
      · have a1 := L.S_mono (i := n+1) (j := k*M) g; have a2 := hn.2; have a3 : L.S (k*M) ≤ t := ht.1; omega
      · exact g
    obtain ⟨g1, g2⟩ := h4 n (by omega) t hn
    refine ⟨g1, fun v hv e => ?_⟩
    obtain ⟨n', j1, j2, _⟩ := g2 v hv e
    have e1 := Nat.mod_add_div n' M; have e2 := hmod n'
    rw [Nat.mul_comm] at e1
    refine ⟨n'/M, ⟨Nat.le_trans (L.S_mono (by omega)) j1.1, Nat.lt_of_lt_of_le j1.2 (L.S_mono ?_)⟩, ?_⟩
    · rw [Nat.succ_mul]; omega
    · have : k*M < (n'/M + (q+1))*M := by rw [Nat.add_mul, Nat.succ_mul]; omega
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right this)

/-- 壁が残る場合: 残る壁だけに番号を付け直す -/
theorem absorb_some (hM : 0 < M) (H : Hyp L long) {i0 : Nat} (hi : i0 < M) (hi0 : long i0 = true) :
    ∃ m, 0 < m ∧ ∃ L' : Laps s m, L'.H1 ∧ L'.H2 ∧ L'.H3 ∧ L'.H4 ∧ L'.H5 ∧ L'.H6 := by
  obtain ⟨ν, hν⟩ := enum hM hi hi0
  have hmod : ∀ n, n % M < M := fun n => Nat.mod_lt _ hM
  obtain ⟨m, hm⟩ : ∃ m, m = blk long M M := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    have := blk_lt (long := long) (M := M) hi (by rw [Nat.mod_eq_of_lt hi]; exact hi0); omega
  -- 番号の性質
  have uniq : ∀ n k, long (n % M) = true → blk long M n = k → n = ν k := by
    intro n k h1 h2
    rcases Nat.lt_trichotomy n (ν k) with g | g | g
    · have := blk_lt g h1; have := (hν k).2; omega
    · exact g
    · have := blk_lt g (hν k).1; have := (hν k).2; omega
  have νlt : ∀ k, ν k < ν (k+1) := fun k => by
    rcases Nat.lt_or_ge (ν k) (ν (k+1)) with g | g
    · exact g
    · have := blk_mono (long := long) (M := M) g; have := (hν k).2; have := (hν (k+1)).2; omega
  have νge : ∀ k, k ≤ ν k := fun k => by
    induction k with
    | zero => omega
    | succ k ih => have := νlt k; omega
  have νmono : ∀ i j, i ≤ j → ν i ≤ ν j := fun i j h => by
    induction j with
    | zero => have : i = 0 := by omega
              subst this; exact Nat.le_refl _
    | succ j ih =>
      by_cases e : i = j+1
      · subst e; exact Nat.le_refl _
      · have := ih (by omega); have := νlt j; omega
  have νm : ∀ k, ν (k+m) = ν k + M := fun k => by
    refine (uniq _ _ (by rw [Nat.add_mod_right]; exact (hν k).1) ?_).symm
    rw [blk_add, (hν k).2, hm]
  have νmr : ∀ r k, ν (k+r*m) = ν k + r*M := fun r k => by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul, ← Nat.add_assoc, νm, ih, Nat.succ_mul]; omega
  have νmod : ∀ k, ν (k % m) % M = ν k % M := fun k => by
    have e := Nat.mod_add_div k m
    have := νmr (k/m) (k%m); rw [Nat.mul_comm m] at e
    rw [e] at this; rw [this, Nat.add_mul_mod_self_right]
  have gap : ∀ k n, ν k < n → n < ν (k+1) → long (n % M) = false := fun k n h1 h2 => by
    cases e : long (n % M)
    · rfl
    · have a1 := blk_lt h1 (hν k).1; have a2 := blk_lt h2 e; have := (hν k).2; have := (hν (k+1)).2; omega
  have gap0 : ∀ n, n < ν 0 → long (n % M) = false := fun n h => by
    cases e : long (n % M)
    · rfl
    · have a2 := blk_lt h e; have := (hν 0).2; omega
  have cons : ∀ k, Consec long M (ν k) (ν (k+1)) := fun k => ⟨νlt k, (hν k).1, (hν (k+1)).1, gap k⟩
  have Se : ∀ n, L.S n ≤ L.e n := fun n => Nat.le_add_right _ _
  -- 新しい部分の始まり
  obtain ⟨S', hS0, hSs⟩ : ∃ S' : Nat → Nat, S' 0 = L.S 0 ∧ ∀ k, S' (k+1) = L.S (ν k + 1) :=
    ⟨fun k => match k with | 0 => L.S 0 | k+1 => L.S (ν k + 1), rfl, fun _ => rfl⟩
  have Sle : ∀ k, S' k ≤ L.S (ν k) := fun k => by
    cases k with
    | zero => rw [hS0]; exact L.S_mono (Nat.zero_le _)
    | succ k => rw [hSs]; exact L.S_mono (νlt k)
  let L' : Laps s m := {
    u := fun k => turns s (S' k) (L.e (ν k) - S' k)
    W := fun i => L.W (ν i % M)
    a := fun k => L.a (ν k)
    S := S'
    W_ne := fun i _ => L.W_ne _ (hmod _)
    W_keeps := fun i _ => L.W_keeps _ (hmod _)
    succ := fun k => by
      have := Sle k; have := Se (ν k)
      rw [List.length_append, turns_length, rep_length, hSs, L.S_eq, νmod]; omega
    word := fun k => by
      have h1 := Sle k; have h2 := Se (ν k)
      have h3 := L.S_eq (ν k)
      rw [hSs, show L.S (ν k + 1) - S' k = (L.e (ν k) - S' k) + (L.a (ν k) * (L.W (ν k % M)).length) by omega,
        turns_append, show S' k + (L.e (ν k) - S' k) = L.e (ν k) by omega, νmod]
      congr 1
      -- 壁の部分
      apply List.ext_getElem
      · rw [turns_length, rep_length]
      · intro j g1 g2
        rw [turns_length] at g1
        have a1 := L.b_wall (ν k) j g1
        have a2 := rep_get (L.W (ν k % M)) (L.a (ν k)) j g1
        have a3 := turns_get s (L.e (ν k)) _ j g1
        rw [← a2, ← a3] at a1
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem g2,
          List.getElem?_eq_getElem (by rw [turns_length]; exact g1)] at a1
        exact a1 }
  have he : ∀ k, L'.e k = L.e (ν k) := fun k => by
    show S' k + (turns s (S' k) (L.e (ν k) - S' k)).length = _
    rw [turns_length]; have := Sle k; have := Se (ν k); omega
  have hW : ∀ k, L'.W (k % m) = L.W (ν k % M) := fun k => by show L.W (ν (k%m) % M) = _; rw [νmod]
  have hdir : ∀ k, L'.dir k = L.dir (ν k) := fun k => by unfold Laps.dir; rw [he, hW]
  refine ⟨m, hm0, L', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 仮定1
    obtain ⟨l, hl⟩ := H.h1
    obtain ⟨ℓ, hℓ⟩ := len_bound l
    obtain ⟨Lm, hLm⟩ := bound_index (fun i => (L.W i).length) M
    obtain ⟨B, hB⟩ := list_bound (fun i z => long i = false → ∀ n, n % M = i → L.a n ≤ z) (List.range M)
      (fun i hi => by
        cases e : long i
        · obtain ⟨B, h⟩ := H.h2' i (List.mem_range.1 hi) e; exact ⟨B, fun _ => h⟩
        · exact ⟨0, fun h => by cases h⟩)
    have stp : ∀ k, long (k % M) = false → L.S (k+1) ≤ L.S k + (ℓ + B*Lm) := fun k hk => by
      have h1 := L.S_eq k; have h2 : L.e k = L.S k + (L.u k).length := rfl
      have h3 := hℓ _ (hl k)
      obtain ⟨z, h4, h5⟩ := hB (k % M) (List.mem_range.2 (hmod k))
      have h6 := Nat.mul_le_mul (Nat.le_trans (h5 hk k rfl) h4) (hLm _ (hmod k)); omega
    refine ⟨_, fun k => mem_short s _ (K := (ν 0 + M)*(ℓ + B*Lm) + ℓ) ?_⟩
    have hee : L.e (ν k) = L.S (ν k) + (L.u (ν k)).length := rfl
    have := hℓ _ (hl (ν k))
    cases k with
    | zero =>
      have := L.S_add (ℓ + B*Lm) 0 (ν 0) (fun k _ h => stp k (gap0 k (by omega)))
      rw [Nat.zero_add] at this
      have := Nat.mul_le_mul_right (ℓ + B*Lm) (show ν 0 ≤ ν 0 + M by omega)
      rw [hS0]; omega
    | succ k =>
      have hlt := νlt k
      have hle : ν (k+1) ≤ ν k + M := by rw [← νm]; exact νmono _ _ (by omega)
      have := L.S_add (ℓ + B*Lm) (ν k + 1) (ν (k+1) - (ν k + 1)) (fun n h1 h2 => stp n (gap k n h1 (by omega)))
      rw [show ν k + 1 + (ν (k+1) - (ν k + 1)) = ν (k+1) by omega] at this
      have := Nat.mul_le_mul_right (ℓ + B*Lm) (show ν (k+1) - (ν k + 1) ≤ ν 0 + M by omega)
      rw [hSs]; omega
  · -- 仮定2
    intro B
    obtain ⟨N, hN⟩ := list_bound (fun i N => long i = true → ∀ n, N ≤ n → n % M = i → B ≤ L.a n) (List.range M)
      (fun i hi => by
        cases e : long i
        · exact ⟨0, fun h => by cases h⟩
        · obtain ⟨N, h⟩ := H.h2 i (List.mem_range.1 hi) e B; exact ⟨N, fun _ => h⟩)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨z, h1, h2⟩ := hN (ν k % M) (List.mem_range.2 (hmod _))
    exact h2 (hν k).1 (ν k) (by have := νge k; omega) rfl
  · -- 仮定3
    obtain ⟨C, hC⟩ := H.h3
    refine ⟨max C (p s (S' (0+m)) - p s (S' 0)).nrm, fun k => ?_⟩
    cases k with
    | zero => exact Nat.le_max_right _ _
    | succ k =>
      have := hC (ν k) (hν k).1
      show (p s (S' (k+1+m)) - p s (S' (k+1))).nrm ≤ _
      rw [show k+1+m = k+m+1 by omega, hSs, hSs, νm]
      exact Nat.le_trans this (Nat.le_max_left _ _)
  · -- 仮定4
    obtain ⟨q, N, h4⟩ := H.h4
    -- もとの第 n 部分は、新しい第 blk n 部分に入る
    have sub : ∀ n, S' (blk long M n) ≤ L.S n ∧ L.S (n+1) ≤ S' (blk long M n + 1) := by
      intro n
      have h1 : n ≤ ν (blk long M n) := by
        rcases Nat.lt_or_ge (ν (blk long M n)) n with g | g
        · have := blk_lt g (hν _).1; have := (hν (blk long M n)).2; omega
        · exact g
      refine ⟨?_, by rw [hSs]; exact L.S_mono (by omega)⟩
      cases e : blk long M n with
      | zero => rw [hS0]; exact L.S_mono (Nat.zero_le _)
      | succ k =>
        rw [hSs]
        apply L.S_mono
        rcases Nat.lt_or_ge (ν k) n with g | g
        · exact g
        · have := blk_mono (long := long) (M := M) g; have := (hν k).2; omega
    have mono' : ∀ i j, i ≤ j → S' i ≤ S' j := fun i j h => L'.S_mono h
    refine ⟨q, N, fun k hk t ht => ?_⟩
    obtain ⟨n, hn⟩ := L.find (t := t) (by
      have a1 := mono' 0 k (by omega); have a2 : S' k ≤ t := ht.1; omega) (H.cover t)
    have inside : ∀ n t k, L.In n t → S' k ≤ t → t < S' (k+1) → blk long M n = k := by
      intro n t k h1 h2 h3
      obtain ⟨a1, a2⟩ := sub n
      have b1 := h1.1; have b2 := h1.2
      rcases Nat.lt_trichotomy (blk long M n) k with g | g | g
      · have := mono' _ _ (Nat.succ_le_of_lt g); simp only [Nat.succ_eq_add_one] at this; omega
      · exact g
      · have := mono' _ _ (Nat.succ_le_of_lt g); simp only [Nat.succ_eq_add_one] at this; omega
    have hbk := inside n t k hn ht.1 ht.2
    have hnk : k ≤ n := by rw [← hbk]; exact blk_le n
    obtain ⟨g1, g2⟩ := h4 n (by omega) t hn
    refine ⟨g1, fun v hv e => ?_⟩
    obtain ⟨n', j1, j2, j3⟩ := g2 v hv e
    refine ⟨blk long M n', ⟨Nat.le_trans (sub n').1 j1.1, Nat.lt_of_lt_of_le j1.2 (sub n').2⟩, ?_, ?_⟩
    · have := blk_mono (long := long) (M := M) j2
      rw [blk_add_mul, hbk, ← hm] at this; exact this
    · rw [hbk, ← hm] at j3; exact j3
  · -- 仮定5
    obtain ⟨N, h5⟩ := H.h5
    refine ⟨N, fun k hk => ?_⟩
    rw [hdir, hdir]
    exact h5 _ _ (by have := νge k; omega) (cons k)
  · -- 仮定6
    obtain ⟨N, h6⟩ := H.h6
    refine ⟨N, fun k hk => ?_⟩
    rw [hW, hW]
    show Genuine _ (turns s (S' (k+1)) (L.e (ν (k+1)) - S' (k+1))) _
    rw [hSs]
    exact h6 _ _ (by have := νge k; omega) (cons k)

/-- **定理12。** 曲がり方が、ある歩から先、周ごとに `u_1(k) W_1^{a_1(k)} … u_M(k) W_M^{a_M(k)}` と書けて、
仮定1〜6が成り立つとする。壁が1本も残らなければ、ハイウェイ型になる。1本でも残れば、`R(t)/√t` は正の数に収束する。
初期配置の黒マスが有限個であることは使わない。 -/
theorem theorem12 (hs : Unit4 s) (hM : 0 < M) (L : Laps s M) (long : Nat → Bool) (H : Hyp L long) :
    ((∀ i, i < M → long i = false) → HighwayType s) ∧
    ((∃ i, i < M ∧ long i = true) → SqrtLimit s) := by
  constructor
  · intro h
    obtain ⟨L0, a1, a2⟩ := absorb_none hM H h
    exact theorem12_no_wall hs L0 a1 a2
  · intro ⟨i, h1, h2⟩
    obtain ⟨m, hm, L', a1, a2, a3, a4, a5, a6⟩ := absorb_some hM H h1 h2
    exact theorem12_walls hs hm L' a1 a2 a3 a4 a5 a6

/-- どの壁も残るときは、`Hyp` は6つの仮定そのものになる -/
theorem Hyp.of_all {m : Nat} (L : Laps s m) (hc : ∀ t, ∃ n, t < L.S n) (h1 : L.H1) (h2 : L.H2) (h3 : L.H3)
    (h4 : L.H4) (h5 : L.H5) (h6 : L.H6) : Hyp L (fun _ => true) := by
  have hb : ∀ n, blk (fun _ => true) m n = n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [blk, ih]
  have hcs : ∀ n n', Consec (fun _ => true) m n n' → n' = n+1 := fun n n' ⟨a1, _, _, a4⟩ => by
    rcases Nat.lt_or_ge (n+1) n' with g | g
    · exact absurd (a4 (n+1) (by omega) g) (by simp)
    · omega
  refine ⟨hc, h1, fun i _ _ B => ?_, fun i _ h => by simp at h, ?_, ?_, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := h2 B; exact ⟨N, fun n hn _ => hN n hn⟩
  · obtain ⟨C, hC⟩ := h3
    exact ⟨C, fun n _ => by have := hC (n+1); rwa [show n+1+m = n+m+1 by omega] at this⟩
  · obtain ⟨q, N, h⟩ := h4
    refine ⟨q, N, fun n hn t ht => ?_⟩
    simp only [hb]; exact h n hn t ht
  · obtain ⟨N, h⟩ := h5
    refine ⟨N, fun n n' hn hh => ?_⟩
    rw [hcs n n' hh]; exact h n hn
  · obtain ⟨N, h⟩ := h6
    refine ⟨N, fun n n' hn hh => ?_⟩
    rw [hcs n n' hh]
    have a1 := L.word (n+1); have a2 := L.S_eq (n+1); have a3 : L.e (n+1) = L.S (n+1) + (L.u (n+1)).length := rfl
    rw [show L.S (n+1+1) - L.S (n+1) = (L.e (n+1) - L.S (n+1)) + L.a (n+1) * (L.W ((n+1)%m)).length by omega,
      turns_append] at a1
    rw [(List.append_inj a1 (by rw [turns_length]; omega)).1]
    exact h n hn

end
end Thm12
#print axioms Thm12.theorem12
