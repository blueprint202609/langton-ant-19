import Thm12.Tools
/-
定理12のLean化 4: 壁が残らない場合 (付録D.2)
-/
namespace Thm12

/-- 読むマスがはじめ白で、それまでの訪問が直前 `Q` 歩以内なら、ハイウェイ型 -/
theorem highway_of_memory {s : State} (hs : Unit4 s) (Q T : Nat)
    (h : ∀ t, T ≤ t → s.black (p s t).x (p s t).y = false ∧ ∀ v, v < t → p s v = p s t → t ≤ v + Q) :
    HighwayType s := by
  -- 直前 Q 回の曲がり方が同じなら、次も同じ
  have key : ∀ t t', T ≤ t → T ≤ t' → d s t = d s t' → (∀ j, j < Q → b s (t+j) = b s (t'+j)) →
      b s (t+Q) = b s (t'+Q) := by
    intro t t' h1 h2 hd hw
    have hh := h (t+Q) (by omega)
    have hh' := h (t'+Q) (by omega)
    rw [b_white hh.1, b_white hh'.1]
    have e1 := cnt_none s (p s (t+Q)) t (fun v hv e => by have := hh.2 v (by omega) e; omega)
    have e2 := cnt_none s (p s (t'+Q)) t' (fun v hv e => by have := hh'.2 v (by omega) e; omega)
    have sQ := (shift s hd Q hw).2
    have := cnt_shift s (c := p s (t+Q)) (c' := p s (t'+Q)) (lo := t) (lo' := t') Q (fun j hj => by
      have := (shift s hd j (fun i hi => hw i (by omega))).2
      constructor <;> intro e <;> vomega)
    rw [show cnt s (p s (t+Q)) (t+Q) = cnt s (p s (t'+Q)) (t'+Q) by omega]
  let f : Nat → V × List Bool := fun n => (d s (T+n), turns s (T+n) Q)
  obtain ⟨i, j, hij, hf⟩ := pigeon _ (units.flatMap fun v => (tuples [true,false] Q).map fun w => (v, w)) f
    (Nat.le_refl _) (fun n => by
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨_, mem_units (U_d hs _), _, turns_mem s _ Q, rfl⟩)
  have hd : d s (T+i) = d s (T+j) := congrArg Prod.fst hf
  have hw : turns s (T+i) Q = turns s (T+j) Q := congrArg Prod.snd hf
  have all : ∀ n, b s (T+i+n) = b s (T+j+n) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      by_cases hn : n < Q
      · exact turns_ext hw n hn
      · have := key (T+i+(n-Q)) (T+j+(n-Q)) (by omega) (by omega)
          (shift s hd (n-Q) (fun k hk => ih k (by omega))).1
          (fun k hk => by have := ih (n-Q+k) (by omega); simpa only [Nat.add_assoc] using this)
        rw [show T+i+n = T+i+(n-Q)+Q by omega, show T+j+n = T+j+(n-Q)+Q by omega]; exact this
  have per : ∀ t, T+i ≤ t → b s (t + (j-i)) = b s t ∧ p s (t+(j-i)) = p s t + (p s (T+j) - p s (T+i)) := by
    intro t ht
    have a1 := all (t-(T+i)); have a2 := (shift s hd (t-(T+i)) (fun k _ => all k)).2
    rw [show T+i+(t-(T+i)) = t by omega, show T+j+(t-(T+i)) = t+(j-i) by omega] at a1 a2
    exact ⟨a1.symm, a2⟩
  refine ⟨T+i, j-i, p s (T+j) - p s (T+i), by omega, fun h0 => ?_, per⟩
  -- ずれが 0 なら有界
  rw [h0] at per
  have bd : ∀ t, (p s t - p s 0).nrm ≤ T+j := by
    intro t
    induction t using Nat.strongRecOn with
    | _ t ih =>
      by_cases ht : t < T+j
      · have := p_near' hs (t := t) (u := 0) (n := T+j) (by omega) (by omega); exact this
      · have a := (per (t-(j-i)) (by omega)).2
        rw [show t-(j-i)+(j-i) = t by omega] at a
        have := ih (t-(j-i)) (by omega)
        vomega
  obtain ⟨t, ht⟩ := unbounded hs (T+j)
  have := bd t; omega

theorem Laps0.mono {s : State} (L : Laps0 s) : ∀ {i j}, i ≤ j → L.S i ≤ L.S j := by
  intro i j h
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); have := L.succ j; omega

/-- **定理12、壁が残らない場合** -/
theorem theorem12_no_wall {s : State} (hs : Unit4 s) (L : Laps0 s) (h1 : L.H1) (h4 : L.H4) : HighwayType s := by
  obtain ⟨l, hl⟩ := h1
  obtain ⟨ℓ, hℓ⟩ := len_bound l
  obtain ⟨q, N, h4⟩ := h4
  have hS : ∀ k j, L.S (k+j) ≤ L.S k + j*ℓ := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      have := L.succ (k+j); have := hℓ _ (hl (k+j))
      rw [show k+(j+1) = k+j+1 by omega, Nat.succ_mul]; omega
  apply highway_of_memory hs ((q+1)*ℓ) (L.S N)
  intro t ht
  -- t の周
  obtain ⟨k, hk1, hk2⟩ := least (fun k => t < L.S k) (L.cover t)
  have hNk : N < k := by
    rcases Nat.lt_or_ge N k with g | g
    · exact g
    · have := L.mono g; omega
  have hin : L.In (k-1) t := by
    have := hk2 (k-1) (by omega)
    refine ⟨by omega, ?_⟩; rw [show k-1+1 = k by omega]; exact hk1
  obtain ⟨g1, g2⟩ := h4 (k-1) (by omega) t hin
  refine ⟨g1, fun v hv e => ?_⟩
  obtain ⟨k', ⟨hk'1, hk'2⟩, hk'⟩ := g2 v hv e
  have a1 := hS k' (q+1)
  have a2 := L.mono (i := k) (j := k'+(q+1)) (by omega)
  omega

end Thm12
