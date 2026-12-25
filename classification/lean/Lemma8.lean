/-
補題8 (notes/NO_MIDDLE.ja.md 7.9) の数え上げの部分。Lean 4 core のみ。
d i は記録 i の直前の後戻りの深さ。「d ≤ 2^k の記録は C·2^k 個より長く続かない」なら
  (C+1)·(2·Σ_{i<m} d i) + (C+1)·2^K ≥ K·m.
-/
namespace NoMiddle2

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_add (f g : Nat → Nat) (n : Nat) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_le (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [sumTo]
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    omega

theorem sumTo_mul (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumTo (fun i => c * f i) n = c * sumTo f n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih, Nat.mul_add]

theorem sumTo_split (f : Nat → Nat) (a b : Nat) :
    sumTo f (a + b) = sumTo f a + sumTo (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [sumTo]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [sumTo, ih]; omega

theorem sumTo_swap (g : Nat → Nat → Nat) (m K : Nat) :
    sumTo (fun i => sumTo (fun k => g i k) K) m = sumTo (fun k => sumTo (fun i => g i k) m) K := by
  induction m with
  | zero =>
    simp only [sumTo]
    induction K with
    | zero => rfl
    | succ K ih => simp only [sumTo, ← ih]
  | succ m ih =>
    simp only [sumTo, ih]
    rw [← sumTo_add]

theorem sumTo_const (c n : Nat) : sumTo (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih, Nat.succ_mul]

/-- 2 の冪の和: Σ_{k<K} 2^k + 1 = 2^K -/
theorem sumTo_pow (K : Nat) : sumTo (fun k => 2 ^ k) K + 1 = 2 ^ K := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [sumTo, Nat.pow_succ]; omega

/-- 1つの記録について: Σ_{k<K, 2^k<d} 2^k ≤ 2d -/
theorem one_cell (d K : Nat) :
    sumTo (fun k => if 2 ^ k < d then 2 ^ k else 0) K ≤ 2 * d := by
  have hle : ∀ K, sumTo (fun k => if 2 ^ k < d then 2 ^ k else 0) K + 1 ≤ 2 ^ K := by
    intro K
    have h1 := sumTo_le (fun k => if 2 ^ k < d then 2 ^ k else 0) (fun k => 2 ^ k) K
      (fun i _ => by split <;> omega)
    have := sumTo_pow K
    omega
  induction K with
  | zero => simp [sumTo]
  | succ K ih =>
    simp only [sumTo]
    by_cases h : 2 ^ K < d
    · simp only [h, if_true]
      have := hle K
      omega
    · simp only [h, if_false]; omega

/-- 区間に条件を満たす番号が1つあれば、指示関数の和は1以上 -/
theorem sumTo_pos (P : Nat → Prop) [DecidablePred P] (n j : Nat) (hj : j < n) (hp : P j) :
    1 ≤ sumTo (fun i => if P i then 1 else 0) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases h : j < n
    · have := ih h; omega
    · have : j = n := by omega
      subst this; simp [hp]

/-- 長さ q の窓のどれにも条件を満たす番号があれば、[0, a·q) の中の個数は a 以上 -/
theorem count_blocks (P : Nat → Prop) [DecidablePred P] (q : Nat)
    (hwin : ∀ i, ∃ j, i ≤ j ∧ j < i + q ∧ P j) (a : Nat) :
    a ≤ sumTo (fun i => if P i then 1 else 0) (a * q) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [Nat.succ_mul, sumTo_split]
    obtain ⟨j, hj1, hj2, hj3⟩ := hwin (a * q)
    have := sumTo_pos (fun i => P (a * q + i)) q (j - a * q) (by omega)
      (by show P (a * q + (j - a * q)); rw [show a * q + (j - a * q) = j by omega]; exact hj3)
    omega

theorem count_mono (P : Nat → Prop) [DecidablePred P] (a b : Nat) (h : a ≤ b) :
    sumTo (fun i => if P i then 1 else 0) a ≤ sumTo (fun i => if P i then 1 else 0) b := by
  have := sumTo_split (fun i => if P i then 1 else 0) a (b - a)
  rw [show a + (b - a) = b by omega] at this
  omega

/-- 割り算の基本: m < q·(m/q + 1) -/
theorem lt_div_succ (m q : Nat) (hq : 0 < q) : m < q * (m / q + 1) := by
  have h1 := Nat.div_add_mod m q
  have h2 := Nat.mod_lt m hq
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- 補題8 (数え上げの形)。
仮定: 0 ≤ k < K のどの k でも、番号 i, …, i + C·2^k のどれかで d > 2^k
(ただし 0 ≤ i で、m を超える番号を含む窓についても仮定してよい: 記録の列を延ばして考える)。
結論: (C+1)·(2·Σ_{i<m} d i) + (C+1)·2^K ≥ K·m。 -/
theorem lemma8 (d : Nat → Nat) (m C K : Nat)
    (hrun : ∀ k, k < K → ∀ i, i + C * 2 ^ k + 1 ≤ m →
      ∃ j, i ≤ j ∧ j < i + (C * 2 ^ k + 1) ∧ 2 ^ k < d j) :
    K * m ≤ (C + 1) * (2 * sumTo d m) + (C + 1) * 2 ^ K := by
  -- 各 k での個数の評価
  have hk : ∀ k, k < K →
      m ≤ (C + 1) * (2 ^ k * sumTo (fun i => if 2 ^ k < d i then 1 else 0) m) + (C + 1) * 2 ^ k := by
    intro k hkK
    have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
    let q := C * 2 ^ k + 1
    have hq : 0 < q := by omega
    let a := m / q
    have haq : a * q ≤ m := by
      have := Nat.div_add_mod m q
      have : a * q = q * (m / q) := Nat.mul_comm _ _
      omega
    -- 窓の条件を、m より先も含めて使えるように、d を延ばしたもので数える
    let d' : Nat → Nat := fun i => if i < a * q then d i else 2 ^ k + 1
    have hwin : ∀ i, ∃ j, i ≤ j ∧ j < i + q ∧ 2 ^ k < d' j := by
      intro i
      by_cases hi : i + q ≤ a * q
      · obtain ⟨j, h1, h2, h3⟩ := hrun k hkK i (by omega)
        refine ⟨j, h1, h2, ?_⟩
        simp only [d']; rw [if_pos (by omega)]; exact h3
      · refine ⟨i + q - 1, by omega, by omega, ?_⟩
        simp only [d']; rw [if_neg (by omega)]; omega
    have hc := count_blocks (fun i => 2 ^ k < d' i) q hwin a
    have heq : sumTo (fun i => if 2 ^ k < d' i then 1 else 0) (a * q)
        = sumTo (fun i => if 2 ^ k < d i then 1 else 0) (a * q) := by
      apply Nat.le_antisymm
      · apply sumTo_le; intro i hi; simp only [d', if_pos hi]; exact Nat.le_refl _
      · apply sumTo_le; intro i hi; simp only [d', if_pos hi]; exact Nat.le_refl _
    have hmono := count_mono (fun i => 2 ^ k < d i) (a * q) m haq
    have hlt : m < q * (a + 1) := lt_div_succ m q hq
    have hqle : q ≤ (C + 1) * 2 ^ k := by
      show C * 2 ^ k + 1 ≤ (C + 1) * 2 ^ k
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hcnt : a ≤ sumTo (fun i => if 2 ^ k < d i then 1 else 0) m := by omega
    generalize sumTo (fun i => if 2 ^ k < d i then 1 else 0) m = s at hcnt ⊢
    generalize hP : 2 ^ k = P at hqle hp ⊢
    have h3 : q * (a + 1) ≤ (C + 1) * P * (s + 1) := Nat.mul_le_mul hqle (by omega)
    have h4 : (C + 1) * P * (s + 1) = (C + 1) * (P * s) + (C + 1) * P := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    omega
  -- k について足す
  have hsum : sumTo (fun _ => m) K ≤
      sumTo (fun k => (C + 1) * (2 ^ k * sumTo (fun i => if 2 ^ k < d i then 1 else 0) m)
        + (C + 1) * 2 ^ k) K :=
    sumTo_le _ _ K hk
  rw [sumTo_const, sumTo_add, sumTo_mul, sumTo_mul] at hsum
  -- Σ_k 2^k·cnt_k = Σ_i Σ_k [2^k<d i]·2^k ≤ 2 Σ_i d i
  have hswap : sumTo (fun k => 2 ^ k * sumTo (fun i => if 2 ^ k < d i then 1 else 0) m) K
      ≤ 2 * sumTo d m := by
    have e1 : ∀ k, 2 ^ k * sumTo (fun i => if 2 ^ k < d i then 1 else 0) m
        = sumTo (fun i => if 2 ^ k < d i then 2 ^ k else 0) m := by
      intro k
      rw [← sumTo_mul]
      congr 1; funext i; split <;> simp
    simp only [e1]
    rw [← sumTo_swap (fun i k => if 2 ^ k < d i then 2 ^ k else 0) m K]
    rw [← sumTo_mul]
    exact sumTo_le _ _ m (fun i _ => one_cell (d i) K)
  have hp := sumTo_pow K
  have := Nat.mul_le_mul_left (C + 1) hswap
  have := Nat.mul_le_mul_left (C + 1) (show sumTo (fun k => 2 ^ k) K ≤ 2 ^ K by omega)
  have hb : (C + 1) * sumTo (HPow.hPow 2) K ≤ (C + 1) * 2 ^ K :=
    Nat.mul_le_mul_left _ (by show sumTo (fun k => 2 ^ k) K ≤ 2 ^ K; omega)
  omega

/-- 記録の間の歩数: 1歩で x が高々1変わる道で、時刻 a に x = H、時刻 b に x = H+1、
その間のある時刻に x ≤ H - d なら、b - a ≥ 2d + 1。 -/
theorem gap_steps (x : Nat → Int) (hx : ∀ t, x (t + 1) - x t ≤ 1 ∧ x t - x (t + 1) ≤ 1)
    (a u b : Nat) (H : Int) (d : Nat) (hau : a ≤ u) (hub : u ≤ b)
    (ha : x a = H) (hb : x b = H + 1) (hu : x u ≤ H - d) : 2 * d + 1 ≤ b - a := by
  have lip : ∀ s n, x s - x (s + n) ≤ n ∧ x (s + n) - x s ≤ n := by
    intro s n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hx (s + n)
      rw [show s + (n + 1) = s + n + 1 by omega]
      constructor <;> omega
  have h1 := (lip a (u - a)).1
  have h2 := (lip u (b - u)).2
  rw [show a + (u - a) = u by omega] at h1
  rw [show u + (b - u) = b by omega] at h2
  omega

end NoMiddle2
