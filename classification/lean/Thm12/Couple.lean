import Thm12.Walls
/-
定理12のLean化 6: 次の状態は、前の状態で決まる (補題C、付録D.5とD.6)

角の印 `g n` は、「前の壁の周期が初めて破れる歩」。付録D.5の標準の分け方の代わりに、この印だけを使う。
道だけで決まり、もとの境目から有界の歩数しか離れない。
-/
namespace Thm12

/-- 角の印でまとめた形 -/
structure Frame (s : State) (m : Nat) where
  g : Nat → Nat
  L : Nat → Nat
  K1 : Nat
  Lm : Nat
  E : Nat
  q : Nat
  hm : 0 < m
  L0 : ∀ n, 0 < L n
  L1 : ∀ n, L n ≤ Lm
  Lp : ∀ n, L (n+m) = L n
  long : ∀ n, g n + K1 + L n ≤ g (n+1)
  perb : ∀ n t, g n + K1 ≤ t → t + L n < g (n+1) → b s (t + L n) = b s t
  perd : ∀ n t, g n + K1 ≤ t → t + L n ≤ g (n+1) → d s (t + L n) = d s t
  brk : ∀ n, b s (g (n+1)) ≠ b s (g (n+1) - L n)
  Dp : ∀ n, p s (g (n+m) + K1 + L n) - p s (g (n+m) + K1) = p s (g n + K1 + L n) - p s (g n + K1)
  inf : ∀ B, ∃ N, ∀ n, N ≤ n → g n + B ≤ g (n+1)
  close : ∃ C, ∀ n, (p s (g (n+m)) - p s (g n)).nrm ≤ C
  len1 : ∀ n, g (n+m+1) + g n ≤ g (n+m) + g (n+1) + E
  len2 : ∀ n, g (n+m) + g (n+1) ≤ g (n+m+1) + g n + E
  reads : ∀ ρ, ∃ M N, ∀ n, N ≤ n → ∀ t, t ≤ g n + ρ → g n ≤ t + ρ →
    s.black (p s t).x (p s t).y = false ∧
    ∀ v, v < t → p s v = p s t → ∃ r n', r ≤ q ∧ n' + r*m = n ∧ v ≤ g n' + M ∧ g n' ≤ v + M

/-- 余りをそろえる -/
theorem residue {x x' u v L : Nat} (hL : 0 < L) (h : x + u*L = x' + v*L) :
    ∃ r α α', r < L ∧ x = r + α*L ∧ x' = r + α'*L ∧ α + u = α' + v := by
  have h1 : (x + u*L) % L = x % L := Nat.add_mul_mod_self_right _ _ _
  have h2 : (x' + v*L) % L = x' % L := Nat.add_mul_mod_self_right _ _ _
  have h3 : (x + u*L) / L = x / L + u := Nat.add_mul_div_right _ _ hL
  have h4 : (x' + v*L) / L = x' / L + v := Nat.add_mul_div_right _ _ hL
  have e1 := Nat.mod_add_div x L; have e2 := Nat.mod_add_div x' L
  rw [Nat.mul_comm L] at e1 e2
  rw [h, h2] at h1; rw [h, h4] at h3
  refine ⟨x % L, x / L, x' / L, Nat.mod_lt _ hL, e1.symm, ?_, h3.symm⟩
  rw [← h1]; exact e2.symm

namespace Frame
variable {s : State} {m : Nat} (F : Frame s m)

theorem g_lt (n : Nat) : F.g n < F.g (n+1) := by
  have := F.long n; have := F.L0 n; omega

theorem g_mono {i j : Nat} (h : i ≤ j) : F.g i ≤ F.g j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); have := F.g_lt j; omega

theorem Lr (n : Nat) : ∀ r, F.L (n + r*m) = F.L n
  | 0 => by simp
  | r+1 => by rw [Nat.succ_mul, ← Nat.add_assoc, F.Lp]; exact Lr n r

/-- 壁1回分のずれ -/
def D (n : Nat) : V := p s (F.g n + F.K1 + F.L n) - p s (F.g n + F.K1)

theorem D_m (n : Nat) : F.D (n+m) = F.D n := by rw [D, F.Lp]; exact F.Dp n

/-- 壁の中では `k` 回分ずらしても同じ -/
theorem wall (n t : Nat) (h : F.g n + F.K1 ≤ t) : ∀ k : Nat, t + k * F.L n ≤ F.g (n+1) →
    (t + k * F.L n < F.g (n+1) → b s (t + k * F.L n) = b s t) ∧ d s (t + k * F.L n) = d s t ∧
    p s (t + k * F.L n) = p s t + V.sm k (F.D n)
  | 0, _ => by simp [V.eq_iff]
  | k+1, hk => by
    rw [Nat.succ_mul] at hk ⊢
    obtain ⟨a1, a2, a3⟩ := wall n t h k (by omega)
    have hL := F.L0 n
    have st : ∀ x, F.g n + F.K1 ≤ x → x + F.L n ≤ F.g (n+1) → p s (x + F.L n) = p s x + F.D n := by
      intro x h1 h2
      have := (shift s (F.perd n (F.g n + F.K1) (Nat.le_refl _) (F.long n)).symm (x - (F.g n + F.K1)) (fun j hj => by
        have := F.perb n (F.g n + F.K1 + j) (by omega) (by omega)
        rw [show F.g n + F.K1 + F.L n + j = F.g n + F.K1 + j + F.L n by omega]; exact this.symm)).2
      rw [show F.g n + F.K1 + (x - (F.g n + F.K1)) = x by omega,
        show F.g n + F.K1 + F.L n + (x - (F.g n + F.K1)) = x + F.L n by omega] at this
      exact this
    rw [← Nat.add_assoc] at hk ⊢
    refine ⟨fun hk' => ?_, ?_, ?_⟩
    · rw [F.perb n _ (by omega) hk']; exact a1 (by omega)
    · rw [F.perd n _ (by omega) hk]; exact a2
    · rw [st _ (by omega) hk, a3]
      simp only [V.eq_iff, V.add_x, V.add_y, V.sm_x, V.sm_y, Int.natCast_succ, Int.add_mul]; omega

/-- 状態: 印から後の決まった長さの曲がり方、印での向き、1周前の印からのずれ、前の壁の長さの余り -/
def σ (n : Nat) : List Bool × V × V × Nat :=
  (turns s (F.g n) (F.K1 + F.Lm), d s (F.g n), p s (F.g n) - p s (F.g (n-m)),
    (F.g n - F.g (n-1) - F.K1) % F.L (n-1))

section
variable {P : Nat}

/-- 印から後は、状態が同じなら同じに曲がる -/
theorem fwd (hLP : ∀ i, F.L (i+P) = F.L i) {i : Nat} (h : F.σ i = F.σ (i+P)) (x : Nat) :
    F.g i + x < F.g (i+1) → F.g (i+P) + x < F.g (i+P+1) → b s (F.g i + x) = b s (F.g (i+P) + x) := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro h1 h2
    by_cases hx : x < F.K1 + F.Lm
    · exact turns_ext (congrArg Prod.fst h) x hx
    · have l1 := F.L1 i; have l0 := F.L0 i
      have a1 := F.perb i (F.g i + (x - F.L i)) (by omega) (by omega)
      have a2 := F.perb (i+P) (F.g (i+P) + (x - F.L i)) (by omega) (by rw [hLP]; omega)
      rw [hLP] at a2
      have a3 := ih (x - F.L i) (by omega) (by omega) (by omega)
      rw [show F.g i + (x - F.L i) + F.L i = F.g i + x by omega] at a1
      rw [show F.g (i+P) + (x - F.L i) + F.L i = F.g (i+P) + x by omega] at a2
      rw [a1, a2, a3]

theorem fwdp (hLP : ∀ i, F.L (i+P) = F.L i) {i : Nat} (h : F.σ i = F.σ (i+P)) (x : Nat)
    (h1 : F.g i + x ≤ F.g (i+1)) (h2 : F.g (i+P) + x ≤ F.g (i+P+1)) :
    d s (F.g i + x) = d s (F.g (i+P) + x) ∧ p s (F.g (i+P) + x) = p s (F.g i + x) + (p s (F.g (i+P)) - p s (F.g i)) :=
  shift s (congrArg (fun z => z.2.1) h) x (fun j hj => F.fwd hLP h j (by omega) (by omega))

theorem Deq (hLP : ∀ i, F.L (i+P) = F.L i) {i : Nat} (h : F.σ i = F.σ (i+P)) : F.D (i+P) = F.D i := by
  have l := F.long i; have l' := F.long (i+P); rw [hLP] at l'
  have a1 := (F.fwdp hLP h (F.K1 + F.L i) (by omega) (by omega)).2
  have a2 := (F.fwdp hLP h F.K1 (by omega) (by omega)).2
  rw [← Nat.add_assoc, ← Nat.add_assoc] at a1
  rw [D, D, hLP, a1, a2]; vomega

/-- 余りがそろった所どうしの比較 -/
theorem phase (hLP : ∀ i, F.L (i+P) = F.L i) {i : Nat} (h : F.σ i = F.σ (i+P)) {x x' r α α' : Nat}
    (hr : r < F.L i) (e : x = r + α * F.L i) (e' : x' = r + α' * F.L i)
    (h1 : F.g i + F.K1 + x ≤ F.g (i+1)) (h2 : F.g (i+P) + F.K1 + x' ≤ F.g (i+P+1)) :
    (F.g i + F.K1 + x < F.g (i+1) → F.g (i+P) + F.K1 + x' < F.g (i+P+1) →
      b s (F.g i + F.K1 + x) = b s (F.g (i+P) + F.K1 + x')) ∧
    d s (F.g i + F.K1 + x) = d s (F.g (i+P) + F.K1 + x') ∧
    p s (F.g (i+P) + F.K1 + x') - p s (F.g (i+P)) =
      p s (F.g i + F.K1 + x) - p s (F.g i) + (V.sm α' (F.D i) - V.sm α (F.D i)) := by
  subst e; subst e'
  have l := F.long i; have l' := F.long (i+P); rw [hLP] at l'
  obtain ⟨a1, a2, a3⟩ := F.wall i (F.g i + F.K1 + r) (by omega) α (by omega)
  obtain ⟨b1, b2, b3⟩ := F.wall (i+P) (F.g (i+P) + F.K1 + r) (by omega) α' (by rw [hLP]; omega)
  rw [hLP] at b1 b2 b3
  rw [F.Deq hLP h] at b3
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  have c := F.fwdp hLP h (F.K1 + r) (by omega) (by omega)
  rw [← Nat.add_assoc, ← Nat.add_assoc] at c
  refine ⟨fun g1 g2 => ?_, ?_, ?_⟩
  · rw [a1 (by omega), b1 (by omega)]
    have := F.fwd hLP h (F.K1 + r) (by omega) (by omega)
    rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
  · rw [a2, b2, c.1]
  · rw [a3, b3, c.2]; vomega

/-- 状態の4番目: 前の壁の長さの余りが等しい -/
theorem tail (hLP : ∀ i, F.L (i+P) = F.L i) {i : Nat} (h : F.σ (i+1) = F.σ (i+1+P)) :
    ∃ r α α', r < F.L i ∧ F.g (i+1) = F.g i + F.K1 + (r + α * F.L i) ∧
      F.g (i+P+1) = F.g (i+P) + F.K1 + (r + α' * F.L i) := by
  have h4 := congrArg (fun z => z.2.2.2) h
  simp only [σ, Nat.add_sub_cancel] at h4
  rw [show i+1+P-1 = i+P by omega, hLP, show i+1+P = i+P+1 by omega] at h4
  have l := F.long i; have l' := F.long (i+P)
  have e1 := Nat.mod_add_div (F.g (i+1) - F.g i - F.K1) (F.L i)
  have e2 := Nat.mod_add_div (F.g (i+P+1) - F.g (i+P) - F.K1) (F.L i)
  rw [Nat.mul_comm] at e1 e2; rw [← h4] at e2
  exact ⟨(F.g (i+1) - F.g i - F.K1) % F.L i, (F.g (i+1) - F.g i - F.K1) / F.L i,
    (F.g (i+P+1) - F.g (i+P) - F.K1) / F.L i, Nat.mod_lt _ (F.L0 i), by omega, by omega⟩

/-- 角の前後の道の形は、その角と前の角の状態で決まる -/
theorem around (hLP : ∀ i, F.L (i+P) = F.L i) {i M : Nat} (h0 : F.σ i = F.σ (i+P)) (h : F.σ (i+1) = F.σ (i+1+P))
    (l1 : F.g i + F.K1 + M ≤ F.g (i+1)) (l2 : F.g (i+P) + F.K1 + M ≤ F.g (i+P+1))
    (l3 : F.g (i+1) + M < F.g (i+2)) (l4 : F.g (i+P+1) + M < F.g (i+P+2)) (j : Nat) (hj : j < 2*M+1) :
    p s (F.g (i+P+1) - M + j) = p s (F.g (i+1) - M + j) + (p s (F.g (i+P+1)) - p s (F.g (i+1))) := by
  have eP : i+1+P = i+P+1 := by omega
  obtain ⟨r, α, α', hr, e1, e2⟩ := F.tail hLP h
  -- 角の前
  have back : ∀ k, k < M → b s (F.g (i+1) - M + k) = b s (F.g (i+P+1) - M + k) := by
    intro k hk
    obtain ⟨r', β, β', c1, c2, c3, _⟩ := residue (x := F.g (i+1) - M + k - F.g i - F.K1)
      (x' := F.g (i+P+1) - M + k - F.g (i+P) - F.K1) (u := α') (v := α) (F.L0 i) (by omega)
    have := (F.phase hLP h0 c1 c2 c3 (by omega) (by omega)).1 (by omega) (by omega)
    rwa [show F.g i + F.K1 + (F.g (i+1) - M + k - F.g i - F.K1) = F.g (i+1) - M + k by omega,
      show F.g (i+P) + F.K1 + (F.g (i+P+1) - M + k - F.g (i+P) - F.K1) = F.g (i+P+1) - M + k by omega] at this
  have dd : d s (F.g (i+1)) = d s (F.g (i+P+1)) := by
    have := congrArg (fun z => z.2.1) h; simp only [σ] at this; rwa [eP] at this
  have d0 := shift_back s (t := F.g (i+1) - M) (t' := F.g (i+P+1) - M) (n := M)
    (by rwa [show F.g (i+1) - M + M = F.g (i+1) by omega, show F.g (i+P+1) - M + M = F.g (i+P+1) by omega]) back
  have allb : ∀ k, k < 2*M+1 → b s (F.g (i+1) - M + k) = b s (F.g (i+P+1) - M + k) := by
    intro k hk
    by_cases hk' : k < M
    · exact back k hk'
    · have := F.fwd hLP h (k-M) (by rw [show i+1+1 = i+2 by omega]; omega) (by rw [eP, show i+P+1+1 = i+P+2 by omega]; omega)
      rw [eP] at this
      rwa [show F.g (i+1) - M + k = F.g (i+1) + (k-M) by omega, show F.g (i+P+1) - M + k = F.g (i+P+1) + (k-M) by omega]
  have s1 := (shift s d0 M (fun k hk => allb k (by omega))).2
  have s2 := (shift s d0 j (fun k hk => allb k (by omega))).2
  rw [show F.g (i+1) - M + M = F.g (i+1) by omega, show F.g (i+P+1) - M + M = F.g (i+P+1) by omega] at s1
  rw [s2, s1]; vomega

/-- 手順1: 今の壁の、1周前の壁の終わりに当たる所の前後は、`T` だけずれて重なる -/
theorem analog (hLP : ∀ i, F.L (i+P) = F.L i) {i X : Nat} (h0 : F.σ i = F.σ (i+P)) (h1 : F.σ (i+1) = F.σ (i+1+P))
    (hm : F.σ (i+m) = F.σ (i+m+P)) (l1 : F.g i + F.K1 + X ≤ F.g (i+1)) (l2 : F.g (i+P) + F.K1 + X ≤ F.g (i+P+1))
    {t t' : Nat} (e : t + X + F.g i = F.g (i+m) + F.g (i+1)) (e' : t' + X + F.g (i+P) = F.g (i+m+P) + F.g (i+P+1))
    (ht : t ≤ F.g (i+m+1)) (ht' : t' ≤ F.g (i+m+P+1)) :
    (t < F.g (i+m+1) → t' < F.g (i+m+P+1) → b s t = b s t') ∧ d s t = d s t' ∧
    p s t' = p s t + (p s (F.g (i+P+1)) - p s (F.g (i+1))) := by
  obtain ⟨r, α, α', hr, e1, e2⟩ := F.tail hLP h1
  have i1 := (F.phase (α := α) (α' := α') hLP h0 hr rfl rfl (by omega) (by omega)).2.2
  rw [← e1, ← e2] at i1
  have i2 := congrArg (fun z => z.2.2.1) hm
  simp only [σ] at i2
  rw [show i+m-m = i by omega, show i+m+P-m = i+P by omega] at i2
  obtain ⟨r', β, β', c1, c2, c3, c4⟩ := residue (x := F.g (i+1) - F.g i - F.K1 - X)
    (x' := F.g (i+P+1) - F.g (i+P) - F.K1 - X) (u := α') (v := α) (F.L0 i) (by omega)
  have hh := F.phase (i := i+m) (x := F.g (i+1) - F.g i - F.K1 - X) (x' := F.g (i+P+1) - F.g (i+P) - F.K1 - X)
    (α := β) (α' := β') hLP hm (by rw [F.Lp]; exact c1) (by rw [F.Lp]; exact c2) (by rw [F.Lp]; exact c3)
    (by omega) (by omega)
  rw [show F.g (i+m) + F.K1 + (F.g (i+1) - F.g i - F.K1 - X) = t by omega,
    show F.g (i+m+P) + F.K1 + (F.g (i+P+1) - F.g (i+P) - F.K1 - X) = t' by omega, F.D_m] at hh
  refine ⟨hh.1, hh.2.1, ?_⟩
  have h3 := hh.2.2
  have k : ∀ z : Int, (β:Int)*z + α'*z = β'*z + α*z := fun z => by
    rw [← Int.add_mul, ← Int.add_mul]; congr 1; omega
  have kx := k (F.D i).x; have ky := k (F.D i).y
  simp only [V.eq_iff, V.add_x, V.add_y, V.sub_x, V.sub_y, V.sm_x, V.sm_y] at *
  omega

/-- 手順3の数え上げ: 訪問は、前の周の角の近くと今の周で尽き、それぞれ `T` だけずれて重なる -/
theorem count {n P M q z z' j : Nat} {T c : V}
    (hv : ∀ v, v < z+j → p s v = c → ∃ r n', r ≤ q ∧ n' + r*m = n ∧ v ≤ F.g n' + M ∧ F.g n' ≤ v + M)
    (hv' : ∀ v, v < z'+j → p s v = c + T → ∃ r n', r ≤ q ∧ n' + r*m = n+P ∧ v ≤ F.g n' + M ∧ F.g n' ≤ v + M)
    (hn : (q+1)*m ≤ n)
    (hz : z + M ≤ F.g n) (hz' : z' + M ≤ F.g (n+P))
    (hsame : ∀ k, k < j → p s (z'+k) = p s (z+k) + T)
    (hwin : ∀ r n', 1 ≤ r → r ≤ q → n' + r*m = n → ∀ k, k < 2*M+1 →
      p s (F.g (n'+P) - M + k) = p s (F.g n' - M + k) + T)
    (sep : ∀ n', n ≤ n' + (q+1)*m → M ≤ F.g n' ∧ F.g n' + 2*M + 1 ≤ F.g (n'+1))
    (zl : ∀ n', n' + m = n → F.g n' + M + 1 ≤ z) (zl' : ∀ n', n' + m = n → F.g (n'+P) + M + 1 ≤ z') :
    cnt s c (z+j) = cnt s (c+T) (z'+j) := by
  have hm := F.hm
  -- 角の間に訪問はない
  have gap : ∀ (n P z : Nat) (c : V) , (q+1)*m ≤ n → z + M ≤ F.g (n+P) →
      (∀ v, v < z → p s v = c → ∃ r n', r ≤ q ∧ n' + r*m = n+P ∧ v ≤ F.g n' + M ∧ F.g n' ≤ v + M) →
      ∀ r n' v, r ≤ q → n' + (r+1)*m = n → F.g (n'+P) + M < v → v + M < F.g (n'+m+P) → v < z → p s v ≠ c := by
    intro n P z c h1 h2 h3 r n' v h4 h5 h6 h7 h8 h9
    obtain ⟨r1, n1, k1, k2, k3, k4⟩ := h3 v h8 h9
    rw [Nat.succ_mul] at h5
    rcases Nat.lt_or_ge r r1 with g | g
    · have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt g); rw [Nat.succ_mul] at this
      have := F.g_mono (i := n1) (j := n'+P) (by omega); omega
    · have := Nat.mul_le_mul_right m g
      have := F.g_mono (i := n'+m+P) (j := n1) (by omega); omega
  have G := gap n 0 z c hn hz (fun v h => hv v (by omega))
  have G' := gap n P z' (c+T) hn hz' (fun v h => hv' v (by omega))
  simp only [Nat.add_zero] at G
  -- 角ごとの帰納法
  have Om : ∀ k r n', r + k = q → n' + (r+1)*m = n →
      cnt s c (F.g n' + M + 1) = cnt s (c+T) (F.g (n'+P) + M + 1) := by
    intro k
    induction k with
    | zero =>
      intro r n' h1 h2
      have hrq : r = q := by omega
      subst hrq
      rw [Nat.succ_mul] at h2
      have mz : F.g n' + M + 1 ≤ z := by
        have a1 := zl (n-m) (by omega); have a2 := F.g_mono (i := n') (j := n-m) (by omega); omega
      have mz' : F.g (n'+P) + M + 1 ≤ z' := by
        have a1 := zl' (n-m) (by omega); have a2 := F.g_mono (i := n'+P) (j := n-m+P) (by omega); omega
      have s1 := sep n' (by rw [Nat.succ_mul]; omega)
      have s2 := F.g_mono (i := n'+1) (j := n'+m) (by omega)
      have s3 := sep (n'+P) (by rw [Nat.succ_mul]; omega)
      have s4 := F.g_mono (i := n'+P+1) (j := n'+m+P) (by omega)
      rw [cnt_none s c _ (fun v g1 g2 => by
          obtain ⟨r1, n1, k1, k2, k3, k4⟩ := hv v (by omega) g2
          have := Nat.mul_le_mul_right m k1
          have := F.g_mono (i := n'+m) (j := n1) (by omega); omega),
        cnt_none s (c+T) _ (fun v g1 g2 => by
          obtain ⟨r1, n1, k1, k2, k3, k4⟩ := hv' v (by omega) g2
          have := Nat.mul_le_mul_right m k1
          have := F.g_mono (i := n'+m+P) (j := n1) (by omega); omega)]
    | succ k ih =>
      intro r n' h1 h2
      have h2' := h2
      rw [Nat.succ_mul] at h2
      have hrm : r*m ≤ q*m := Nat.mul_le_mul_right m (by omega)
      have hrm2 : (r+1)*m ≤ q*m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at hrm2
      have hnm : m ≤ n' := by rw [Nat.succ_mul] at hn; omega
      obtain ⟨n0, hn0⟩ : ∃ n0, n' = n0 + m := ⟨n'-m, by omega⟩
      have h3 : n0 + (r+1+1)*m = n := by rw [Nat.succ_mul, Nat.succ_mul]; omega
      have i0 := ih (r+1) n0 (by omega) h3
      rw [hn0] at h2 h2' ⊢
      have mz : F.g (n0+m) + M + 1 ≤ z := by
        have a1 := zl (n-m) (by omega); have a2 := F.g_mono (i := n0+m) (j := n-m) (by omega); omega
      have mz' : F.g (n0+m+P) + M + 1 ≤ z' := by
        have a1 := zl' (n-m) (by omega); have a2 := F.g_mono (i := n0+m+P) (j := n-m+P) (by omega); omega
      have s1 := sep n0 (by rw [Nat.succ_mul]; omega)
      have s2 := F.g_mono (i := n0+1) (j := n0+m) (by omega)
      have s3 := sep (n0+P) (by rw [Nat.succ_mul]; omega)
      have s4 := F.g_mono (i := n0+P+1) (j := n0+m+P) (by omega)
      have c1 := cnt_const s c (F.g n0 + M + 1) (F.g (n0+m) - M - (F.g n0 + M + 1))
        (fun v g1 g2 => G (r+1) n0 v (by omega) h3 (by omega) (by omega) (by omega))
      have c2 := cnt_const s (c+T) (F.g (n0+P) + M + 1) (F.g (n0+m+P) - M - (F.g (n0+P) + M + 1))
        (fun v g1 g2 => G' (r+1) n0 v (by omega) h3 (by omega) (by omega) (by omega))
      have c3 := cnt_shift s (c := c) (c' := c+T) (lo := F.g (n0+m) - M) (lo' := F.g (n0+m+P) - M) (2*M+1)
        (fun k hk => by
          have := hwin (r+1) (n0+m) (by omega) (by omega) h2' k hk
          constructor <;> intro e <;> vomega)
      rw [show F.g n0 + M + 1 + (F.g (n0+m) - M - (F.g n0 + M + 1)) = F.g (n0+m) - M by omega] at c1
      rw [show F.g (n0+P) + M + 1 + (F.g (n0+m+P) - M - (F.g (n0+P) + M + 1)) = F.g (n0+m+P) - M by omega] at c2
      rw [show F.g (n0+m) - M + (2*M+1) = F.g (n0+m) + M + 1 by omega,
        show F.g (n0+m+P) - M + (2*M+1) = F.g (n0+m+P) + M + 1 by omega] at c3
      omega
  rw [Nat.succ_mul] at hn
  have o0 := Om q 0 (n-m) (by omega) (by omega)
  have a1 := zl (n-m) (by omega); have a2 := zl' (n-m) (by omega)
  have e1 : n-m+m = n := by omega
  have c1 := cnt_const s c (F.g (n-m) + M + 1) (z - (F.g (n-m) + M + 1))
    (fun v g1 g2 => G 0 (n-m) v (by omega) (by omega) (by omega) (by rw [e1]; omega) (by omega))
  have c2 := cnt_const s (c+T) (F.g (n-m+P) + M + 1) (z' - (F.g (n-m+P) + M + 1))
    (fun v g1 g2 => G' 0 (n-m) v (by omega) (by omega) (by omega) (by rw [e1]; omega) (by omega))
  have c3 := cnt_shift s (c := c) (c' := c+T) (lo := z) (lo' := z') j (fun k hk => by
    have := hsame k hk
    constructor <;> intro e <;> vomega)
  rw [show F.g (n-m) + M + 1 + (z - (F.g (n-m) + M + 1)) = z by omega] at c1
  rw [show F.g (n-m+P) + M + 1 + (z' - (F.g (n-m+P) + M + 1)) = z' by omega] at c2
  omega

end

theorem g_ge (n : Nat) : n ≤ F.g n := by
  induction n with
  | zero => omega
  | succ n ih => have := F.g_lt n; omega

/-- **補題C**: 十分先では、直前 `(q+2)m` 個の状態が `P` 個先のものと同じなら、次の状態も同じ。
壁の長さの、1周前との差も同じになる。 -/
theorem lemmaC : ∃ N, ∀ p0 P n, P = p0*m → N ≤ n →
    (∀ i, i < n → n ≤ i + (F.q+2)*m → F.σ i = F.σ (i+P)) →
    F.σ n = F.σ (n+P) ∧
    F.g (n+P) + F.g (n-1) + F.g (n-m) + F.g (n-1-m+P) = F.g n + F.g (n-1+P) + F.g (n-m+P) + F.g (n-1-m) := by
  have hm := F.hm
  obtain ⟨M, N1, hreads⟩ := F.reads (4*F.E + F.K1 + F.Lm + 2)
  -- 定数
  obtain ⟨X1, hX1⟩ : ∃ X1, X1 = F.E + M + F.Lm + 1 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = X1 + F.E + F.K1 + F.Lm + 2 := ⟨_, rfl⟩
  obtain ⟨N2, hlong⟩ := F.inf (F.K1 + X1 + 2*M + J + 1)
  refine ⟨N1 + N2 + (F.q+3)*m + M + 1, fun p0 P n hP hn hst => ?_⟩
  have hLP : ∀ i, F.L (i+P) = F.L i := fun i => by rw [hP]; exact F.Lr i p0
  have hq2 : (F.q+2)*m = F.q*m + 2*m := by rw [Nat.add_mul]
  have hq3 : (F.q+3)*m = F.q*m + 3*m := by rw [Nat.add_mul]
  have hq1 : (F.q+1)*m = F.q*m + m := by rw [Nat.succ_mul]
  have hqp : 0 ≤ F.q*m := Nat.zero_le _
  obtain ⟨i, hi⟩ : ∃ i, n = i+m+1 := ⟨n-m-1, by omega⟩
  subst hi
  have s0 := hst i (by omega) (by omega)
  have s1 := hst (i+1) (by omega) (by omega)
  have sm := hst (i+m) (by omega) (by omega)
  have s1' := s1
  rw [show i+1+P = i+P+1 by omega] at s1'
  have l1 := hlong i (by omega)
  have l2 := hlong (i+P) (by omega)
  have l3 := hlong (i+m) (by omega)
  have l4 := hlong (i+m+P) (by omega)
  have l5 := hlong (i+m+1) (by omega)
  have l6 := hlong (i+m+P+1) (by omega)
  have a1 := F.len1 i; have a2 := F.len2 i
  have a3 := F.len1 (i+P); have a4 := F.len2 (i+P)
  rw [show i+P+m = i+m+P by omega] at a3 a4
  obtain ⟨z, hz⟩ : ∃ z, z + X1 + F.g i = F.g (i+m) + F.g (i+1) := ⟨F.g (i+m) + F.g (i+1) - F.g i - X1, by omega⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' + X1 + F.g (i+P) = F.g (i+m+P) + F.g (i+P+1) :=
    ⟨F.g (i+m+P) + F.g (i+P+1) - F.g (i+P) - X1, by omega⟩
  have start := F.analog hLP s0 s1 sm (X := X1) (by omega) (by omega) hz hz' (by omega) (by omega)
  obtain ⟨T, hT⟩ : ∃ T, T = p s (F.g (i+P+1)) - p s (F.g (i+1)) := ⟨_, rfl⟩
  rw [← hT] at start
  -- 前の周の角は、どれも T だけずれている
  have base : ∀ r n', r ≤ F.q + 1 → 1 ≤ r → n' + r*m = i+m+1 → p s (F.g (n'+P)) = p s (F.g n') + T := by
    intro r
    induction r with
    | zero => intro n' _ h; omega
    | succ r ih =>
      intro n' h1 _ h3
      rw [Nat.succ_mul] at h3
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        have : n' = i+1 := by omega
        subst this; rw [hT, show i+1+P = i+P+1 by omega]; vomega
      · have h4 := ih (n'+m) (by omega) h (by omega)
        have hrm : r*m ≤ F.q*m := Nat.mul_le_mul_right m (by omega)
        have hrm' : 1*m ≤ r*m := Nat.mul_le_mul_right m h
        have h5 := congrArg (fun z => z.2.2.1) (hst (n'+m) (by omega) (by omega))
        simp only [σ] at h5
        rw [show n'+m-m = n' by omega, show n'+m+P-m = n'+P by omega] at h5
        vomega
  have e1 : i+m+1+P = i+m+P+1 := by omega
  -- 手順3: 1歩ずつ、同じ色を読む
  have main : ∀ j, j < J → b s (z+j) = b s (z'+j) := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      intro hj
      by_cases hjX : j < X1 - F.E
      · exact (F.analog hLP s0 s1 sm (X := X1-j) (t := z+j) (t' := z'+j) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)).1 (by omega) (by omega)
      · have sh := fun k (hk : k ≤ j) => (shift s start.2.1 k (fun y hy => ih y (by omega) (by omega))).2
        have sh' : ∀ k, k ≤ j → p s (z'+k) = p s (z+k) + T := fun k hk => by
          rw [sh k hk, start.2.2]; vomega
        have R1 := hreads (i+m+1) (by omega) (z+j) (by omega) (by omega)
        have R2 := hreads (i+m+P+1) (by omega) (z'+j) (by omega) (by omega)
        rw [b_white R1.1, b_white R2.1, sh' j (Nat.le_refl _)]
        have := F.count (n := i+m+1) (P := P) (M := M) (q := F.q) (z := z) (z' := z') (j := j) (T := T) (c := p s (z+j))
          R1.2 (by rw [e1, ← sh' j (Nat.le_refl _)]; exact R2.2) (by omega) (by omega) (by rw [e1]; omega)
          (fun k hk => sh' k (by omega))
          (fun r n' h1 h2 h3 k hk => by
            have hrm : r*m ≤ F.q*m := Nat.mul_le_mul_right m h2
            have hrm' : 1*m ≤ r*m := Nat.mul_le_mul_right m h1
            obtain ⟨n0, hn0⟩ : ∃ n0, n' = n0+1 := ⟨n'-1, by omega⟩
            subst hn0
            have b0 := base r (n0+1) (by omega) h1 h3
            have L1 := hlong n0 (by omega); have L2 := hlong (n0+P) (by omega)
            have L3 := hlong (n0+1) (by omega); have L4 := hlong (n0+P+1) (by omega)
            have ar := F.around hLP (M := M) (hst n0 (by omega) (by omega)) (hst (n0+1) (by omega) (by omega))
              (by omega) (by omega) (by rw [show n0+2 = n0+1+1 by omega]; omega)
              (by rw [show n0+P+2 = n0+P+1+1 by omega]; omega) k hk
            rw [show n0+1+P = n0+P+1 by omega] at b0 ⊢
            rw [ar, b0]; vomega)
          (fun n' h => by
            have := hlong n' (by omega); have := F.g_ge n'; omega)
          (fun n' h => by
            have : n' = i+1 := by omega
            subst this
            have := F.g_mono (i := i+1) (j := i+m) (by omega); omega)
          (fun n' h => by
            have : n' = i+1 := by omega
            subst this
            have := F.g_mono (i := i+1+P) (j := i+m+P) (by omega); omega)
        rw [this]
  -- 手順4: 印も同時に現れる
  obtain ⟨G, hG⟩ : ∃ G, F.g (i+m+1) = z + G := ⟨F.g (i+m+1) - z, by omega⟩
  obtain ⟨G', hG'⟩ : ∃ G', F.g (i+m+P+1) = z' + G' := ⟨F.g (i+m+P+1) - z', by omega⟩
  have lL := F.L1 (i+m)
  have hLL := hLP (i+m)
  have hGG : G = G' := by
    rcases Nat.lt_trichotomy G G' with h | h | h
    · exfalso
      have k1 := F.perb (i+m+P) (z' + G - F.L (i+m)) (by omega) (by omega)
      rw [hLL, show z' + G - F.L (i+m) + F.L (i+m) = z' + G by omega] at k1
      have k2 := main G (by omega); have k3 := main (G - F.L (i+m)) (by omega)
      have k4 := F.brk (i+m)
      rw [show z + (G - F.L (i+m)) = z + G - F.L (i+m) by omega,
        show z' + (G - F.L (i+m)) = z' + G - F.L (i+m) by omega] at k3
      rw [hG, k2, k3] at k4; exact k4 k1
    · exact h
    · exfalso
      have k1 := F.perb (i+m) (z + G' - F.L (i+m)) (by omega) (by omega)
      rw [show z + G' - F.L (i+m) + F.L (i+m) = z + G' by omega] at k1
      have k2 := main G' (by omega); have k3 := main (G' - F.L (i+m)) (by omega)
      have k4 := F.brk (i+m+P)
      rw [show z + (G' - F.L (i+m)) = z + G' - F.L (i+m) by omega,
        show z' + (G' - F.L (i+m)) = z' + G' - F.L (i+m) by omega] at k3
      rw [hLL, hG', ← k2, ← k3] at k4; exact k4 k1
  subst hGG
  have fin := shift s start.2.1 G (fun k hk => main k (by omega))
  rw [start.2.2, ← hG, ← hG'] at fin
  constructor
  · simp only [σ, Prod.mk.injEq]
    rw [e1]
    refine ⟨?_, fin.1, ?_, ?_⟩
    · apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      have := main (G+k) (by omega)
      rw [hG, hG']; simpa only [Nat.add_assoc] using this
    · rw [show i+m+1-m = i+1 by omega, show i+m+P+1-m = i+P+1 by omega, fin.2, hT]; vomega
    · rw [show i+m+1-1 = i+m by omega, show i+m+P+1-1 = i+m+P by omega, hLL]
      obtain ⟨r, α, α', hr, t1, t2⟩ := F.tail hLP s1
      rw [F.Lp]
      have k1 : F.g (i+m+1) - F.g (i+m) - F.K1 + α' * F.L i = F.g (i+m+P+1) - F.g (i+m+P) - F.K1 + α * F.L i := by omega
      have k2 := congrArg (· % F.L i) k1
      simpa only [Nat.add_mul_mod_self_right] using k2
  · rw [e1, show i+m+1-1 = i+m by omega, show i+m+1-m = i+1 by omega, show i+m-m = i by omega,
      show i+1+P = i+P+1 by omega]
    omega

end Frame
end Thm12
