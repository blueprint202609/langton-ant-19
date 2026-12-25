import Thm12.Overview
/-
仮定4の「読むマスははじめ白」は、黒が有限個なら、仮定4の残りの部分から出る。
(notes/ASSUMPTIONS.ja.md の外した仮定 R1)
理由: 仮定4の残りの部分から、どのマスも、十分先では q 周の幅の中でしか読まれない。黒のマスは有限個なので、
それらを読む部分の番号には上限があり、その先では黒いマスを読まない。
-/
namespace Thm12x
open Thm12

variable {s : State} {M : Nat} (L : Laps s M)

theorem S_mono : ∀ a b, a ≤ b → L.S a ≤ L.S b := by
  intro a b h
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · have := ih (by omega); rw [L.succ]; omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

theorem In_unique {n n' t : Nat} (h : L.In n t) (h' : L.In n' t) : n = n' := by
  rcases Nat.lt_trichotomy n n' with hl | hl | hl
  · have := S_mono L (n+1) n' hl; unfold Laps.In at h h'; omega
  · exact hl
  · have := S_mono L (n'+1) n hl; unfold Laps.In at h h'; omega

theorem In_le {n n' t t' : Nat} (h : L.In n t) (h' : L.In n' t') (ht : t ≤ t') : n ≤ n' := by
  rcases Nat.lt_or_ge n' n with hl | hl
  · have := S_mono L (n'+1) n hl; unfold Laps.In at h h'; omega
  · exact hl

/-- 仮定4から「はじめ白」を除いた部分 (近さの関係 `Nr` は何でもよい) -/
def H4rest (Nr : Nat → Nat → Prop) : Prop := ∃ q N, ∀ n, N ≤ n → ∀ t, L.In n t →
    ∀ v, v < t → p s v = p s t → ∃ n', L.In n' v ∧ n ≤ n' + q * M ∧ Nr n n'

/-- リストの最大値以下 -/
theorem le_foldr_max (f : V → Nat) : ∀ (l : List V) (c : V), c ∈ l → f c ≤ (l.map f).foldr max 0
  | [], _, h => by cases h
  | a :: l, c, h => by
    simp only [List.map, List.foldr]
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ h' => exact Nat.le_trans (le_foldr_max f l c h') (Nat.le_max_right _ _)

open Classical in
/-- **外した仮定 R1。** 黒が有限個なら、仮定4の残りの部分から、十分先で読むマスがはじめ白であることが出る。 -/
theorem white_of_finite (Nr : Nat → Nat → Prop)
    (fin : ∃ l : List V, ∀ x y, s.black x y = true → (⟨x, y⟩ : V) ∈ l)
    (h : H4rest L Nr) :
    ∃ q N, ∀ n, N ≤ n → ∀ t, L.In n t →
      s.black (p s t).x (p s t).y = false ∧
      ∀ v, v < t → p s v = p s t → ∃ n', L.In n' v ∧ n ≤ n' + q * M ∧ Nr n n' := by
  obtain ⟨l, hl⟩ := fin
  obtain ⟨q, N, hq⟩ := h
  -- マス c を十分先で読んだ部分の番号のひとつ (なければ 0)
  let B : V → Nat := fun c =>
    if hc : ∃ n t, N ≤ n ∧ L.In n t ∧ p s t = c then (Classical.choose hc) + q * M + 1 else 0
  -- 十分先で c を読む部分の番号は B c 未満
  have hB : ∀ c n t, N ≤ n → L.In n t → p s t = c → n < B c := by
    intro c n t hn ht hc
    have hex : ∃ n t, N ≤ n ∧ L.In n t ∧ p s t = c := ⟨n, t, hn, ht, hc⟩
    simp only [B, dif_pos hex]
    obtain ⟨t0, hN0, hI0, hp0⟩ := Classical.choose_spec hex
    generalize Classical.choose hex = n0 at hN0 hI0 hp0
    rcases Nat.lt_or_ge t0 t with hlt | hge
    · obtain ⟨n', hI', hle, _⟩ := hq n hn t ht t0 hlt (by rw [hp0, hc])
      have := In_unique L hI' hI0
      omega
    · have := In_le L ht hI0 hge
      omega
  refine ⟨q, N + (l.map B).foldr max 0, ?_⟩
  intro n hn t ht
  refine ⟨?_, hq n (by omega) t ht⟩
  cases hb : s.black (p s t).x (p s t).y with
  | false => rfl
  | true =>
    exfalso
    have hm := hl _ _ hb
    have h1 := hB (p s t) n t (by omega) ht rfl
    have h2 := le_foldr_max B l _ hm
    have e : (⟨(p s t).x, (p s t).y⟩ : V) = p s t := rfl
    rw [e] at h2
    omega

/-- 定理12の仮定4を、「黒が有限個」と仮定4の残りの部分に置き換えた形。 -/
theorem hyp_of_finite {long : Nat → Bool}
    (fin : ∃ l : List V, ∀ x y, s.black x y = true → (⟨x, y⟩ : V) ∈ l)
    (cover : ∀ t, ∃ n, t < L.S n) (h1 : L.H1)
    (h2 : ∀ i, i < M → long i = true → ∀ B, ∃ N, ∀ n, N ≤ n → n % M = i → B ≤ L.a n)
    (h2' : ∀ i, i < M → long i = false → ∃ B, ∀ n, n % M = i → L.a n ≤ B)
    (h3 : ∃ C, ∀ n, long (n % M) = true → (p s (L.S (n+M+1)) - p s (L.S (n+1))).nrm ≤ C)
    (h4 : H4rest L (fun n n' => Laps.Near (blk long M M) (blk long M n) (blk long M n')))
    (h5 : ∃ N, ∀ n n', N ≤ n → Consec long M n n' → ¬ Opposite (L.dir n) (L.dir n'))
    (h6 : ∃ N, ∀ n n', N ≤ n → Consec long M n n' →
      Genuine (L.W (n % M)) (turns s (L.S (n+1)) (L.e n' - L.S (n+1))) (L.W (n' % M))) :
    Hyp L long :=
  ⟨cover, h1, h2, h2', h3, white_of_finite L _ fin h4, h5, h6⟩

/-- 定理12 (仮定4の「はじめ白」を「黒が有限個」に替えた形) -/
theorem theorem12_finite {long : Nat → Bool} (hs : Unit4 s) (hM : 0 < M)
    (fin : ∃ l : List V, ∀ x y, s.black x y = true → (⟨x, y⟩ : V) ∈ l)
    (cover : ∀ t, ∃ n, t < L.S n) (h1 : L.H1)
    (h2 : ∀ i, i < M → long i = true → ∀ B, ∃ N, ∀ n, N ≤ n → n % M = i → B ≤ L.a n)
    (h2' : ∀ i, i < M → long i = false → ∃ B, ∀ n, n % M = i → L.a n ≤ B)
    (h3 : ∃ C, ∀ n, long (n % M) = true → (p s (L.S (n+M+1)) - p s (L.S (n+1))).nrm ≤ C)
    (h4 : H4rest L (fun n n' => Laps.Near (blk long M M) (blk long M n) (blk long M n')))
    (h5 : ∃ N, ∀ n n', N ≤ n → Consec long M n n' → ¬ Opposite (L.dir n) (L.dir n'))
    (h6 : ∃ N, ∀ n n', N ≤ n → Consec long M n n' →
      Genuine (L.W (n % M)) (turns s (L.S (n+1)) (L.e n' - L.S (n+1))) (L.W (n' % M))) :
    ((∀ i, i < M → long i = false) → HighwayType s) ∧ ((∃ i, i < M ∧ long i = true) → SqrtLimit s) :=
  Thm12.Overview.theorem12 hs hM L long (hyp_of_finite L fin cover h1 h2 h2' h3 h4 h5 h6)

end Thm12x
#print axioms Thm12x.white_of_finite
#print axioms Thm12x.theorem12_finite
