/-
補題9 (notes/NO_MIDDLE.ja.md 7.9) の有限状態の部分。Lean 4 core のみ。
記録 j でのアリから見た箱の中身を番号 w j (< K) で表す。箱の中身が次の記録まで続くかと次の箱の中身を
決める (G : 番号 → 次の番号、続かなければ none)。この2つは手の証明の部分。
ここで示すのは: 記録が K 回より多く続けば、そこから先は永遠に続く (くり返しになる)。
したがって平行移動にならない軌道では、続く長さは K 以下。
-/
namespace NoMiddle2

def iterG (G : Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, x => some x
  | t + 1, x => (iterG G t x).bind G

theorem iterG_add (G : Nat → Option Nat) (a b x : Nat) :
    iterG G (a + b) x = (iterG G a x).bind (iterG G b) := by
  induction b with
  | zero => simp only [Nat.add_zero, iterG]; cases iterG G a x <;> rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [iterG, ih]
    cases iterG G a x <;> simp [Option.bind]

/-- 鳩の巣: K+1 個の値がすべて K 未満なら、2つが等しい -/
theorem pigeon : ∀ (K : Nat) (w : Nat → Nat), (∀ j, j ≤ K → w j < K) →
    ∃ i j, i < j ∧ j ≤ K ∧ w i = w j := by
  intro K
  induction K with
  | zero => intro w h; have := h 0 (Nat.le_refl _); omega
  | succ K ih =>
    intro w h
    by_cases hex : ∃ i, i ≤ K ∧ w i = w (K + 1)
    · obtain ⟨i, hi, he⟩ := hex
      exact ⟨i, K + 1, by omega, Nat.le_refl _, he⟩
    · let v := w (K + 1)
      let w' : Nat → Nat := fun j => if w j = K then v else w j
      have h' : ∀ j, j ≤ K → w' j < K := by
        intro j hj
        simp only [w']
        by_cases hj2 : w j = K
        · rw [if_pos hj2]
          have hv : v < K + 1 := h (K + 1) (Nat.le_refl _)
          have hvK : v ≠ K := by
            intro e; exact hex ⟨j, hj, by rw [hj2]; exact e.symm⟩
          omega
        · rw [if_neg hj2]; have := h j (by omega); omega
      obtain ⟨i, j, hij, hjK, he⟩ := ih w' h'
      simp only [w'] at he
      by_cases hi : w i = K <;> by_cases hj : w j = K
      · exact ⟨i, j, hij, by omega, by rw [hi, hj]⟩
      · rw [if_pos hi, if_neg hj] at he
        exact absurd ⟨j, by omega, he.symm⟩ hex
      · rw [if_neg hi, if_pos hj] at he
        exact absurd ⟨i, by omega, he⟩ hex
      · rw [if_neg hi, if_neg hj] at he
        exact ⟨i, j, hij, by omega, he⟩

/-- 補題9の有限状態の部分: 記録 0, …, n が続き (各記録の番号から次が決まり)、番号がどれも K 未満で
n ≥ K なら、列は永遠に続く。 -/
theorem lemma9_core (G : Nat → Option Nat) (w : Nat → Nat) (K n : Nat)
    (hrun : ∀ j, j < n → G (w j) = some (w (j + 1)))
    (hK : ∀ j, j ≤ n → w j < K) (hn : K ≤ n) :
    ∀ t, iterG G t (w 0) ≠ none := by
  have hreach : ∀ j, j ≤ n → iterG G j (w 0) = some (w j) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => simp only [iterG, ih (by omega), Option.bind, hrun j (by omega)]
  obtain ⟨i, j, hij, hjK, he⟩ := pigeon K w (fun j hj => hK j (by omega))
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases ht : t ≤ j
    · rw [hreach t (by omega)]; simp
    · obtain ⟨b, rfl⟩ : ∃ b, t = j + b := ⟨t - j, by omega⟩
      have e1 := iterG_add G j b (w 0)
      have e2 := iterG_add G i b (w 0)
      rw [hreach j (by omega)] at e1
      rw [hreach i (by omega)] at e2
      simp only [Option.bind] at e1 e2
      rw [e1, ← he, ← e2]
      exact ih (i + b) (by omega)

end NoMiddle2
