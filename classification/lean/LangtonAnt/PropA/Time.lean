import LangtonAnt.Design.View
/-! # The colour of a square is decided by the last visit -/
namespace Langton.PropA
open Langton.Design

theorem bl_step (Y : State) (z : Pt) : bl (step Y) z = if z = pos Y then !turnAt Y 0 else bl Y z := by
  show (step Y).black z.x z.y = _
  have e : turnAt Y 0 = Y.black Y.x Y.y := rfl
  by_cases h : z = pos Y
  · subst h; rw [if_pos rfl, e]; simp [step, pos]
  · rw [if_neg h]
    have : ¬ (z.x = Y.x ∧ z.y = Y.y) := fun ⟨h1, h2⟩ => h (by cases z; simp_all [pos])
    simp [step, bl, this]

/-- never met: the colour is the first one -/
theorem colour_none {s : State} {z : Pt} : ∀ {T : Nat}, (∀ t, t < T → pos (run t s) ≠ z) → bl (run T s) z = bl s z
  | 0, _ => rfl
  | T + 1, h => by
    rw [run_succ, bl_step, if_neg fun e => h T (by omega) e.symm]
    exact colour_none fun t ht => h t (by omega)

/-- met last at the time `t` -/
theorem colour_last {s : State} {z : Pt} {t : Nat} (ht : pos (run t s) = z) : ∀ {T : Nat}, t < T → (∀ u, t < u → u < T → pos (run u s) ≠ z) →
    bl (run T s) z = !turnAt s t
  | 0, h, _ => by omega
  | T + 1, h, hu => by
    rw [run_succ, bl_step]
    by_cases hT : t = T
    · subst hT; rw [if_pos ht.symm, turnAt_run]; rfl
    · rw [if_neg fun e => hu T (by omega) (by omega) e.symm]
      exact colour_last ht (by omega) fun u h1 h2 => hu u h1 (by omega)

theorem last_visit (s : State) (z : Pt) : ∀ T, (∀ t, t < T → pos (run t s) ≠ z) ∨ ∃ t, t < T ∧ pos (run t s) = z ∧ ∀ u, t < u → u < T → pos (run u s) ≠ z
  | 0 => .inl fun t h => by omega
  | T + 1 => by
    by_cases hT : pos (run T s) = z
    · exact .inr ⟨T, by omega, hT, fun u h1 h2 => by omega⟩
    · rcases last_visit s z T with h | ⟨t, h1, h2, h3⟩
      · left; intro t ht
        by_cases e : t = T
        · subst e; exact hT
        · exact h t (by omega)
      · right; refine ⟨t, by omega, h2, fun u h4 h5 => ?_⟩
        by_cases e : u = T
        · subst e; exact hT
        · exact h3 u h4 (by omega)

/-- the ant turns left on black -/
theorem turn_colour (s : State) (T : Nat) : turnAt s T = bl (run T s) (pos (run T s)) := rfl

/-! ### Copying from two laps earlier -/

section
variable (ul : Nat → Nat)
/-- the time at which unit `n` begins -/
def tm : Nat → Nat
  | 0 => 0
  | n + 1 => tm n + ul n

theorem tm_mono {n m : Nat} (h : n ≤ m) : tm ul n ≤ tm ul m := by
  induction m with
  | zero => obtain rfl : n = 0 := by omega
            exact Nat.le_refl _
  | succ m ih =>
    by_cases e : n = m + 1
    · rw [e]; exact Nat.le_refl _
    · have := ih (by omega); rw [tm]; omega

theorem tm_decode : ∀ (n : Nat) {t : Nat}, t < tm ul n → ∃ n' m', t = tm ul n' + m' ∧ m' < ul n' ∧ n' < n
  | 0, t, h => by rw [tm] at h; omega
  | n + 1, t, h => by
    rw [tm] at h
    by_cases h1 : t < tm ul n
    · obtain ⟨n', m', a, b, c⟩ := tm_decode n h1; exact ⟨n', m', a, b, by omega⟩
    · exact ⟨n, t - tm ul n, by omega, by omega, by omega⟩

theorem tm_lt {n m n' m' : Nat} (h : tm ul n + m < tm ul n' + m') (hm' : m' < ul n') : n < n' ∨ n = n' ∧ m < m' := by
  rcases Nat.lt_trichotomy n n' with h1 | h1 | h1
  · exact .inl h1
  · subst h1; exact .inr ⟨rfl, by omega⟩
  · have := tm_mono ul (show n' + 1 ≤ n by omega); rw [tm] at this; omega

theorem tm_lt' {n m n' m' : Nat} (h : n < n' ∨ n = n' ∧ m < m') (hm : m < ul n) : tm ul n + m < tm ul n' + m' := by
  rcases h with h | ⟨rfl, h⟩
  · have := tm_mono ul (show n + 1 ≤ n' by omega); rw [tm] at this; omega
  · omega

/-- The unit `n` follows its word if everything it meets was met in the same way by the unit `n - K`. -/
theorem copy_unit {s : State} {lt : Nat → Nat → Bool} {cell : Nat → Nat → Pt} {K M : Nat}
    (hpos : ∀ n m, m < ul n → (∀ t, t < tm ul n + m → ∃ n' m', t = tm ul n' + m' ∧ m' < ul n' ∧ turnAt s t = lt n' m') → pos (run (tm ul n + m) s) = cell n m)
    (known : ∀ n, n < M → ∀ m, m < ul n → turnAt s (tm ul n + m) = lt n m)
    (copy : ∀ n, M ≤ n → ∀ m, m < ul n → ∃ (D : Nat → Nat), K ≤ n ∧ 0 < K ∧ D n ≤ m ∧ m - D n < ul (n - K) ∧ lt (n - K) (m - D n) = lt n m ∧
      (∀ n' m', (n' < n ∨ n' = n ∧ m' < m) → m' < ul n' → cell n' m' = cell n m →
        K ≤ n' ∧ D n' ≤ m' ∧ m' - D n' < ul (n' - K) ∧ cell (n' - K) (m' - D n') = cell (n - K) (m - D n) ∧ lt (n' - K) (m' - D n') = lt n' m') ∧
      (∀ n' m', (n' < n - K ∨ n' = n - K ∧ m' < m - D n) → m' < ul n' → cell n' m' = cell (n - K) (m - D n) →
        m' + D (n' + K) < ul (n' + K) ∧ cell (n' + K) (m' + D (n' + K)) = cell n m) ∧
      bl s (cell n m) = false ∧ bl s (cell (n - K) (m - D n)) = false) :
    ∀ n m, m < ul n → turnAt s (tm ul n + m) = lt n m := by
  have key : ∀ T n m, tm ul n + m = T → m < ul n → turnAt s T = lt n m := by
    intro T
    induction T using Nat.strongRecOn with
    | _ T ih =>
      intro n m hT hm
      by_cases hn : n < M
      · rw [← hT]; exact known n hn m hm
      obtain ⟨D, k0, k1, d1, d2, d3, down, up, w1, w2⟩ := copy n (by omega) m hm
      -- everything before is known
      have dec : ∀ t, t < T → ∃ n' m', t = tm ul n' + m' ∧ m' < ul n' ∧ (n' < n ∨ n' = n ∧ m' < m) ∧ turnAt s t = lt n' m' := by
        intro t ht
        have : ∃ n' m', t = tm ul n' + m' ∧ m' < ul n' := by
          by_cases h : t < tm ul n
          · obtain ⟨n', m', a, b, _⟩ := tm_decode ul n h; exact ⟨n', m', a, b⟩
          · exact ⟨n, t - tm ul n, by omega, by omega⟩
        obtain ⟨n', m', a, b⟩ := this
        exact ⟨n', m', a, b, tm_lt ul (by omega) hm, ih t ht n' m' a.symm b⟩
      have ps : ∀ n' m', m' < ul n' → tm ul n' + m' ≤ T → pos (run (tm ul n' + m') s) = cell n' m' := by
        intro n' m' h1 h2
        refine hpos n' m' h1 fun t ht => ?_
        obtain ⟨a, b, c, d, _, e⟩ := dec t (by omega); exact ⟨a, b, c, d, e⟩
      have hT0 : tm ul (n - K) + (m - D n) < T := by rw [← hT]; exact tm_lt' ul (.inl (by omega)) d2
      -- the old time
      have old : turnAt s (tm ul (n - K) + (m - D n)) = lt n m := by rw [ih _ hT0 _ _ rfl d2, d3]
      rw [turn_colour, ps _ _ d2 (by omega)] at old
      rw [turn_colour, ← hT, ps _ _ hm (by omega), ← old]
      rcases last_visit s (cell n m) (tm ul n + m) with h | ⟨t, h1, h2, h3⟩
      · rw [colour_none h, w1, colour_none, w2]
        intro t ht e
        obtain ⟨n', m', a, b, c, _⟩ := dec t (by omega)
        subst a
        rw [ps _ _ b (by omega)] at e
        have o := tm_lt ul ht d2
        obtain ⟨u1, u2⟩ := up n' m' o b e
        have o' : n' + K < n ∨ n' + K = n ∧ m' + D (n' + K) < m := by
          rcases o with o | ⟨o, o2⟩
          · exact .inl (by omega)
          · right; have : n' + K = n := by omega
            rw [this]; exact ⟨rfl, by omega⟩
        have l := tm_lt' ul o' u1
        exact h _ l (by rw [ps _ _ u1 (by omega)]; exact u2)
      · obtain ⟨n', m', a, b, c, e⟩ := dec t (by omega)
        subst a
        rw [ps _ _ b (by omega)] at h2
        obtain ⟨c1, c2, c3, c4, c5⟩ := down n' m' c b h2
        rw [colour_last (by rw [ps _ _ b (by omega)]; exact h2) h1 h3, e, ← c5]
        have o : n' - K < n - K ∨ n' - K = n - K ∧ m' - D n' < m - D n := by
          rcases c with c | ⟨c, c'⟩
          · exact .inl (by omega)
          · subst c; exact .inr ⟨rfl, by omega⟩
        have l := tm_lt' ul o c3
        have hlt : tm ul (n' - K) + (m' - D n') < T := by omega
        rw [colour_last (t := tm ul (n' - K) + (m' - D n')) (by rw [ps _ _ c3 (by omega)]; exact c4) l, ih _ hlt _ _ rfl c3]
        intro u hu1 hu2 hu3
        obtain ⟨p, q, a', b', _, _⟩ := dec u (by omega)
        subst a'
        rw [ps _ _ b' (by omega)] at hu3
        have o2 := tm_lt ul hu2 d2
        obtain ⟨u1, u2⟩ := up p q o2 b' hu3
        have o3 := tm_lt ul hu1 b'
        have g1 : n' < p + K ∨ n' = p + K ∧ m' < q + D (p + K) := by
          rcases o3 with o3 | ⟨o3, o4⟩
          · exact .inl (by omega)
          · right; have : p + K = n' := by omega
            rw [this]; exact ⟨rfl, by omega⟩
        have g2 : p + K < n ∨ p + K = n ∧ q + D (p + K) < m := by
          rcases o2 with o | ⟨o, o2⟩
          · exact .inl (by omega)
          · right; have : p + K = n := by omega
            rw [this]; exact ⟨rfl, by omega⟩
        have l1 := tm_lt' ul g1 b
        have l2 := tm_lt' ul g2 u1
        exact h3 _ l1 l2 (by rw [ps _ _ u1 (by omega)]; exact u2)
  intro n m hm; exact key _ n m rfl hm
end

end Langton.PropA
