import Thm12.Statement
/-
定理12のLean化 3: 道具 (鳩の巣、有限の表、訪問回数の平行移動、語と時刻)
-/
namespace Thm12

/-- 鳩の巣 -/
theorem pigeon {α : Type} : ∀ (k : Nat) (l : List α) (f : Nat → α), l.length ≤ k → (∀ n, f n ∈ l) →
    ∃ i j, i < j ∧ f i = f j := by
  intro k
  induction k with
  | zero =>
    intro l f h1 h2
    have := h2 0
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp at h2
  | succ k ih =>
    intro l f h1 h2
    by_cases h : ∃ j, 0 < j ∧ f 0 = f j
    · obtain ⟨j, a1, a2⟩ := h; exact ⟨0, j, a1, a2⟩
    · classical
      have key : ∀ n, f (n+1) ∈ l.filter (fun x => decide (x ≠ f 0)) := fun n => by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨h2 _, fun e => h ⟨n+1, by omega, e.symm⟩⟩
      have hl : (l.filter (fun x => decide (x ≠ f 0))).length < l.length := by
        apply List.length_filter_lt_length_iff_exists.2
        exact ⟨f 0, h2 0, by simp⟩
      obtain ⟨i, j, a1, a2⟩ := ih _ (fun n => f (n+1)) (by omega) key
      exact ⟨i+1, j+1, by omega, a2⟩

/-- 長さ `n` の列の全体 -/
def tuples {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => (tuples l n).flatMap fun w => l.map fun c => c :: w

theorem mem_tuples {α : Type} (l : List α) : ∀ (w : List α), (∀ c ∈ w, c ∈ l) → w ∈ tuples l w.length
  | [], _ => by simp [tuples]
  | c :: w, h => by
    simp only [List.length_cons, tuples, List.mem_flatMap, List.mem_map]
    exact ⟨w, mem_tuples l w (fun x hx => h x (by simp [hx])), c, h c (by simp), rfl⟩

theorem mem_bools (c : Bool) : c ∈ [true, false] := by cases c <;> simp

def units : List V := [⟨1,0⟩, ⟨-1,0⟩, ⟨0,1⟩, ⟨0,-1⟩]
theorem mem_units {v : V} (h : U v) : v ∈ units := by simpa [units, U] using h

/-- 縦横とも `C` 以内のベクトルの表 -/
def box (C : Nat) : List V :=
  (List.range (2*C+1)).flatMap fun (i : Nat) => (List.range (2*C+1)).map fun (j : Nat) => ⟨(i:Int) - C, (j:Int) - C⟩

theorem mem_box {v : V} {C : Nat} (h : v.nrm ≤ C) : v ∈ box C := by
  simp only [box, List.mem_flatMap, List.mem_map, List.mem_range]
  simp only [V.nrm] at h
  refine ⟨(v.x + C).toNat, by omega, (v.y + C).toNat, by omega, ?_⟩
  rw [V.eq_iff]; constructor <;> simp <;> omega

/-- 有限の表の上では、証人を一様に選べる -/
theorem list_bound {α : Type} (Q : α → Nat → Prop) : ∀ l : List α, (∀ x ∈ l, ∃ z, Q x z) →
    ∃ K, ∀ x ∈ l, ∃ z, z ≤ K ∧ Q x z
  | [], _ => ⟨0, by simp⟩
  | x :: l, h => by
    obtain ⟨K, hK⟩ := list_bound Q l (fun y hy => h y (by simp [hy]))
    obtain ⟨z, hz⟩ := h x (by simp)
    refine ⟨max K z, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with e | e
    · subst e; exact ⟨z, by omega, hz⟩
    · obtain ⟨z', h1, h2⟩ := hK y e; exact ⟨z', by omega, h2⟩

theorem len_bound (l : List (List Bool)) : ∃ ℓ, ∀ w ∈ l, w.length ≤ ℓ := by
  obtain ⟨K, hK⟩ := list_bound (fun (w : List Bool) z => w.length ≤ z) l (fun w _ => ⟨w.length, Nat.le_refl _⟩)
  exact ⟨K, fun w hw => by obtain ⟨z, h1, h2⟩ := hK w hw; omega⟩

/-- 性質をもつ最小の数 -/
theorem least (Q : Nat → Prop) (h : ∃ z, Q z) : ∃ z, Q z ∧ ∀ y, y < z → ¬ Q y := by
  obtain ⟨z, hz⟩ := h
  induction z using Nat.strongRecOn with
  | _ z ih =>
    by_cases g : ∃ y, y < z ∧ Q y
    · obtain ⟨y, h1, h2⟩ := g; exact ih y h1 h2
    · exact ⟨z, hz, fun y h1 h2 => g ⟨y, h1, h2⟩⟩

theorem max_index (f : Nat → Nat) : ∀ P, 0 < P → ∃ i, i < P ∧ ∀ j, j < P → f j ≤ f i
  | 0, h => by omega
  | 1, _ => ⟨0, by omega, fun j hj => by have : j = 0 := by omega
                                         subst this; exact Nat.le_refl _⟩
  | P+2, _ => by
    obtain ⟨i, h1, h2⟩ := max_index f (P+1) (by omega)
    by_cases h : f (P+1) ≤ f i
    · refine ⟨i, by omega, fun j hj => ?_⟩
      by_cases e : j = P+1
      · subst e; exact h
      · exact h2 j (by omega)
    · refine ⟨P+1, by omega, fun j hj => ?_⟩
      by_cases e : j = P+1
      · subst e; exact Nat.le_refl _
      · have := h2 j (by omega); omega

theorem bound_index (f : Nat → Nat) (P : Nat) : ∃ K, ∀ j, j < P → f j ≤ K := by
  rcases Nat.eq_zero_or_pos P with h | h
  · exact ⟨0, fun j hj => by omega⟩
  · obtain ⟨i, _, h2⟩ := max_index f P h; exact ⟨f i, h2⟩

/-! ## 訪問回数 -/

theorem cnt_shift (s : State) {c c' : V} {lo lo' : Nat} : ∀ n,
    (∀ j, j < n → (p s (lo+j) = c ↔ p s (lo'+j) = c')) →
    cnt s c (lo+n) + cnt s c' lo' = cnt s c' (lo'+n) + cnt s c lo := by
  intro n
  induction n with
  | zero => intro _; simp; omega
  | succ n ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    show cnt s c (lo+n+1) + _ = cnt s c' (lo'+n+1) + _
    rw [cnt, cnt]
    by_cases g : p s (lo+n) = c
    · rw [if_pos g, if_pos (h2.1 g)]; omega
    · rw [if_neg g, if_neg (fun g' => g (h2.2 g'))]; omega

theorem cnt_none (s : State) (c : V) (n : Nat) (h : ∀ v, v < n → p s v ≠ c) : cnt s c n = 0 := by
  have := cnt_const s c 0 n (fun v _ h2 => h v (by omega))
  rw [Nat.zero_add] at this; rw [this]; rfl

theorem b_white {s : State} {t : Nat} (h : s.black (p s t).x (p s t).y = false) :
    b s t = (cnt s (p s t) t % 2 == 1) := by rw [b_eq, h]; simp

/-! ## 語と時刻 -/

theorem turns_length (s : State) (t n : Nat) : (turns s t n).length = n := by simp [turns]

theorem turns_get (s : State) (t n j : Nat) (h : j < n) : (turns s t n).getD j false = b s (t+j) := by
  simp [turns, List.getD_eq_getElem?_getD, h]

theorem turns_ext {s : State} {t t' n : Nat} (h : turns s t n = turns s t' n) (j : Nat) (hj : j < n) :
    b s (t+j) = b s (t'+j) := by
  rw [← turns_get s t n j hj, h, turns_get s t' n j hj]

theorem turns_mem (s : State) (t n : Nat) : turns s t n ∈ tuples [true, false] n := by
  have := mem_tuples [true,false] (turns s t n) (fun c _ => mem_bools c)
  rwa [turns_length] at this

theorem rep_length (w : List Bool) : ∀ k, (rep k w).length = k * w.length
  | 0 => by simp [rep]
  | k+1 => by rw [rep, List.length_append, rep_length w k, Nat.succ_mul]; omega

theorem rep_get (w : List Bool) : ∀ k j, j < k * w.length → (rep k w).getD j false = w.getD (j % w.length) false
  | 0, j, h => by omega
  | k+1, j, h => by
    rw [rep, List.getD_eq_getElem?_getD, List.getElem?_append]
    rw [Nat.succ_mul] at h
    split
    · next g => rw [Nat.mod_eq_of_lt g, List.getD_eq_getElem?_getD]
    · next g =>
      rw [← List.getD_eq_getElem?_getD, rep_get w k (j - w.length) (by omega)]
      congr 1
      rw [Nat.mod_eq_sub_mod (a := j) (by omega)]

/-- 語のとおりに歩いた後の向き -/
theorem d_word (s : State) : ∀ (w : List Bool) (t : Nat), (∀ j, j < w.length → b s (t+j) = w.getD j false) →
    d s (t + w.length) = turnW w (d s t)
  | [], t, _ => rfl
  | c :: w, t, h => by
    have h0 := h 0 (by simp)
    have := d_word s w (t+1) (fun j hj => by
      have := h (j+1) (by simp; omega)
      rw [show t + 1 + j = t + (j+1) by omega, this]; simp)
    rw [show t + (c :: w).length = t + 1 + w.length by simp; omega, this, turnW, d_succ]
    simp at h0; rw [h0]

end Thm12
