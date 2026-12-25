/-
「中間なし」の条件つき定理2 (notes/NO_MIDDLE.ja.md) の Lean 版。Lean 4 core のみ。
`State`, `step`, `run` は offroad-ant さんの Langton97.lean と同じ定義 (MIT)。
-/
namespace Langton

structure State where
  black : Int → Int → Bool
  x : Int
  y : Int
  dx : Int
  dy : Int

def step (s : State) : State :=
  let b := s.black s.x s.y
  let dx' := if b then -s.dy else s.dy
  let dy' := if b then s.dx else -s.dx
  { black := fun a c => if a = s.x ∧ c = s.y then !b else s.black a c
    x := s.x + dx'
    y := s.y + dy'
    dx := dx'
    dy := dy' }

/-- `n` 歩後の状態 -/
def at_ (s : State) : Nat → State
  | 0 => s
  | n + 1 => step (at_ s n)

/-- 向きが上下左右のどれか -/
def Unit4 (s : State) : Prop :=
  (s.dx = 1 ∧ s.dy = 0) ∨ (s.dx = -1 ∧ s.dy = 0) ∨ (s.dx = 0 ∧ s.dy = 1) ∨ (s.dx = 0 ∧ s.dy = -1)

/-- 出発点からの縦横のずれの大きいほう -/
def dist (s : State) (n : Nat) : Nat :=
  max ((at_ s n).x - s.x).natAbs ((at_ s n).y - s.y).natAbs

/-- 距離 `R(t)`: `t` 歩目までの `dist` の最大 -/
def R (s : State) : Nat → Nat
  | 0 => 0
  | n + 1 => max (R s n) (dist s (n + 1))

theorem unit_step {s : State} (h : Unit4 s) : Unit4 (step s) := by
  unfold Unit4 step at *
  by_cases b : s.black s.x s.y <;> simp [b] <;> omega

theorem unit_at {s : State} (h : Unit4 s) : ∀ n, Unit4 (at_ s n)
  | 0 => h
  | n + 1 => unit_step (unit_at h n)

theorem dist_succ {s : State} (h : Unit4 s) (n : Nat) : dist s (n + 1) ≤ dist s n + 1 := by
  have u := unit_at h (n + 1)
  have ex : (at_ s (n+1)).x = (at_ s n).x + (at_ s (n+1)).dx := rfl
  have ey : (at_ s (n+1)).y = (at_ s n).y + (at_ s (n+1)).dy := rfl
  unfold dist Unit4 at *
  omega

theorem dist_le_R (s : State) : ∀ n, dist s n ≤ R s n
  | 0 => by simp [dist, R, at_]
  | n + 1 => by simp only [R]; omega

theorem R_succ {s : State} (h : Unit4 s) (n : Nat) : R s (n + 1) ≤ R s n + 1 := by
  have a := dist_succ h n
  have b := dist_le_R s n
  simp only [R]; omega

/-- 1ずつしか増えない列は、途中の値を必ず取る -/
theorem hits {f : Nat → Nat} (h1 : ∀ n, f (n+1) ≤ f n + 1) (v : Nat) (h0 : f 0 ≤ v) :
    ∀ t, v ≤ f t → ∃ s, s ≤ t ∧ f s = v
  | 0, h => ⟨0, Nat.le_refl 0, by omega⟩
  | t + 1, h => by
    by_cases g : v ≤ f t
    · obtain ⟨s, hs, e⟩ := hits h1 v h0 t g
      exact ⟨s, by omega, e⟩
    · exact ⟨t + 1, Nat.le_refl _, by have := h1 t; omega⟩

/-- 列についての定理2(b)。`ρ = r₀ + j h` まで届くには `c(ρ² - hρ - r₀² + h r₀)/(2h)` 歩以上かかる。 -/
theorem square_cost {f : Nat → Nat} (h1 : ∀ n, f (n+1) ≤ f n + 1) (h c r₀ : Nat)
    (h0 : f 0 ≤ r₀)
    (cost : ∀ s t, s ≤ t → r₀ ≤ f s → f s + h ≤ f t → s + c * f s ≤ t) :
    ∀ j t, r₀ + j * h ≤ f t →
      c * ((r₀ + j*h) * (r₀ + j*h)) + c * (h * r₀)
        ≤ 2 * h * t + c * (h * (r₀ + j*h)) + c * (r₀ * r₀)
  | 0, t, _ => by simp; omega
  | j + 1, t, ht => by
    have e : r₀ + (j+1)*h = (r₀ + j*h) + h := by rw [Nat.succ_mul]; omega
    rw [e] at ht ⊢
    generalize hr : r₀ + j*h = r at *
    obtain ⟨s, hs, es⟩ := hits h1 r (by omega) t (by omega)
    have ih := square_cost h1 h c r₀ h0 cost j s (by omega)
    rw [hr] at ih
    have k := cost s t hs (by omega) (by omega)
    rw [es] at k
    have k2 := Nat.mul_le_mul_left (2*h) k
    have e1 : c * ((r+h)*(r+h)) = c*(r*r) + 2*(c*(h*r)) + c*(h*h) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm r h]; omega
    have e2 : c * (h*(r+h)) = c*(h*r) + c*(h*h) := by simp only [Nat.mul_add]
    have e3 : 2*h*(s + c*r) = 2*h*s + 2*(c*(h*r)) := by
      rw [Nat.mul_add]; congr 1
      simp only [Nat.mul_assoc]; congr 1
      rw [Nat.mul_left_comm]
    rw [e1, e2]; rw [e3] at k2; omega

/-- **定理2(b)** ラングトンのアリで、距離を `h` のばすたびに `c * 距離` 歩以上かかるなら、
    `r₀ + j h` まで届いた時刻 `t` は `2ht ≥ c(ρ² - hρ - r₀² + h r₀)` を満たす。
    つまり `R(t)` は `√(2ht/c)` に定数を足した程度以下。黒マスの数に条件はない。 -/
theorem ant_upper {s : State} (hs : Unit4 s) (h c r₀ : Nat)
    (cost : ∀ a b, a ≤ b → r₀ ≤ R s a → R s a + h ≤ R s b → a + c * R s a ≤ b)
    (j t : Nat) (ht : r₀ + j * h ≤ R s t) :
    c * ((r₀ + j*h) * (r₀ + j*h)) + c * (h * r₀)
      ≤ 2 * h * t + c * (h * (r₀ + j*h)) + c * (r₀ * r₀) :=
  square_cost (R_succ hs) h c r₀ (by simp [R]) cost j t ht

/-! ## 定理2(a): 踏んだマスの数と距離 -/

theorem R_mono (s : State) : ∀ {m n}, m ≤ n → R s m ≤ R s n
  | m, 0, h => by have : m = 0 := by omega
                  subst this; exact Nat.le_refl _
  | m, n + 1, h => by
    by_cases e : m = n + 1
    · subst e; exact Nat.le_refl _
    · have := R_mono s (m := m) (n := n) (by omega)
      simp only [R]; omega

/-- 重複のない列が別の列に含まれるなら、長さはそれ以下 -/
theorem length_le_of_nodup {α} [DecidableEq α] : ∀ (l m : List α), l.Nodup → (∀ a ∈ l, a ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => by simp
  | a :: l, m, hn, hs => by
    have hn' := List.nodup_cons.1 hn
    have ha : a ∈ m := hs a (by simp)
    have := length_le_of_nodup l (m.erase a) hn'.2 (fun b hb =>
      (List.mem_erase_of_ne (by intro e; subst e; exact hn'.1 hb)).2 (hs b (by simp [hb])))
    have hl := List.length_erase_of_mem ha
    have hp : 0 < m.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- 一辺 `2r+1` の正方形 -/
def box (x y : Int) (r : Nat) : List (Int × Int) :=
  (List.range (2*r+1)).flatMap fun (i : Nat) => (List.range (2*r+1)).map fun (j : Nat) => (x - (r:Int) + (i:Int), y - (r:Int) + (j:Int))

theorem box_length (x y : Int) (r : Nat) : (box x y r).length = (2*r+1) * (2*r+1) := by
  simp [box, List.length_flatMap, List.map_const', List.sum_replicate_nat]

theorem mem_box {x y a b : Int} {r : Nat} (h : max (a - x).natAbs (b - y).natAbs ≤ r) :
    (a, b) ∈ box x y r := by
  simp only [box, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨(a - x + r).toNat, by omega, (b - y + r).toNat, by omega, ?_⟩
  ext <;> simp <;> omega

/-- **定理2(a)** `l` が `t` 歩目までに踏んだ相異なるマスの列なら、その個数は `(2R(t)+1)²` 以下。
    平均の訪問回数が `M` 以下 (`t ≤ M * 個数 + C`) なら `t ≤ M(2R(t)+1)² + C`。 -/
theorem ant_lower (s : State) (t M C : Nat) (l : List (Int × Int)) (hn : l.Nodup)
    (hl : ∀ p ∈ l, ∃ n, n ≤ t ∧ p = ((at_ s n).x, (at_ s n).y))
    (hM : t ≤ M * l.length + C) :
    t ≤ M * ((2 * R s t + 1) * (2 * R s t + 1)) + C := by
  have hb : l.length ≤ (2 * R s t + 1) * (2 * R s t + 1) := by
    rw [← box_length s.x s.y (R s t)]
    refine length_le_of_nodup _ _ hn fun p hp => ?_
    obtain ⟨n, hn, e⟩ := hl p hp
    subst e
    exact mem_box (Nat.le_trans (dist_le_R s n) (R_mono s hn))
  exact Nat.le_trans hM (Nat.add_le_add_right (Nat.mul_le_mul_left M hb) C)

end Langton

#print axioms Langton.ant_upper
#print axioms Langton.ant_lower
