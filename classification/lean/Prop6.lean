/-
命題6 (notes/NO_MIDDLE.ja.md 7.7) の (1) の中心部分 (数の部分)。Lean 4 core のみ。
ブロックの長さ S 0 = 1, S 1 = 2, S (k+2) = (S (k+1))^2。r k = S (k+1) / S k。
digit k c = (c / S k) % r k。切り口 c の長さ S k のブロックが前線 f までに閉じた: (c / S k + 1)·S k ≤ f。
示すこと: 前線より西の2本の切り口 c, c' (c, c' < f) で、どちらも長さ S (j+1) のブロックがまだ閉じておらず、
digit 0 … digit j が同じなら、c = c'。
(道が切り口 c を高さ digit_0 + … + digit_k で渡り直し、記録が (digit_0, …, digit_j) になることは手の証明の部分。)
-/
namespace NoMiddle2

def S : Nat → Nat
  | 0 => 1
  | 1 => 2
  | k + 2 => S (k + 1) * S (k + 1)

def r : Nat → Nat
  | 0 => 2
  | k + 1 => S (k + 1)

theorem S_succ (k : Nat) : S (k + 1) = S k * r k := by
  cases k with
  | zero => rfl
  | succ k => rfl

theorem S_pos : ∀ k, 0 < S k
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have := S_pos (k + 1)
    show 0 < S (k + 1) * S (k + 1)
    exact Nat.mul_pos this this

theorem r_pos (k : Nat) : 0 < r k := by
  cases k with
  | zero => decide
  | succ k => exact S_pos (k + 1)

def digit (k c : Nat) : Nat := (c / S k) % r k

/-- 余りを1桁ずつほどく: c % S (k+1) = c % S k + S k · digit k c -/
theorem mod_succ (k c : Nat) : c % S (k + 1) = c % S k + S k * digit k c := by
  rw [S_succ]
  have hs := S_pos k
  have hr := r_pos k
  have e1 := Nat.div_add_mod c (S k)
  have e2 := Nat.div_add_mod (c / S k) (r k)
  have l1 := Nat.mod_lt c hs
  have l2 := Nat.mod_lt (c / S k) hr
  simp only [digit]
  -- c = (S k * r k) * q + (c % S k + S k * digit)
  have hc : c = (S k * r k) * ((c / S k) / r k) + (c % S k + S k * ((c / S k) % r k)) := by
    have : S k * (c / S k) = S k * (r k * ((c / S k) / r k) + (c / S k) % r k) := by rw [e2]
    rw [Nat.mul_add, ← Nat.mul_assoc] at this
    omega
  have hlt : c % S k + S k * ((c / S k) % r k) < S k * r k := by
    have : S k * ((c / S k) % r k) + S k ≤ S k * r k := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ l2
    omega
  conv => lhs; rw [hc]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem digits_determine (j c c' : Nat) (h : ∀ k, k ≤ j → digit k c = digit k c') :
    c % S (j + 1) = c' % S (j + 1) := by
  induction j with
  | zero =>
    rw [mod_succ, mod_succ, h 0 (Nat.le_refl _)]
    simp [S, Nat.mod_one]
  | succ j ih =>
    rw [mod_succ (j + 1) c, mod_succ (j + 1) c', ih (fun k hk => h k (by omega)),
      h (j + 1) (Nat.le_refl _)]

def Closed (k c f : Nat) : Prop := (c / S k + 1) * S k ≤ f

/-- まだ閉じていないブロックは、前線 f を含むブロック -/
theorem open_block (k c f : Nat) (hc : c < f) (ho : ¬ Closed k c f) : c / S k = f / S k := by
  simp only [Closed] at ho
  have hs := S_pos k
  have e := Nat.div_add_mod c (S k)
  have l := Nat.mod_lt c hs
  have h1 : (c / S k) * S k ≤ f := by
    have : S k * (c / S k) = (c / S k) * S k := Nat.mul_comm _ _
    omega
  have h2 : f < (c / S k + 1) * S k := by omega
  -- f / S k = c / S k
  have hd1 : c / S k ≤ f / S k := (Nat.le_div_iff_mul_le hs).mpr h1
  have hd2 : f / S k < c / S k + 1 := (Nat.div_lt_iff_lt_mul hs).mpr h2
  omega

/-- 命題6 (1) の中心: 長さ S (j+1) のブロックがどちらも閉じていない、前線より西の2本の切り口で、
digit 0 … digit j が同じなら、同じ切り口。 -/
theorem prop6_core (j c c' f : Nat) (hc : c < f) (hc' : c' < f)
    (ho : ¬ Closed (j + 1) c f) (ho' : ¬ Closed (j + 1) c' f)
    (hd : ∀ k, k ≤ j → digit k c = digit k c') : c = c' := by
  have q1 := open_block (j + 1) c f hc ho
  have q2 := open_block (j + 1) c' f hc' ho'
  have m := digits_determine j c c' hd
  have e1 := Nat.div_add_mod c (S (j + 1))
  have e2 := Nat.div_add_mod c' (S (j + 1))
  rw [q1] at e1; rw [q2] at e2
  omega

/-- 閉じ方は入れ子: 長さ S (k+1) のブロックが閉じていれば、長さ S k のブロックも閉じている。
(記録の長さが「閉じたブロックの数」と一致することに使う。) -/
theorem closed_mono (k c f : Nat) (h : Closed (k + 1) c f) : Closed k c f := by
  simp only [Closed] at h ⊢
  have hs := S_pos k
  have hr := r_pos k
  rw [S_succ] at h
  -- c / S k < (c / (S k * r k) + 1) * r k
  have e := Nat.div_add_mod (c / S k) (r k)
  have l := Nat.mod_lt (c / S k) hr
  have hdiv : c / (S k * r k) = (c / S k) / r k := (Nat.div_div_eq_div_mul c (S k) (r k)).symm
  rw [hdiv] at h
  have : c / S k + 1 ≤ ((c / S k) / r k + 1) * r k := by
    rw [Nat.add_mul, Nat.one_mul]
    have : r k * ((c / S k) / r k) = ((c / S k) / r k) * r k := Nat.mul_comm _ _
    omega
  have := Nat.mul_le_mul_right (S k) this
  rw [Nat.mul_assoc, Nat.mul_comm (r k) (S k)] at this
  omega

end NoMiddle2
