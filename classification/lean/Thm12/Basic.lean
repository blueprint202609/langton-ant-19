/-
定理12のLean化 1: アリ、軌道、軌道が有界でないこと。Lean 4 core のみ。
`State`, `step`, `at_`, `Unit4`, `dist`, `R` は NoMiddle.lean と同じ定義。
-/
namespace Thm12

structure State where
  black : Int → Int → Bool
  x : Int
  y : Int
  dx : Int
  dy : Int

/-- 黒なら左へ、白なら右へ90度曲がり、マスの色を変え、1マス進む -/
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

/-! ## ベクトル -/

structure V where
  x : Int
  y : Int
deriving DecidableEq

namespace V
theorem ext' {v w : V} (h1 : v.x = w.x) (h2 : v.y = w.y) : v = w := by
  cases v; cases w; simp_all
theorem eq_iff {v w : V} : v = w ↔ v.x = w.x ∧ v.y = w.y :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => ext' h.1 h.2⟩
instance : Add V := ⟨fun v w => ⟨v.x + w.x, v.y + w.y⟩⟩
instance : Sub V := ⟨fun v w => ⟨v.x - w.x, v.y - w.y⟩⟩
instance : Zero V := ⟨⟨0, 0⟩⟩
/-- 整数倍 -/
def sm (k : Int) (v : V) : V := ⟨k * v.x, k * v.y⟩
/-- 縦横の大きいほう -/
def nrm (v : V) : Nat := max v.x.natAbs v.y.natAbs
theorem nrm_le {v : V} {B : Nat} : v.nrm ≤ B ↔ -(B:Int) ≤ v.x ∧ v.x ≤ B ∧ -(B:Int) ≤ v.y ∧ v.y ≤ B := by
  unfold nrm; omega
@[simp] theorem add_x (v w : V) : (v + w).x = v.x + w.x := rfl
@[simp] theorem add_y (v w : V) : (v + w).y = v.y + w.y := rfl
@[simp] theorem sub_x (v w : V) : (v - w).x = v.x - w.x := rfl
@[simp] theorem sub_y (v w : V) : (v - w).y = v.y - w.y := rfl
@[simp] theorem zero_x : (0 : V).x = 0 := rfl
@[simp] theorem zero_y : (0 : V).y = 0 := rfl
@[simp] theorem sm_x (k : Int) (v : V) : (sm k v).x = k * v.x := rfl
@[simp] theorem sm_y (k : Int) (v : V) : (sm k v).y = k * v.y := rfl
end V

/-- 左 (`true`) か右 (`false`) へ90度回す -/
def tv (b : Bool) (v : V) : V := if b then ⟨-v.y, v.x⟩ else ⟨v.y, -v.x⟩

/-- 位置 -/
def p (s : State) (t : Nat) : V := ⟨(at_ s t).x, (at_ s t).y⟩
/-- 向き -/
def d (s : State) (t : Nat) : V := ⟨(at_ s t).dx, (at_ s t).dy⟩
/-- `t` 歩目の次の曲がり方。黒を読んで左なら `true` -/
def b (s : State) (t : Nat) : Bool := (at_ s t).black (at_ s t).x (at_ s t).y

/-- ベクトルの式を成分に分けて omega -/
macro "vomega" : tactic => `(tactic| (simp only [V.eq_iff, V.nrm_le, V.nrm, V.add_x, V.add_y, V.sub_x, V.sub_y, V.zero_x, V.zero_y, Ne] at * <;> omega))

theorem V.tri {u v w : V} {A B : Nat} (h1 : (u - v).nrm ≤ A) (h2 : (v - w).nrm ≤ B) : (u - w).nrm ≤ A + B := by
  vomega
theorem V.comm {u v : V} {A : Nat} (h1 : (u - v).nrm ≤ A) : (v - u).nrm ≤ A := by vomega

theorem d_succ (s : State) (t : Nat) : d s (t + 1) = tv (b s t) (d s t) := by
  simp only [d, b, tv, at_, step]
  by_cases h : (at_ s t).black (at_ s t).x (at_ s t).y = true <;> simp [h]

theorem p_succ (s : State) (t : Nat) : p s (t + 1) = p s t + d s (t + 1) := rfl

theorem black_succ (s : State) (t : Nat) (c : V) :
    (at_ s (t+1)).black c.x c.y = if c = p s t then !(b s t) else (at_ s t).black c.x c.y := by
  simp only [at_, step, p, V.eq_iff, b]

/-- 上下左右の単位ベクトル -/
def U (v : V) : Prop := v = ⟨1,0⟩ ∨ v = ⟨-1,0⟩ ∨ v = ⟨0,1⟩ ∨ v = ⟨0,-1⟩

theorem U_tv {v : V} (h : U v) (b : Bool) : U (tv b v) := by
  rcases h with h | h | h | h <;> subst h <;> cases b <;> simp [U, tv]

theorem U_d {s : State} (h : Unit4 s) (t : Nat) : U (d s t) := by
  induction t with
  | zero => simpa [U, d, at_, Unit4, V.eq_iff] using h
  | succ t ih => rw [d_succ]; exact U_tv ih _

theorem U_nrm {v : V} (h : U v) : v.nrm = 1 := by
  rcases h with h | h | h | h <;> subst h <;> rfl

/-- 位置は1歩で1ずつしか動かない -/
theorem p_near {s : State} (h : Unit4 s) (t n : Nat) : (p s (t + n) - p s t).nrm ≤ n := by
  induction n with
  | zero => simp [V.nrm]
  | succ n ih =>
    have := U_nrm (U_d h (t + n + 1))
    have e := p_succ s (t + n)
    rw [show t + (n+1) = t + n + 1 by omega]
    vomega

theorem p_near' {s : State} (h : Unit4 s) {t u n : Nat} (h1 : t ≤ u + n) (h2 : u ≤ t + n) :
    (p s t - p s u).nrm ≤ n := by
  rcases Nat.le_total t u with g | g
  · have := p_near h t (u - t); rw [show t + (u - t) = u by omega] at this; vomega
  · have := p_near h u (t - u); rw [show u + (t - u) = t by omega] at this; vomega

/-! ## 訪問の回数と色 -/

/-- 時刻 `t` より前に `c` を訪れた回数 -/
def cnt (s : State) (c : V) : Nat → Nat
  | 0 => 0
  | t + 1 => cnt s c t + (if p s t = c then 1 else 0)

theorem black_eq (s : State) (c : V) (t : Nat) :
    (at_ s t).black c.x c.y = (s.black c.x c.y != (cnt s c t % 2 == 1)) := by
  induction t with
  | zero => simp [at_, cnt]
  | succ t ih =>
    rw [black_succ]
    by_cases h : c = p s t
    · subst h
      have e : b s t = (at_ s t).black (p s t).x (p s t).y := rfl
      simp only [if_true, cnt, e, ih]
      rcases Nat.mod_two_eq_zero_or_one (cnt s (p s t) t) with g | g
      · have : (cnt s (p s t) t + 1) % 2 = 1 := by omega
        simp [g, this]
      · have : (cnt s (p s t) t + 1) % 2 = 0 := by omega
        simp [g, this]
    · have h' : ¬ p s t = c := fun e => h e.symm
      simp only [h, h', if_false, cnt, Nat.add_zero, ih]

/-- 読む色は、はじめの色と、それまでの訪問回数の偶奇で決まる -/
theorem b_eq (s : State) (t : Nat) :
    b s t = (s.black (p s t).x (p s t).y != (cnt s (p s t) t % 2 == 1)) :=
  black_eq s (p s t) t

theorem cnt_const (s : State) (c : V) (lo : Nat) : ∀ n, (∀ v, lo ≤ v → v < lo + n → p s v ≠ c) →
    cnt s c (lo + n) = cnt s c lo := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [show lo + (n+1) = lo + n + 1 by omega, cnt, ih (fun v h1 h2 => h v h1 (by omega)),
      if_neg (h (lo+n) (by omega) (by omega)), Nat.add_zero]

/-- 続いた2回の訪問では、曲がり方が違う -/
theorem alt (s : State) {u t : Nat} (h : u < t) (e : p s u = p s t)
    (no : ∀ v, u < v → v < t → p s v ≠ p s t) : b s t = !(b s u) := by
  have h1 := cnt_const s (p s t) (u+1) (t - (u+1)) (fun v h1 h2 => no v (by omega) (by omega))
  rw [show u + 1 + (t - (u+1)) = t by omega] at h1
  have h2 := black_eq s (p s t) t
  have h3 := black_eq s (p s t) (u+1)
  rw [h1, ← h3, black_succ, if_pos e.symm] at h2
  exact h2

/-- いちばん最近の訪問 -/
theorem last_visit (s : State) (c : V) : ∀ t, (∃ u, u < t ∧ p s u = c) →
    ∃ u, u < t ∧ p s u = c ∧ ∀ v, u < v → v < t → p s v ≠ c := by
  intro t
  induction t with
  | zero => intro ⟨u, hu, _⟩; omega
  | succ t ih =>
    intro ⟨u, hu, hc⟩
    by_cases ht : p s t = c
    · exact ⟨t, by omega, ht, fun v h1 h2 => by omega⟩
    · have hut : u < t := by
        rcases Nat.lt_or_ge u t with h | h
        · exact h
        · have : u = t := by omega
          subst this; exact absurd hc ht
      obtain ⟨u', h1, h2, h3⟩ := ih ⟨u, hut, hc⟩
      refine ⟨u', by omega, h2, fun v hv1 hv2 => ?_⟩
      by_cases hvt : v = t
      · subst hvt; exact ht
      · exact h3 v hv1 (by omega)

/-! ## 軌道は有界でない (Bunimovich と Troubetzkoy) -/

/-- 有界な整数の列は、無限回とる値のうちの最大をもつ -/
theorem io_max (q : Nat → Prop) (f : Nat → Int) (B : Nat) (hq : ∀ T, ∃ t, T ≤ t ∧ q t)
    (hb : ∀ t, q t → (f t).natAbs ≤ B) :
    ∃ v, (∀ T, ∃ t, T ≤ t ∧ q t ∧ f t = v) ∧ ∃ T, ∀ t, T ≤ t → q t → f t ≤ v := by
  have key : ∀ k : Nat, (∃ T, ∀ t, T ≤ t → q t → f t ≤ -(B:Int) + k) →
      ∃ v, (∀ T, ∃ t, T ≤ t ∧ q t ∧ f t = v) ∧ ∃ T, ∀ t, T ≤ t → q t → f t ≤ v := by
    intro k
    induction k with
    | zero =>
      intro ⟨T, hT⟩
      refine ⟨-(B:Int), fun T' => ?_, T, fun t h1 h2 => by have := hT t h1 h2; omega⟩
      obtain ⟨t, h1, h2⟩ := hq (max T T')
      have := hT t (by omega) h2; have := hb t h2
      exact ⟨t, by omega, h2, by omega⟩
    | succ k ih =>
      intro ⟨T, hT⟩
      by_cases h : ∀ T', ∃ t, T' ≤ t ∧ q t ∧ f t = -(B:Int) + (k+1 : Nat)
      · exact ⟨_, h, T, hT⟩
      · apply ih
        have ⟨T', h'⟩ := Classical.not_forall.1 h
        refine ⟨max T T', fun t h1 h2 => ?_⟩
        have a1 := hT t (by omega) h2
        have a2 : f t ≠ -(B:Int) + (k+1 : Nat) := fun e => h' ⟨t, by omega, h2, e⟩
        omega
  refine key (2*B) ⟨0, fun t _ h => ?_⟩
  have := hb t h; omega

/-- 横向きに入るマスと縦向きに入るマスは市松模様に分かれる -/
theorem checker {s : State} (h : Unit4 s) (t : Nat) :
    ((d s t).x + (p s t).x + (p s t).y) % 2 = ((d s 0).x + (p s 0).x + (p s 0).y) % 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih, p_succ, d_succ]
    rcases U_d h t with e | e | e | e <;> rw [e] <;> cases b s t <;> simp [tv] <;> omega

/-- **軌道は有界でない。** どんな初期配置でもよい。 -/
theorem unbounded {s : State} (hs : Unit4 s) (B : Nat) : ∃ t, B < (p s t - p s 0).nrm := by
  apply Classical.byContradiction
  intro hno
  have hb : ∀ t, (p s t - p s 0).nrm ≤ B := fun t => by
    rcases Nat.lt_or_ge B (p s t - p s 0).nrm with g | g
    · exact absurd ⟨t, g⟩ hno
    · exact g
  obtain ⟨X, hX, T1, hT1⟩ := io_max (fun _ => True) (fun t => (p s t).x) (B + (p s 0).nrm)
    (fun T => ⟨T, Nat.le_refl _, trivial⟩) (fun t _ => by have := hb t; vomega)
  obtain ⟨Y, hY, T2, hT2⟩ := io_max (fun t => (p s t).x = X) (fun t => (p s t).y) (B + (p s 0).nrm)
    (fun T => by obtain ⟨t, h1, _, h2⟩ := hX T; exact ⟨t, h1, h2⟩)
    (fun t _ => by have := hb t; vomega)
  obtain ⟨t1, h11, h12, h13⟩ := hY (T1 + T2 + 1)
  obtain ⟨t2, h21, h22, h23⟩ := hY (t1 + 1)
  have hc : p s t1 = p s t2 := by vomega
  obtain ⟨u, hu1, hu2, hu3⟩ := last_visit s (p s t2) t2 ⟨t1, by omega, hc⟩
  have hut : t1 ≤ u := by
    rcases Nat.lt_or_ge u t1 with g | g
    · exact absurd hc (hu3 t1 g (by omega))
    · exact g
  have ha := alt s hu1 hu2 hu3
  have ck1 := checker hs u
  have ck2 := checker hs t2
  rw [← ck2] at ck1
  -- 角のマスへ時刻 t に来たときに起きること
  have key : ∀ t, T1 + T2 + 1 ≤ t → p s t = p s t2 →
      ((d s t).x = 1 ∧ b s t = false) ∨ ((d s t).x = 0 ∧ b s t = true) := by
    intro t ht he
    have g1 := hT1 (t+1) (by omega) trivial
    have g2 := hT2 (t+1) (by omega)
    have g3 := hT1 (t-1) (by omega) trivial
    have g4 := hT2 (t-1) (by omega)
    have e1 := p_succ s (t-1)
    rw [show t - 1 + 1 = t by omega] at e1
    have e2 := p_succ s t
    have e3 := d_succ s t
    rcases U_d hs t with e | e | e | e <;> cases hbt : b s t <;> rw [e] at e1 e3 <;>
      rw [hbt] at e3 <;> simp only [tv, if_true, Bool.false_eq_true, if_false] at e3 <;> rw [e3] at e2 <;>
      rw [e] <;> simp only [V.eq_iff, V.add_x, V.add_y] at * <;> simp <;> omega
  have k1 := key u (by omega) hu2
  have k2 := key t2 (by omega) rfl
  rw [hu2] at ck1
  rcases k1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases k2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rw [a2, b2] at ha <;> first | (exact absurd ha (by decide)) | (rw [a1, b1] at ck1; omega)

/-! ## 同じ曲がり方なら、道は平行移動 -/

theorem shift (s : State) {t t' : Nat} (hd : d s t = d s t') : ∀ n,
    (∀ j, j < n → b s (t + j) = b s (t' + j)) →
    d s (t + n) = d s (t' + n) ∧ p s (t' + n) = p s (t + n) + (p s t' - p s t) := by
  intro n
  induction n with
  | zero => intro _; refine ⟨hd, ?_⟩; simp only [Nat.add_zero]; vomega
  | succ n ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (fun j hj => h j (by omega))
    have h3 : d s (t + n + 1) = d s (t' + n + 1) := by
      rw [d_succ, d_succ, h1, h n (by omega)]
    refine ⟨h3, ?_⟩
    have e1 := p_succ s (t+n); have e2 := p_succ s (t'+n)
    rw [show t + (n+1) = t + n + 1 by omega, show t' + (n+1) = t' + n + 1 by omega]
    vomega

theorem tv_inj {c : Bool} {v w : V} (h : tv c v = tv c w) : v = w := by
  cases c <;> simp [tv, V.eq_iff] at h ⊢ <;> omega

/-- 後ろ向きの平行移動 -/
theorem shift_back (s : State) {t t' n : Nat} (hd : d s (t+n) = d s (t'+n))
    (h : ∀ j, j < n → b s (t + j) = b s (t' + j)) : d s t = d s t' := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    apply ih _ (fun j hj => h j (by omega))
    have := h n (by omega)
    have e1 := d_succ s (t+n); have e2 := d_succ s (t'+n)
    rw [show t + (n+1) = t + n + 1 by omega, show t' + (n+1) = t' + n + 1 by omega, e1, e2, this] at hd
    exact tv_inj hd

/-- `dist`, `R` と `p` -/
theorem dist_eq (s : State) (t : Nat) : dist s t = (p s t - p s 0).nrm := rfl

theorem dist_le_R (s : State) : ∀ {m n}, m ≤ n → dist s m ≤ R s n
  | m, 0, h => by have : m = 0 := by omega
                  subst this; simp [dist, R, at_]
  | m, n+1, h => by
    by_cases e : m = n + 1
    · subst e; simp only [R]; omega
    · have := dist_le_R s (m := m) (n := n) (by omega)
      simp only [R]; omega

theorem R_le (s : State) (B : Nat) : ∀ n, (∀ m, m ≤ n → dist s m ≤ B) → R s n ≤ B
  | 0, _ => by simp [R]
  | n+1, h => by
    have := R_le s B n (fun m hm => h m (by omega))
    have := h (n+1) (Nat.le_refl _)
    simp only [R]; omega

end Thm12
