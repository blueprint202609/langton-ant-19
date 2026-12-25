/-
補題7 (notes/NO_MIDDLE.ja.md 7.8): 1歩ずつの道が、黒が有限個の初期配置からのアリの軌道であるのは、
(a) 毎歩左か右に90度曲がる、(b) 同じマスでの曲がり方は訪れるたびに入れ替わる、
(c) 初めて踏んだときに左へ曲がるマスは有限個、がすべて成り立つときで、そのときに限る。
Lean 4 core のみ。向きは Nat を 4 で割った余り (0 北, 1 東, 2 南, 3 西)。白で右 (+1)、黒で左 (+3)。
-/
namespace NoMiddle2

abbrev Cell := Int × Int

def vec (h : Nat) : Cell :=
  match h % 4 with
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | _ => (-1, 0)

def addC (p q : Cell) : Cell := (p.1 + q.1, p.2 + q.2)

structure Ant where
  board : Cell → Bool
  pos : Cell
  hd : Nat

/-- アリの1歩: 今のマスの色で曲がり、色を変え、1マス進む -/
def antStep (s : Ant) : Ant :=
  let b := s.board s.pos
  let h' := s.hd + (if b then 3 else 1)
  { board := fun c => if c = s.pos then !b else s.board c
    pos := addC s.pos (vec h')
    hd := h' }

def antAt (s : Ant) : Nat → Ant
  | 0 => s
  | n + 1 => antStep (antAt s n)

/-- 道: 位置 pos t、向き hd t (時刻 t に着いたときの向き)、時刻 t での曲がり方 turn t (true が左) -/
structure Walk where
  pos : Nat → Cell
  hd : Nat → Nat
  turn : Nat → Bool

/-- (a) 毎歩90度曲がって1マス進む -/
def CondA (w : Walk) : Prop :=
  ∀ t, w.hd (t + 1) = w.hd t + (if w.turn t then 3 else 1) ∧
       w.pos (t + 1) = addC (w.pos t) (vec (w.hd (t + 1)))

/-- (b) 同じマスへの続いた2回の訪問で、曲がり方が違う -/
def CondB (w : Walk) : Prop :=
  ∀ u t, u < t → w.pos u = w.pos t → (∀ v, u < v → v < t → w.pos v ≠ w.pos t) →
    w.turn t ≠ w.turn u

def First (w : Walk) (t : Nat) : Prop := ∀ u, u < t → w.pos u ≠ w.pos t

/-- (c) 初めて踏んで左へ曲がるマスは、ある有限の表に入る -/
def CondC (w : Walk) : Prop :=
  ∃ L : List Cell, ∀ t, First w t → w.turn t = true → w.pos t ∈ L

/-- 時刻 t より前に c を訪れた回数 -/
def cnt (w : Walk) (c : Cell) : Nat → Nat
  | 0 => 0
  | t + 1 => cnt w c t + (if w.pos t = c then 1 else 0)

theorem cnt_zero_first (w : Walk) (t : Nat) (h : cnt w (w.pos t) t = 0) : First w t := by
  intro u hu heq
  have key : ∀ n, u < n → 1 ≤ cnt w (w.pos t) n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [cnt]
      by_cases hun : u < n
      · have := ih hun; omega
      · have : u = n := by omega
        subst this; simp [heq]
  have := key t hu
  omega

/-- いちばん最近の訪問 -/
theorem last_visit (w : Walk) (c : Cell) : ∀ t, (∃ u, u < t ∧ w.pos u = c) →
    ∃ u, u < t ∧ w.pos u = c ∧ ∀ v, u < v → v < t → w.pos v ≠ c := by
  intro t
  induction t with
  | zero => intro ⟨u, hu, _⟩; omega
  | succ t ih =>
    intro ⟨u, hu, hc⟩
    by_cases ht : w.pos t = c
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

theorem cnt_last (w : Walk) (c : Cell) (u t : Nat) (hut : u < t) (hu : w.pos u = c)
    (hno : ∀ v, u < v → v < t → w.pos v ≠ c) : cnt w c t = cnt w c u + 1 := by
  have : ∀ n, u < n → n ≤ t → cnt w c n = cnt w c u + 1 := by
    intro n h1 h2
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [cnt]
      by_cases hn : u < n
      · rw [ih hn (by omega)]
        have := hno n hn (by omega)
        simp [this]
      · have : u = n := by omega
        subst this; simp [hu]
  exact this t hut (Nat.le_refl _)

theorem first_unique (w : Walk) (t t' : Nat) (h : First w t) (h' : First w t')
    (he : w.pos t = w.pos t') : t = t' := by
  rcases Nat.lt_trichotomy t t' with hl | hl | hl
  · exact absurd he (h' t hl)
  · exact hl
  · exact absurd he.symm (h t' hl)

open Classical in
/-- 道から作る初期配置: 初めて踏んで左へ曲がるマスを黒に -/
noncomputable def boardOf (w : Walk) (c : Cell) : Bool :=
  decide (∃ t, First w t ∧ w.pos t = c ∧ w.turn t = true)

def parity (n : Nat) : Bool := n % 2 == 1

theorem parity_succ (n : Nat) : parity (n + 1) = !parity n := by
  simp only [parity]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have : (n + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (n + 1) % 2 = 0 := by omega
    simp [h, this]

/-- (b) から: 曲がり方 = 初期の色 xor (それまでの訪問回数の偶奇) -/
theorem turn_formula (w : Walk) (hB : CondB w) : ∀ t,
    w.turn t = (boardOf w (w.pos t) != parity (cnt w (w.pos t) t)) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases h0 : ∃ u, u < t ∧ w.pos u = w.pos t
    · obtain ⟨u, hut, hu, hno⟩ := last_visit w (w.pos t) t h0
      have hc := cnt_last w (w.pos t) u t hut hu hno
      have hb := hB u t hut hu hno
      have iu := ih u hut
      rw [hu] at iu
      rw [hc, parity_succ]
      revert hb iu
      cases w.turn t <;> cases w.turn u <;>
        cases boardOf w (w.pos t) <;> cases parity (cnt w (w.pos t) u) <;> simp
    · have hf : First w t := fun u hu he => h0 ⟨u, hu, he⟩
      have hc : cnt w (w.pos t) t = 0 := by
        have : ∀ n, n ≤ t → cnt w (w.pos t) n = 0 := by
          intro n hn
          induction n with
          | zero => rfl
          | succ n ih2 =>
            simp only [cnt, ih2 (by omega)]
            have : w.pos n ≠ w.pos t := hf n (by omega)
            simp [this]
        exact this t (Nat.le_refl _)
      rw [hc]
      have : boardOf w (w.pos t) = w.turn t := by
        simp only [boardOf]
        cases ht : w.turn t
        · simp only [decide_eq_false_iff_not]
          intro ⟨t', h1, h2, h3⟩
          have := first_unique w t' t h1 hf h2
          subst this; rw [ht] at h3; exact Bool.noConfusion h3
        · simp only [decide_eq_true_eq]
          exact ⟨t, hf, rfl, ht⟩
      rw [this]; simp [parity]

/-- 補題7 (⇐): (a)(b)(c) なら、黒が有限個の初期配置からのアリがこの道をたどる -/
theorem lemma7_if (w : Walk) (hA : CondA w) (hB : CondB w) (hC : CondC w) :
    ∃ B : Cell → Bool, (∃ L : List Cell, ∀ c, B c = true → c ∈ L) ∧
      ∀ t, (antAt ⟨B, w.pos 0, w.hd 0⟩ t).pos = w.pos t ∧
           (antAt ⟨B, w.pos 0, w.hd 0⟩ t).hd = w.hd t ∧
           ∀ c, (antAt ⟨B, w.pos 0, w.hd 0⟩ t).board c = (boardOf w c != parity (cnt w c t)) := by
  refine ⟨boardOf w, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hC
    refine ⟨L, fun c hc => ?_⟩
    simp only [boardOf, decide_eq_true_eq] at hc
    obtain ⟨t, h1, h2, h3⟩ := hc
    rw [← h2]; exact hL t h1 h3
  · intro t
    induction t with
    | zero => exact ⟨rfl, rfl, fun c => by simp [antAt, cnt, parity]⟩
    | succ t ih =>
      obtain ⟨ip, ih', ib⟩ := ih
      have tf := turn_formula w hB t
      have hbt : (antAt ⟨boardOf w, w.pos 0, w.hd 0⟩ t).board
          (antAt ⟨boardOf w, w.pos 0, w.hd 0⟩ t).pos = w.turn t := by
        rw [ip, ib, tf]
      obtain ⟨ha1, ha2⟩ := hA t
      simp only [antAt, antStep]
      rw [hbt, ip, ih', ← ha1, ← ha2]
      refine ⟨rfl, rfl, fun c => ?_⟩
      simp only [cnt]
      by_cases hc : c = w.pos t
      · subst hc
        simp only [if_true, parity_succ, tf]
        cases boardOf w (w.pos t) <;> cases parity (cnt w (w.pos t) t) <;> simp
      · have : w.pos t ≠ c := fun h => hc h.symm
        simp only [hc, if_false, this, Nat.add_zero, ib]

/-- アリの軌道を道として読む -/
def walkOf (s : Ant) : Walk :=
  { pos := fun t => (antAt s t).pos
    hd := fun t => (antAt s t).hd
    turn := fun t => (antAt s t).board (antAt s t).pos }

theorem board_unchanged (s : Ant) (c : Cell) (a : Nat) :
    ∀ n, (∀ v, a ≤ v → v < a + n → (antAt s v).pos ≠ c) →
      (antAt s (a + n)).board c = (antAt s a).board c := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [show a + (n + 1) = (a + n) + 1 by omega]
    simp only [antAt, antStep]
    have hne := h (a + n) (by omega) (by omega)
    have : c ≠ (antAt s (a + n)).pos := fun e => hne e.symm
    simp only [this, if_false]
    exact ih (fun v h1 h2 => h v h1 (by omega))

/-- 補題7 (⇒): 黒が有限個の初期配置からのアリの軌道は (a)(b)(c) を満たす -/
theorem lemma7_only_if (s : Ant) (hfin : ∃ L : List Cell, ∀ c, s.board c = true → c ∈ L) :
    CondA (walkOf s) ∧ CondB (walkOf s) ∧ CondC (walkOf s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t; exact ⟨rfl, rfl⟩
  · intro u t hut hu hno
    simp only [walkOf] at hu hno ⊢
    -- 時刻 u+1 から t まで c は踏まれない
    have hk := board_unchanged s (antAt s t).pos (u + 1) (t - (u + 1))
      (fun v h1 h2 => hno v (by omega) (by omega))
    rw [show u + 1 + (t - (u + 1)) = t by omega] at hk
    rw [hk]
    simp only [antAt, antStep, ← hu, if_true]
    cases (antAt s u).board (antAt s u).pos <;> simp
  · obtain ⟨L, hL⟩ := hfin
    refine ⟨L, fun t hf ht => ?_⟩
    simp only [walkOf] at hf ht ⊢
    have hk := board_unchanged s (antAt s t).pos 0 t (fun v _ h2 => hf v (by omega))
    rw [Nat.zero_add] at hk
    rw [hk] at ht
    exact hL _ ht

end NoMiddle2
