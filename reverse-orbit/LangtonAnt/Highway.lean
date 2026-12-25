import LangtonAnt.Basic
/-!
# A finite certificate for the standard highway

A pose is `Ready` if the squares that the highway will read from now on have the right colours.  They
form a finite set near the ant plus a diagonal band that is still white.  There is one such description
for each of the four directions of the highway; all are taken at a moment when the ant faces north.
-/
set_option maxRecDepth 100000
namespace Langton

structure HW where
  sy : Int
  tau : Int
  a : Int
  b : Int
  y1 : Int
  ex : Int
  ey : Int
  phi : Nat
  /-- the squares read later, below the row `y1` -/
  low : List (Int × Int)
  /-- those that are black now -/
  Q : List (Int × Int)
  /-- the same in the form `(x + 32, y + 32, colour)` -/
  lowN : List (Nat × Nat × Nat)

def HW.U (h : HW) (x y : Int) : Prop :=
  (h.y1 ≤ h.sy * y ∧ h.a ≤ x - h.tau * y ∧ x - h.tau * y ≤ h.b) ∨ (x, y) ∈ h.low

instance (h : HW) (x y : Int) : Decidable (h.U x y) := inferInstanceAs (Decidable (_ ∨ _))

def HW.base (h : HW) : State := startOf h.Q

def HW.word (h : HW) : List Bool := hwy.drop h.phi ++ hwy.take h.phi

/-- positions of the ant during the first `n` steps -/
def posList : Nat → State → List (Int × Int)
  | 0, _ => []
  | n + 1, s => (s.x, s.y) :: posList n (step s)

def turnList : Nat → State → List Bool
  | 0, _ => []
  | n + 1, s => s.black s.x s.y :: turnList n (step s)

theorem posList_mem : ∀ (n : Nat) (s : State) (t : Nat), t < n → ((run t s).x, (run t s).y) ∈ posList n s
  | n + 1, s, 0, _ => List.mem_cons_self ..
  | n + 1, s, t + 1, h => List.mem_cons_of_mem _ (posList_mem n (step s) t (by omega))

theorem turnList_get : ∀ (n : Nat) (s : State) (t : Nat), t < n → (turnList n s).getD t false = turnAt s t
  | n + 1, s, 0, _ => rfl
  | n + 1, s, t + 1, h => by rw [turnList, List.getD_cons_succ, turnList_get n (step s) t (by omega)]; rfl

/-- the finite check of one description -/
def HW.check (h : HW) : Bool :=
  (turnList 104 h.base == h.word)
  && (decide ((run 104 h.base).x = h.ex ∧ (run 104 h.base).y = h.ey ∧ (run 104 h.base).dx = 0 ∧ (run 104 h.base).dy = 1))
  && ((posList 104 h.base).all fun p => h.low.contains p)
  && (h.low.all fun p => decide (h.U (p.1 + h.ex) (p.2 + h.ey)))
  && (decide (h.ex = h.tau * h.ey ∧ h.sy * h.ey = 2))
  && (h.Q.all fun p => (posList 104 h.base).contains p && (posList 104 h.base).contains (p.1 + h.ex, p.2 + h.ey))
  && ((posList 104 h.base).all fun p => !decide (h.U (p.1 - h.ex) (p.2 - h.ey))
        || ((run 104 h.base).black p.1 p.2 == h.Q.contains (p.1 - h.ex, p.2 - h.ey)))
  && (decide (h.phi < 104) && (List.range 104).all fun i => h.word.getD i false == hwy.getD ((i + h.phi) % 104) false)

def hw0 : HW where
  sy := -1
  tau := 1
  a := -4
  b := 6
  y1 := 7
  ex := -2
  ey := -2
  phi := 0
  low := [(-10, -6), (-9, -6), (-9, -5), (-8, -6), (-8, -5), (-8, -4), (-7, -6), (-7, -5), (-7, -4), (-7, -3), (-6, -6), (-6, -5), (-6, -4), (-6, -3), (-6, -2), (-5, -6), (-5, -5), (-5, -4), (-5, -3), (-5, -2), (-5, -1), (-4, -6), (-4, -5), (-4, -4), (-4, -3), (-4, -2), (-4, -1), (-4, 0), (-3, -6), (-3, -5), (-3, -4), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-2, -6), (-2, -5), (-2, -4), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-1, -6), (-1, -5), (-1, -4), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (0, -6), (0, -5), (0, -4), (0, -3), (0, -2), (0, -1), (0, 0), (0, 1), (1, -5), (1, -4), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0)]
  Q := [(-3, 0), (-1, -2), (-1, 0), (0, -3), (0, 0), (0, 1), (1, -4), (1, -3), (1, -2), (1, -1), (1, 1), (2, -1), (2, 0)]
  lowN := [(22, 26, 0), (23, 26, 0), (23, 27, 0), (24, 26, 0), (24, 27, 0), (24, 28, 0), (25, 26, 0), (25, 27, 0), (25, 28, 0), (25, 29, 0), (26, 26, 0), (26, 27, 0), (26, 28, 0), (26, 29, 0), (26, 30, 0), (27, 26, 0), (27, 27, 0), (27, 28, 0), (27, 29, 0), (27, 30, 0), (27, 31, 0), (28, 26, 0), (28, 27, 0), (28, 28, 0), (28, 29, 0), (28, 30, 0), (28, 31, 0), (28, 32, 0), (29, 26, 0), (29, 27, 0), (29, 28, 0), (29, 29, 0), (29, 30, 0), (29, 31, 0), (29, 32, 1), (30, 26, 0), (30, 27, 0), (30, 28, 0), (30, 29, 0), (30, 30, 0), (30, 31, 0), (30, 32, 0), (31, 26, 0), (31, 27, 0), (31, 28, 0), (31, 29, 0), (31, 30, 1), (31, 31, 0), (31, 32, 1), (32, 26, 0), (32, 27, 0), (32, 28, 0), (32, 29, 1), (32, 30, 0), (32, 31, 0), (32, 32, 1), (32, 33, 1), (33, 27, 0), (33, 28, 1), (33, 29, 1), (33, 30, 1), (33, 31, 1), (33, 32, 0), (33, 33, 1), (34, 31, 1), (34, 32, 1)]

def hw1 : HW where
  sy := 1
  tau := -1
  a := -7
  b := 3
  y1 := 5
  ex := -2
  ey := 2
  phi := 69
  low := [(-11, 4), (-10, 3), (-10, 4), (-9, 2), (-9, 3), (-9, 4), (-8, 1), (-8, 2), (-8, 3), (-8, 4), (-7, 0), (-7, 1), (-7, 2), (-7, 3), (-7, 4), (-6, 0), (-6, 1), (-6, 2), (-6, 3), (-6, 4), (-5, 0), (-5, 1), (-5, 2), (-5, 3), (-5, 4), (-4, 0), (-4, 1), (-4, 2), (-4, 3), (-4, 4), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-3, 3), (-3, 4), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-2, 3), (-2, 4), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (0, 0), (0, 1), (0, 2), (0, 3)]
  Q := [(-6, 0), (-5, 0), (-5, 1), (-4, 0), (-4, 2), (-3, -1), (-3, 2), (-2, -1), (-2, 1), (-1, 1), (0, 0), (0, 1), (0, 2)]
  lowN := [(21, 36, 0), (22, 35, 0), (22, 36, 0), (23, 34, 0), (23, 35, 0), (23, 36, 0), (24, 33, 0), (24, 34, 0), (24, 35, 0), (24, 36, 0), (25, 32, 0), (25, 33, 0), (25, 34, 0), (25, 35, 0), (25, 36, 0), (26, 32, 1), (26, 33, 0), (26, 34, 0), (26, 35, 0), (26, 36, 0), (27, 32, 1), (27, 33, 1), (27, 34, 0), (27, 35, 0), (27, 36, 0), (28, 32, 1), (28, 33, 0), (28, 34, 1), (28, 35, 0), (28, 36, 0), (29, 31, 1), (29, 32, 0), (29, 33, 0), (29, 34, 1), (29, 35, 0), (29, 36, 0), (30, 31, 1), (30, 32, 0), (30, 33, 1), (30, 34, 0), (30, 35, 0), (30, 36, 0), (31, 32, 0), (31, 33, 1), (31, 34, 0), (31, 35, 0), (31, 36, 0), (32, 32, 1), (32, 33, 1), (32, 34, 1), (32, 35, 0)]

def hw2 : HW where
  sy := 1
  tau := 1
  a := -8
  b := 2
  y1 := 7
  ex := 2
  ey := 2
  phi := 100
  low := [(-4, 0), (-4, 1), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-3, 3), (-3, 4), (-3, 5), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-2, 3), (-2, 4), (-2, 5), (-2, 6), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (5, 3), (5, 4), (5, 5), (5, 6), (6, 4), (6, 5), (6, 6), (7, 5), (7, 6), (8, 6)]
  Q := [(-4, 0), (-4, 1), (-3, -1), (-3, 1), (-3, 2), (-3, 3), (-3, 4), (-2, -1), (-2, 0), (-2, 1), (-2, 3), (-1, 1), (-1, 2), (0, 0), (1, 0)]
  lowN := [(28, 32, 1), (28, 33, 1), (29, 31, 1), (29, 32, 0), (29, 33, 1), (29, 34, 1), (29, 35, 1), (29, 36, 1), (29, 37, 0), (30, 31, 1), (30, 32, 1), (30, 33, 1), (30, 34, 0), (30, 35, 1), (30, 36, 0), (30, 37, 0), (30, 38, 0), (31, 32, 0), (31, 33, 1), (31, 34, 1), (31, 35, 0), (31, 36, 0), (31, 37, 0), (31, 38, 0), (32, 32, 1), (32, 33, 0), (32, 34, 0), (32, 35, 0), (32, 36, 0), (32, 37, 0), (32, 38, 0), (33, 32, 1), (33, 33, 0), (33, 34, 0), (33, 35, 0), (33, 36, 0), (33, 37, 0), (33, 38, 0), (34, 32, 0), (34, 33, 0), (34, 34, 0), (34, 35, 0), (34, 36, 0), (34, 37, 0), (34, 38, 0), (35, 33, 0), (35, 34, 0), (35, 35, 0), (35, 36, 0), (35, 37, 0), (35, 38, 0), (36, 34, 0), (36, 35, 0), (36, 36, 0), (36, 37, 0), (36, 38, 0), (37, 35, 0), (37, 36, 0), (37, 37, 0), (37, 38, 0), (38, 36, 0), (38, 37, 0), (38, 38, 0), (39, 37, 0), (39, 38, 0), (40, 38, 0)]

def hw3 : HW where
  sy := -1
  tau := -1
  a := -5
  b := 5
  y1 := 5
  ex := 2
  ey := -2
  phi := 73
  low := [(-2, -3), (-2, -2), (-2, -1), (-2, 0), (-1, -4), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (0, -4), (0, -3), (0, -2), (0, -1), (0, 0), (0, 1), (1, -4), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (2, -4), (2, -3), (2, -2), (2, -1), (2, 0), (3, -4), (3, -3), (3, -2), (3, -1), (3, 0), (4, -4), (4, -3), (4, -2), (4, -1), (4, 0), (5, -4), (5, -3), (5, -2), (5, -1), (5, 0), (6, -4), (6, -3), (6, -2), (6, -1), (7, -4), (7, -3), (7, -2), (8, -4), (8, -3), (9, -4)]
  Q := [(-2, -2), (-2, -1), (-1, 0), (0, 1), (1, -2), (1, 1), (2, -2), (2, 0), (3, -1), (3, 0), (4, 0)]
  lowN := [(30, 29, 0), (30, 30, 1), (30, 31, 1), (30, 32, 0), (31, 28, 0), (31, 29, 0), (31, 30, 0), (31, 31, 0), (31, 32, 1), (32, 28, 0), (32, 29, 0), (32, 30, 0), (32, 31, 0), (32, 32, 0), (32, 33, 1), (33, 28, 0), (33, 29, 0), (33, 30, 1), (33, 31, 0), (33, 32, 0), (33, 33, 1), (34, 28, 0), (34, 29, 0), (34, 30, 1), (34, 31, 0), (34, 32, 1), (35, 28, 0), (35, 29, 0), (35, 30, 0), (35, 31, 1), (35, 32, 1), (36, 28, 0), (36, 29, 0), (36, 30, 0), (36, 31, 0), (36, 32, 1), (37, 28, 0), (37, 29, 0), (37, 30, 0), (37, 31, 0), (37, 32, 0), (38, 28, 0), (38, 29, 0), (38, 30, 0), (38, 31, 0), (39, 28, 0), (39, 29, 0), (39, 30, 0), (40, 28, 0), (40, 29, 0), (41, 28, 0)]

theorem hw0_ok : hw0.check = true := by decide +kernel
theorem hw1_ok : hw1.check = true := by decide +kernel
theorem hw2_ok : hw2.check = true := by decide +kernel
theorem hw3_ok : hw3.check = true := by decide +kernel

theorem HW.U_next {h : HW} (hk : h.check = true) {a c : Int} (hU : h.U a c) : h.U (a + h.ex) (c + h.ey) := by
  simp only [HW.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨_, h4⟩, h5⟩, _⟩, _⟩, _⟩ := hk
  rcases hU with hU | hU
  · left
    have e : h.tau * (c + h.ey) = h.tau * c + h.ex := by rw [Int.mul_add, ← h5.1]
    have e' : h.sy * (c + h.ey) = h.sy * c + 2 := by rw [Int.mul_add, h5.2]
    rw [e, e']; omega
  · exact h4 _ hU

def Ready (h : HW) (s : State) : Prop := Agree h.U s.x s.y s h.base

theorem Ready.next {h : HW} (hk : h.check = true) {s : State} (hs : Ready h s) :
    Ready h (run 104 s) ∧ (run 104 s).x = s.x + h.ex ∧ (run 104 s).y = s.y + h.ey
      ∧ (∀ t, t < 104 → turnAt s t = h.word.getD t false)
      ∧ ∀ t, t < 104 → h.U ((run t s).x - s.x) ((run t s).y - s.y) := by
  have hk0 := hk
  simp only [HW.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.contains_iff_mem] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩ := hk
  have hpos : ∀ t, t < 104 → ((run t h.base).x, (run t h.base).y) ∈ h.low :=
    fun t ht => h3 _ (posList_mem _ _ _ ht)
  have hr := Agree.run 104 hs fun t ht => .inr (hpos t ht)
  obtain ⟨hx, hy, hdx, hdy, hb⟩ := hr.1
  have hx' : (run 104 s).x = s.x + h.ex := by rw [hx, h2.1]; omega
  have hy' : (run 104 s).y = s.y + h.ey := by rw [hy, h2.2.1]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hx', hy', ?_, ?_⟩
  · simp [HW.base, startOf]
  · simp [HW.base, startOf]
  · rw [hdx, h2.2.2.1]; rfl
  · rw [hdy, h2.2.2.2]; rfl
  · intro a c hU
    have hU' : h.U (a + h.ex) (c + h.ey) := HW.U_next hk0 hU
    have := hb _ _ hU'
    rw [hx', hy', show a + (s.x + h.ex) = a + h.ex + s.x by omega, show c + (s.y + h.ey) = c + h.ey + s.y by omega, this]
    show _ = h.Q.contains (a, c)
    by_cases hv : (a + h.ex, c + h.ey) ∈ posList 104 h.base
    · have h8 := h7 _ hv
      have ea : a + h.ex - h.ex = a := by omega
      have ec : c + h.ey - h.ey = c := by omega
      simp only [ea, ec] at h8
      rcases h8 with h8 | h8
      · exact (h8 hU).elim
      · exact h8
    · have hq : ¬ (a, c) ∈ h.Q := fun hq => hv (h6 _ hq).2
      rw [run_black_of_unvisited]
      · show h.Q.contains (a + h.ex, c + h.ey) = _
        have hq' : ¬ (a + h.ex, c + h.ey) ∈ h.Q := by
          intro hq'; exact hv (h6 _ hq').1
        rw [Bool.eq_iff_iff]; simp only [List.contains_iff_mem, hq, hq']
      · intro t ht he
        apply hv; rw [he.1, he.2]; exact posList_mem _ _ _ ht
  · intro t ht
    rw [hr.2 t ht, ← turnList_get 104 h.base t ht, h1]
  · intro t ht
    have hr' := (Agree.run t hs fun u hu => .inr (hpos u (by omega))).1
    rw [hr'.1, hr'.2.1]
    have := hpos t ht
    right
    simpa using this

theorem HW.U_iter {h : HW} (hk : h.check = true) (m : Nat) {a c : Int} (hU : h.U a c) :
    h.U (a + m * h.ex) (c + m * h.ey) := by
  induction m with
  | zero => simpa using hU
  | succ m ih =>
    have := HW.U_next hk ih
    have e1 : a + ((m + 1 : Nat) : Int) * h.ex = a + m * h.ex + h.ex := by
      rw [Int.natCast_add, Int.add_mul]; omega
    have e2 : c + ((m + 1 : Nat) : Int) * h.ey = c + m * h.ey + h.ey := by
      rw [Int.natCast_add, Int.add_mul]; omega
    rw [e1, e2]; exact this

theorem Ready.iter {h : HW} (hk : h.check = true) {s : State} (hs : Ready h s) (m : Nat) :
    Ready h (run (104 * m) s) ∧ (run (104 * m) s).x = s.x + m * h.ex ∧ (run (104 * m) s).y = s.y + m * h.ey := by
  induction m with
  | zero => exact ⟨hs, by simp [run], by simp [run]⟩
  | succ m ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨n1, n2, n3, _⟩ := i1.next hk
    rw [Nat.mul_succ, run_add]
    refine ⟨n1, ?_, ?_⟩
    · rw [n2, i2, Int.natCast_add, Int.add_mul]; omega
    · rw [n3, i3, Int.natCast_add, Int.add_mul]; omega

/-- every square met from now on belongs to the described set -/
theorem Ready.visits {h : HW} (hk : h.check = true) {s : State} (hs : Ready h s) (t : Nat) :
    h.U ((run t s).x - s.x) ((run t s).y - s.y) := by
  obtain ⟨i1, i2, i3⟩ := hs.iter hk (t / 104)
  have hv := (i1.next hk).2.2.2.2 (t % 104) (Nat.mod_lt _ (by decide))
  rw [← run_add, Nat.div_add_mod, i2, i3] at hv
  have := HW.U_iter hk (t / 104) hv
  rwa [show (run t s).x - (s.x + ((t / 104 : Nat) : Int) * h.ex) + ((t / 104 : Nat) : Int) * h.ex = (run t s).x - s.x by omega,
    show (run t s).y - (s.y + ((t / 104 : Nat) : Int) * h.ey) + ((t / 104 : Nat) : Int) * h.ey = (run t s).y - s.y by omega] at this

theorem Ready.highway {h : HW} (hk : h.check = true) {s : State} (hs : Ready h s) : Highway s := by
  have hw : h.phi < 104 ∧ ∀ i, i < 104 → h.word.getD i false = hwy.getD ((i + h.phi) % 104) false := by
    simp only [HW.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, List.mem_range] at hk
    exact hk.2
  refine ⟨104 - h.phi, fun t => ?_⟩
  generalize hu : 104 - h.phi + t = u
  obtain ⟨i1, _⟩ := hs.iter hk (u / 104)
  have hv := (i1.next hk).2.2.2.1 (u % 104) (Nat.mod_lt _ (by decide))
  rw [turnAt_run, Nat.div_add_mod] at hv
  rw [hv, hw.2 _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

end Langton
