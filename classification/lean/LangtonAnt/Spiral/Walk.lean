import LangtonAnt.Spiral.Parts
/-! # Points, headings and walks

A point is a pair of integers, a heading is one of the four unit vectors.  `h.mul v` is the vector `v` seen from an
ant with heading `h` (complex multiplication): `v = (a, b)` means `a` squares ahead and `b` squares to the left. -/
set_option maxRecDepth 100000
namespace Langton

structure Pt where
  x : Int
  y : Int
deriving DecidableEq

theorem Pt.ext' {p q : Pt} (h1 : p.x = q.x) (h2 : p.y = q.y) : p = q := by cases p; cases q; simp_all

def Pt.mul (h v : Pt) : Pt := ⟨h.x * v.x - h.y * v.y, h.x * v.y + h.y * v.x⟩
def Pt.add (p q : Pt) : Pt := ⟨p.x + q.x, p.y + q.y⟩
def Pt.sub (p q : Pt) : Pt := ⟨p.x - q.x, p.y - q.y⟩
def Pt.conj (h : Pt) : Pt := ⟨h.x, -h.y⟩

def Unit4 (h : Pt) : Prop := h = ⟨1, 0⟩ ∨ h = ⟨0, 1⟩ ∨ h = ⟨-1, 0⟩ ∨ h = ⟨0, -1⟩

/-- heading after a turn: left if `b`, else right -/
def turnH (h : Pt) (b : Bool) : Pt := if b then ⟨-h.y, h.x⟩ else ⟨h.y, -h.x⟩

/-- position and heading after the turns `w` -/
def walk : List Bool → Pt → Pt → Pt × Pt
  | [], p, h => (p, h)
  | b :: w, p, h => walk w (p.add (turnH h b)) (turnH h b)

def pos (s : State) : Pt := ⟨s.x, s.y⟩
def hdg (s : State) : Pt := ⟨s.dx, s.dy⟩

theorem walk_append (u v : List Bool) : ∀ p h, walk (u ++ v) p h = walk v (walk u p h).1 (walk u p h).2 := by
  induction u with
  | nil => intros; rfl
  | cons b u ih => intro p h; rw [List.cons_append, walk, ih]; rfl

theorem pose_step (s : State) : pos (step s) = (pos s).add (turnH (hdg s) (turnAt s 0))
    ∧ hdg (step s) = turnH (hdg s) (turnAt s 0) := by
  have : turnAt s 0 = s.black s.x s.y := rfl
  rw [this]
  constructor <;> simp only [pos, hdg, step, turnH, Pt.add] <;> cases s.black s.x s.y <;> simp

theorem pose_run (s : State) (t n : Nat) :
    (pos (run (t + n) s), hdg (run (t + n) s)) = walk (turns s t n) (pos (run t s)) (hdg (run t s)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turns_succ, walk_append, ← ih, ← Nat.add_assoc, run_succ, (pose_step _).1, (pose_step _).2, turnAt_run]
    rfl

theorem turnH_mul (g h : Pt) (b) : turnH (g.mul h) b = g.mul (turnH h b) := by
  cases b <;> simp only [turnH, Pt.mul, Pt.mk.injEq] <;> simp <;> grind

theorem mul_add' (g p q : Pt) : g.mul (p.add q) = (g.mul p).add (g.mul q) := by
  apply Pt.ext' <;> simp only [Pt.mul, Pt.add] <;> grind

theorem add_assoc' (p q r : Pt) : (p.add q).add r = p.add (q.add r) := by
  apply Pt.ext' <;> simp only [Pt.add] <;> omega

theorem mul_assoc' (p q r : Pt) : (p.mul q).mul r = p.mul (q.mul r) := by
  apply Pt.ext' <;> simp only [Pt.mul] <;> grind

theorem walk_place (w : List Bool) : ∀ (o g p h : Pt),
    walk w (o.add (g.mul p)) (g.mul h) = (o.add (g.mul (walk w p h).1), g.mul (walk w p h).2) := by
  induction w with
  | nil => intros; rfl
  | cons b w ih =>
    intro o g p h
    rw [walk, turnH_mul, add_assoc', ← mul_add', ih]; rfl

/-- displacement and heading of a word, for an ant that starts with heading `(1, 0)` -/
def disp (w : List Bool) : Pt := (walk w ⟨0, 0⟩ ⟨1, 0⟩).1
def rotn (w : List Bool) : Pt := (walk w ⟨0, 0⟩ ⟨1, 0⟩).2

theorem mul_one' (g : Pt) : g.mul ⟨1, 0⟩ = g := by apply Pt.ext' <;> simp [Pt.mul]
theorem mul_zero' (g : Pt) : g.mul ⟨0, 0⟩ = ⟨0, 0⟩ := by simp [Pt.mul]
theorem add_zero' (g : Pt) : g.add ⟨0, 0⟩ = g := by apply Pt.ext' <;> simp [Pt.add]

theorem walk_eq (w : List Bool) (p h : Pt) : walk w p h = (p.add (h.mul (disp w)), h.mul (rotn w)) := by
  have := walk_place w p h ⟨0, 0⟩ ⟨1, 0⟩
  rwa [mul_one', mul_zero', add_zero'] at this

theorem unit_turnH {h : Pt} (hh : Unit4 h) (b) : Unit4 (turnH h b) := by
  rcases hh with rfl | rfl | rfl | rfl <;> cases b <;> simp [turnH, Unit4]

theorem unit_walk (w : List Bool) : ∀ p h, Unit4 h → Unit4 (walk w p h).2 := by
  induction w with
  | nil => intro p h hh; exact hh
  | cons b w ih => intro p h hh; exact ih _ _ (unit_turnH hh b)

theorem unit_rotn (w : List Bool) : Unit4 (rotn w) := unit_walk w _ _ (.inl rfl)

theorem unit_mul {g h : Pt} (hg : Unit4 g) (hh : Unit4 h) : Unit4 (g.mul h) := by
  rcases hg with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;> simp [Pt.mul, Unit4]

theorem unit_conj {h : Pt} (hh : Unit4 h) : Unit4 h.conj := by
  rcases hh with rfl | rfl | rfl | rfl <;> simp [Pt.conj, Unit4]

theorem conj_mul {h : Pt} (hh : Unit4 h) : h.conj.mul h = ⟨1, 0⟩ := by
  rcases hh with rfl | rfl | rfl | rfl <;> simp [Pt.conj, Pt.mul]

/-- the pose from which the word `w` leads to `(p, h)` -/
def headBefore (w : List Bool) (h : Pt) : Pt := h.mul (rotn w).conj
def posBefore (w : List Bool) (p h : Pt) : Pt := p.sub ((headBefore w h).mul (disp w))

theorem walk_before (w : List Bool) (p h : Pt) : walk w (posBefore w p h) (headBefore w h) = (p, h) := by
  rw [walk_eq]
  have h1 : (headBefore w h).mul (rotn w) = h := by
    rw [headBefore, mul_assoc', conj_mul (unit_rotn w), mul_one']
  rw [h1]
  congr 1
  apply Pt.ext' <;> simp only [posBefore, Pt.add, Pt.sub] <;> omega

theorem walk_inj {w : List Bool} {p h q g : Pt} (e : walk w p h = walk w q g) : p = q ∧ h = g := by
  rw [walk_eq, walk_eq, Prod.mk.injEq] at e
  have hh : h = g := by
    have h1 : (h.mul (rotn w)).mul (rotn w).conj = (g.mul (rotn w)).mul (rotn w).conj := by rw [e.2]
    have h2 : (rotn w).mul (rotn w).conj = ⟨1, 0⟩ := by
      rcases unit_rotn w with h | h | h | h <;> rw [h] <;> simp [Pt.conj, Pt.mul]
    rwa [mul_assoc', mul_assoc', h2, mul_one', mul_one'] at h1
  subst hh
  refine ⟨?_, rfl⟩
  have h3 := congrArg Pt.x e.1
  have h4 := congrArg Pt.y e.1
  simp only [Pt.add] at h3 h4
  apply Pt.ext' <;> omega

/-! ### The wall -/

/-- `len` letters of the periodic word `V V V …`, beginning at phase `ph` -/
def wall (ph len : Nat) : List Bool := (List.range len).map fun i => V.getD ((ph + i) % 32) false

theorem wall_length (ph len) : (wall ph len).length = len := by simp [wall]

theorem wall_add (ph m n : Nat) : wall ph (m + n) = wall ph m ++ wall (ph + m) n := by
  simp only [wall, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _; simp only [Function.comp, Nat.add_assoc]

theorem wall_mod (ph n : Nat) : wall (ph + 32) n = wall ph n := by
  apply List.map_congr_left; intro i _
  have : (ph + 32 + i) % 32 = (ph + i) % 32 := by omega
  simp only [this]

theorem wall_take : ∀ n, n < 33 → wall 0 n = V.take n := by decide +kernel

theorem V_disp : disp V = ⟨0, 4⟩ ∧ rotn V = ⟨1, 0⟩ := by decide +kernel

theorem walk_wall (q : Nat) (p h : Pt) (r : List Bool) :
    walk (wall 0 (32 * q) ++ r) p h = walk r (p.add (h.mul ⟨0, 4 * q⟩)) h := by
  induction q generalizing p with
  | zero =>
    have : p.add (h.mul ⟨0, 4 * ((0 : Nat) : Int)⟩) = p := by apply Pt.ext' <;> simp [Pt.add, Pt.mul]
    rw [this]; rfl
  | succ q ih =>
    have e : wall 0 (32 * (q + 1)) = V ++ wall 0 (32 * q) := by
      rw [show 32 * (q + 1) = 32 + 32 * q by omega, wall_add, wall_mod, wall_take 32 (by decide)]; rfl
    rw [e, List.append_assoc, walk_append, walk_eq V, V_disp.1, V_disp.2, mul_one']
    rw [ih]
    congr 1
    apply Pt.ext' <;> simp only [Pt.add, Pt.mul, Int.natCast_add] <;> grind

end Langton
