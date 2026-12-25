import LangtonAnt.Spiral.Laps
/-
Adapted by certify.py from Langton97.lean, https://github.com/gtjmpaamgdgtpdj/langton-ant-97 (commit f02fb32).
Only the board-dependent data and constants were replaced; the proofs themselves are unchanged.

MIT License

Copyright (c) 2026 offroad-ant

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
set_option maxRecDepth 100000
namespace Langton.S19b

/-- The 19 initially black squares, as (x, y); x grows to the east, y to the north. -/
def cells : List (Int × Int) :=
  [(-5, -3), (-4, 1), (-3, -7), (-3, -4), (-3, 0), (-3, 2), (-2, -10), (0, 5), (1, 1), (1, 8),
   (2, -7), (2, 8), (3, -5), (3, 7), (4, -5), (4, 6), (5, -4), (6, -3), (6, -2)]

/-- The ant starts at (-4, -5) facing north. -/
def start : State := { black := fun a c => cells.contains (a, c), x := -4, y := -5, dx := 0, dy := 1 }

/-- The turn made at time `t`: `true` is left (black square), `false` is right (white square). -/
def turn (t : Nat) : Bool := (run t start).black (run t start).x (run t start).y

/-! ## Words of turns and the events they produce -/

abbrev L : Bool := true
abbrev R : Bool := false
abbrev Ev := Int × Int × Bool

def ev : List Bool → Int → Int → Int → Int → List Ev
  | [], _, _, _, _ => []
  | b :: w, x, y, dx, dy =>
    (x, y, b) :: ev w (x + if b then -dy else dy) (y + if b then dx else -dx)
      (if b then -dy else dy) (if b then dx else -dx)

def fin : List Bool → Int → Int → Int → Int → Int × Int × Int × Int
  | [], x, y, dx, dy => (x, y, dx, dy)
  | b :: w, x, y, dx, dy =>
    fin w (x + if b then -dy else dy) (y + if b then dx else -dx)
      (if b then -dy else dy) (if b then dx else -dx)

/-- turns made at the square `(a, c)`, in order -/
def vl (l : List Ev) (a c : Int) : List Bool :=
  l.filterMap fun e => if e.1 = a ∧ e.2.1 = c then some e.2.2 else none

/-- does the list of turns at a square alternate correctly, starting from its colour? -/
def good : Bool → List Bool → Bool
  | _, [] => true
  | c, b :: l => (b == c) && good (!c) l

def par : Bool → List Bool → Bool
  | c, [] => c
  | c, _ :: l => par (!c) l

def foll : List Bool → State → Prop
  | [], _ => True
  | b :: w, s => s.black s.x s.y = b ∧ foll w (step s)

def evS (w : List Bool) (s : State) := ev w s.x s.y s.dx s.dy
def finS (w : List Bool) (s : State) := fin w s.x s.y s.dx s.dy

theorem evS_cons (b w s) (h : s.black s.x s.y = b) :
    evS (b :: w) s = (s.x, s.y, b) :: evS w (step s) := by
  subst h; simp [evS, ev, step]

theorem finS_cons (b w s) (h : s.black s.x s.y = b) : finS (b :: w) s = finS w (step s) := by
  subst h; simp [finS, fin, step]

theorem vl_cons (x y : Int) (b : Bool) (l : List Ev) (a c : Int) :
    vl ((x, y, b) :: l) a c = if x = a ∧ y = c then b :: vl l a c else vl l a c := by
  by_cases h : x = a ∧ y = c <;> simp [vl, h]

theorem vl_append (l₁ l₂ : List Ev) (a c) : vl (l₁ ++ l₂) a c = vl l₁ a c ++ vl l₂ a c := by
  simp [vl]

theorem step_black (s a c) :
    (step s).black a c = if s.x = a ∧ s.y = c then !(s.black a c) else s.black a c := by
  by_cases h : s.x = a ∧ s.y = c
  · obtain ⟨rfl, rfl⟩ := h; simp [step]
  · have : ¬ (a = s.x ∧ c = s.y) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
    simp [step, h, this]

theorem foll_of_good (w : List Bool) : ∀ s : State,
    (∀ a c, good (s.black a c) (vl (evS w s) a c) = true) → foll w s := by
  induction w with
  | nil => intro s _; trivial
  | cons b w ih =>
    intro s h
    have hb : s.black s.x s.y = b := by
      have := h s.x s.y
      simp [evS, ev, vl_cons, good] at this
      exact this.1.symm
    refine ⟨hb, ih _ fun a c => ?_⟩
    have := h a c
    rw [evS_cons b w s hb, vl_cons] at this
    rw [step_black]
    by_cases hz : s.x = a ∧ s.y = c
    · simp [hz, good] at this ⊢; exact this.2
    · simp [hz] at this ⊢; exact this

theorem good_of_foll (w : List Bool) : ∀ s : State, foll w s →
    (∀ a c, good (s.black a c) (vl (evS w s) a c) = true
      ∧ (run w.length s).black a c = par (s.black a c) (vl (evS w s) a c))
    ∧ ((run w.length s).x, (run w.length s).y, (run w.length s).dx, (run w.length s).dy) = finS w s := by
  induction w with
  | nil => intro s _; exact ⟨fun a c => ⟨rfl, rfl⟩, rfl⟩
  | cons b w ih =>
    intro s h
    obtain ⟨hb, h⟩ := h
    have := ih _ h
    refine ⟨fun a c => ?_, ?_⟩
    · have h1 := this.1 a c
      rw [step_black] at h1
      rw [evS_cons b w s hb, vl_cons, List.length_cons, run]
      by_cases hz : s.x = a ∧ s.y = c
      · have hb' : s.black a c = b := by rw [← hz.1, ← hz.2]; exact hb
        simp [hz, good, par, hb'] at h1 ⊢; exact h1
      · simp [hz] at h1 ⊢; exact h1
    · rw [finS_cons b w s hb, List.length_cons, run]; exact this.2

/-! ## Translations -/

def sh (u v : Int) (e : Ev) : Ev := (e.1 + u, e.2.1 + v, e.2.2)

theorem ev_shift (w) : ∀ x y dx dy u v,
    ev w (x + u) (y + v) dx dy = (ev w x y dx dy).map (sh u v) := by
  induction w with
  | nil => intros; rfl
  | cons b w ih =>
    intro x y dx dy u v
    simp only [ev, List.map_cons, sh]
    rw [← ih]; congr 2 <;> omega

theorem fin_shift (w) : ∀ x y dx dy u v, fin w (x + u) (y + v) dx dy =
    ((fin w x y dx dy).1 + u, (fin w x y dx dy).2.1 + v, (fin w x y dx dy).2.2) := by
  induction w with
  | nil => intros; rfl
  | cons b w ih =>
    intro x y dx dy u v
    simp only [fin]
    rw [← ih]; congr 1 <;> omega

theorem ev_append (w₁ w₂) : ∀ x y dx dy, ev (w₁ ++ w₂) x y dx dy = ev w₁ x y dx dy ++
    ev w₂ (fin w₁ x y dx dy).1 (fin w₁ x y dx dy).2.1 (fin w₁ x y dx dy).2.2.1 (fin w₁ x y dx dy).2.2.2 := by
  induction w₁ with
  | nil => intros; rfl
  | cons b w ih => intros; simp only [List.cons_append, ev, fin, ih]

theorem fin_append (w₁ w₂) : ∀ x y dx dy, fin (w₁ ++ w₂) x y dx dy =
    fin w₂ (fin w₁ x y dx dy).1 (fin w₁ x y dx dy).2.1 (fin w₁ x y dx dy).2.2.1 (fin w₁ x y dx dy).2.2.2 := by
  induction w₁ with
  | nil => intros; rfl
  | cons b w ih => intros; simp only [List.cons_append, fin, ih]

/-! ## The spiral: 16 growing runs of the 32-turn block `V`, separated by fixed words -/

def V : List Bool := [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w0 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R]

def w1 : List Bool :=
  [R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R]

def w2 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R,
   R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L,
   R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w3 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R]

def w4 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, L, R, R, R, R, L, L, R, L, R]

def w5 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R,
   L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R,
   L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w6 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R]

def w7 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R,
   L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R,
   L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]


/-- A run of `a + m` blocks `V` (on double lap `m`) followed by the fixed word `w`.
On double lap 0 it starts at `(px, py)` with heading `(hx, hy)`;
on each later double lap it starts `(sx, sy)` further out. -/
structure Seg where
  a : Nat
  w : List Bool
  px : Int
  py : Int
  hx : Int
  hy : Int
  sx : Int
  sy : Int

def segs : List Seg :=
  [⟨5, w0, 33, 1, 1, 0, 4, 0⟩,
   ⟨5, w1, 24, 35, 0, 1, 4, 4⟩,
   ⟨5, w2, -2, 35, 0, 1, 0, 4⟩,
   ⟨7, [], -36, 26, -1, 0, -4, 4⟩,
   ⟨5, w2, -36, -2, -1, 0, -4, 0⟩,
   ⟨7, [], -27, -36, 0, -1, -4, -4⟩,
   ⟨4, w3, 1, -36, 0, -1, 0, -4⟩,
   ⟨5, w4, 35, -27, 1, 0, 4, -4⟩,
   ⟨5, w5, 35, -1, 1, 0, 4, 0⟩,
   ⟨5, w4, 26, 37, 0, 1, 4, 4⟩,
   ⟨5, w6, 0, 37, 0, 1, 0, 4⟩,
   ⟨8, [], -38, 28, -1, 0, -4, 4⟩,
   ⟨4, w6, -38, -4, -1, 0, -4, 0⟩,
   ⟨8, [], -29, -38, 0, -1, -4, -4⟩,
   ⟨3, w7, 3, -38, 0, -1, 0, -4⟩,
   ⟨6, w1, 37, -29, 1, 0, 4, -4⟩]

def reps : Nat → List Bool
  | 0 => []
  | n + 1 => V ++ reps n

def segW (m : Nat) (g : Seg) : List Bool := reps (g.a + m) ++ g.w
def lapW (m : Nat) : List Bool := segs.flatMap (segW m)

/-- `V` moves the ant four squares to its left -/
def Seg.ux (g : Seg) : Int := -4 * g.hy
def Seg.uy (g : Seg) : Int := 4 * g.hx
def Seg.evV (g : Seg) := ev V g.px g.py g.hx g.hy
def Seg.evW (g : Seg) := ev g.w (g.px + g.a * g.ux) (g.py + g.a * g.uy) g.hx g.hy

def segE (m : Nat) (g : Seg) : List Ev :=
  ((List.range (g.a + m)).flatMap fun j : Nat =>
      g.evV.map (sh (m * g.sx + j * g.ux) (m * g.sy + j * g.uy)))
    ++ g.evW.map (sh (m * (g.sx + g.ux)) (m * (g.sy + g.uy)))

theorem reps_ev (ux uy hx hy : Int) (hV : ∀ x y, fin V x y hx hy = (x + ux, y + uy, hx, hy)) (n : Nat) :
    ∀ x y, ev (reps n) x y hx hy
        = (List.range n).flatMap (fun j : Nat => (ev V x y hx hy).map (sh (j * ux) (j * uy)))
      ∧ fin (reps n) x y hx hy = (x + n * ux, y + n * uy, hx, hy) := by
  induction n with
  | zero => intro x y; simp [reps, ev, fin]
  | succ n ih =>
    intro x y
    have h := ih (x + ux) (y + uy)
    constructor
    · rw [reps, ev_append, hV, List.range_succ_eq_map, List.flatMap_cons, h.1, List.flatMap_map]
      congr 1
      · have : sh ((0 : Nat) * ux) ((0 : Nat) * uy) = id := by funext e; simp [sh]
        rw [this, List.map_id]
      · congr 1; funext j
        rw [ev_shift, List.map_map]; congr 1; funext e
        simp only [Function.comp, sh, Nat.succ_eq_add_one, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
        congr 1
        · omega
        · congr 1; omega
    · rw [reps, fin_append, hV, h.2]
      simp only [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      congr 1
      · omega
      · congr 1; omega

/-- consecutive segments fit together, on double lap 0 and in their outward shifts -/
def chain : List Seg → Int → Int → Int → Int → Int → Int → Int × Int × Int × Int × Int × Int → Bool
  | [], x, y, hx, hy, sx, sy, e => (x, y, hx, hy, sx, sy) == e
  | g :: l, x, y, hx, hy, sx, sy, e =>
    (g.px, g.py, g.hx, g.hy, g.sx, g.sy) == (x, y, hx, hy, sx, sy)
    && fin V 0 0 hx hy == (g.ux, g.uy, hx, hy)
    && (let q := fin g.w (g.px + g.a * g.ux) (g.py + g.a * g.uy) g.hx g.hy
        chain l q.1 q.2.1 q.2.2.1 q.2.2.2 (sx + g.ux) (sy + g.uy) e)

theorem chain_spec (m : Nat) (X Y HX HY SX SY : Int) (l : List Seg) : ∀ x y hx hy sx sy,
    chain l x y hx hy sx sy (X, Y, HX, HY, SX, SY) = true →
    ev (l.flatMap (segW m)) (x + m * sx) (y + m * sy) hx hy = l.flatMap (segE m)
    ∧ fin (l.flatMap (segW m)) (x + m * sx) (y + m * sy) hx hy = (X + m * SX, Y + m * SY, HX, HY) := by
  induction l with
  | nil =>
    intro x y hx hy sx sy h
    simp [chain] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons g l ih =>
    intro x y hx hy sx sy h
    simp only [chain, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h
    obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hV⟩, hr⟩ := h
    have hV' : ∀ x y, fin V x y g.hx g.hy = (x + g.ux, y + g.uy, g.hx, g.hy) := by
      intro x y
      have := fin_shift V 0 0 g.hx g.hy x y
      rw [hV] at this
      simp only [Int.zero_add] at this
      rw [this, Int.add_comm x, Int.add_comm y]
    have h1 := reps_ev g.ux g.uy g.hx g.hy hV' (g.a + m) (g.px + m * g.sx) (g.py + m * g.sy)
    have ex : g.px + m * g.sx + ((g.a + m : Nat) : Int) * g.ux
        = (g.px + g.a * g.ux) + m * (g.sx + g.ux) := by
      simp only [Int.natCast_add, Int.add_mul, Int.mul_add]; omega
    have ey : g.py + m * g.sy + ((g.a + m : Nat) : Int) * g.uy
        = (g.py + g.a * g.uy) + m * (g.sy + g.uy) := by
      simp only [Int.natCast_add, Int.add_mul, Int.mul_add]; omega
    have h2 := ih _ _ _ _ _ _ hr
    simp only [List.flatMap_cons, segW, List.append_assoc]
    rw [ev_append, fin_append, h1.1, h1.2]
    simp only [ex, ey]
    rw [ev_append, fin_append, ev_shift, fin_shift]
    refine ⟨?_, h2.2⟩
    simp only [segE, List.append_assoc]
    congr 1
    · congr 1; funext j
      rw [Seg.evV, List.map_map]; congr 1; funext e
      simp only [Function.comp, sh]
      congr 1
      · omega
      · congr 1; omega
    · congr 1
      · rw [ev_shift]; rfl
      · exact h2.1

/-! ## Partner squares: the next double lap copies the previous one, square by square -/

/-- fold map in one coordinate, with cuts `lo` and `hi` -/
def fo (lo hi v : Int) : Int := if v < lo then v + 4 else if v < hi then v else v - 4

def okc (lo hi c s : Int) : Bool :=
  decide ((s = -4 ∧ c < lo) ∨ (s = 0 ∧ lo + 4 ≤ c ∧ c < hi - 4) ∨ (s = 4 ∧ hi ≤ c))

theorem okc_spec {lo hi c s : Int} (hl : lo + 8 ≤ hi) (h : okc lo hi c s = true) (m : Nat) (v : Int) :
    c + ((m + 1 : Nat) : Int) * s = v ↔ c + (m : Int) * s = fo lo hi v := by
  simp only [okc, decide_eq_true_eq] at h
  unfold fo
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (repeat' split) <;> omega

def okr (lo hi c s u : Int) (a : Nat) : Bool :=
  decide ((u = -4 ∧ s = 0 ∧ lo ≤ c ∧ c < hi - 4 ∧ c - 4 * a < lo)
    ∨ (u = -4 ∧ s = 4 ∧ hi ≤ c + 4 ∧ c + 4 - 4 * a < hi ∧ lo ≤ c - 4 * a)
    ∨ (u = 4 ∧ s = 0 ∧ lo + 4 ≤ c ∧ c < hi ∧ hi ≤ c + 4 * a)
    ∨ (u = 4 ∧ s = -4 ∧ c - 4 < lo ∧ lo ≤ c - 4 + 4 * a ∧ c + 4 * a < hi))

def side (lo hi s u v : Int) : Bool :=
  if u = -4 then (if s = 0 then decide (lo ≤ v) else decide (hi ≤ v))
  else (if s = 0 then decide (v < hi) else decide (v < lo))

theorem okr_true {lo hi c s u : Int} {a : Nat} (hl : lo + 8 ≤ hi) (h : okr lo hi c s u a = true) (m : Nat) (v : Int)
    (hs : side lo hi s u v = true) :
    (∀ j : Nat, j < a + m → (c + (((m + 1 : Nat) : Int) * s + j * u) = v ↔ c + ((m : Int) * s + j * u) = fo lo hi v))
    ∧ c + (((m + 1 : Nat) : Int) * s + ((a + m : Nat) : Int) * u) ≠ v := by
  simp only [okr, decide_eq_true_eq] at h
  unfold fo
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;>
    simp [side] at hs <;> refine ⟨fun j hj => ?_, ?_⟩ <;> (repeat' split) <;> omega

theorem okr_false {lo hi c s u : Int} {a : Nat} (hl : lo + 8 ≤ hi) (h : okr lo hi c s u a = true) (m : Nat) (v : Int)
    (hs : side lo hi s u v = false) :
    (∀ j : Nat, j < a + m → (c + (((m + 1 : Nat) : Int) * s + ((j + 1 : Nat) : Int) * u) = v
        ↔ c + ((m : Int) * s + j * u) = fo lo hi v))
    ∧ c + (((m + 1 : Nat) : Int) * s + ((0 : Nat) : Int) * u) ≠ v := by
  simp only [okr, decide_eq_true_eq] at h
  unfold fo
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;>
    simp [side] at hs <;> refine ⟨fun j hj => ?_, ?_⟩ <;> (repeat' split) <;> omega

theorem vl_congr (l : List Ev) (u v u' v' a c a' c' : Int)
    (h : ∀ e ∈ l, (e.1 + u = a ∧ e.2.1 + v = c) ↔ (e.1 + u' = a' ∧ e.2.1 + v' = c')) :
    vl (l.map (sh u v)) a c = vl (l.map (sh u' v')) a' c' := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have h0 := h e (List.mem_cons_self ..)
    have h1 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [List.map_cons, sh, vl_cons]
    by_cases hz : e.1 + u = a ∧ e.2.1 + v = c
    · rw [if_pos hz, if_pos (h0.1 hz)]; exact congrArg _ h1
    · rw [if_neg hz, if_neg (fun h' => hz (h0.2 h'))]; exact h1

theorem vl_nil (l : List Ev) (u v a c : Int) (h : ∀ e ∈ l, ¬ (e.1 + u = a ∧ e.2.1 + v = c)) :
    vl (l.map (sh u v)) a c = [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, sh, vl_cons]
    rw [if_neg (h e (List.mem_cons_self ..))]
    exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

theorem vl_flatMap {α} (l : List α) (f : α → List Ev) (a c) :
    vl (l.flatMap f) a c = l.flatMap fun x => vl (f x) a c := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, vl_append, ih, List.flatMap_cons]

theorem flatMap_congr' {α β} (l : List α) (f g : α → List β) (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

def fx : Int → Int := fo (-12) 13
def fy : Int → Int := fo (-15) 12

def segOK (g : Seg) : Bool :=
  g.evW.all (fun e => okc (-12) 13 e.1 (g.sx + g.ux) && okc (-15) 12 e.2.1 (g.sy + g.uy))
  && ((g.uy == 0 && g.evV.all fun e => okr (-12) 13 e.1 g.sx g.ux g.a && okc (-15) 12 e.2.1 g.sy)
    || (g.ux == 0 && g.evV.all fun e => okc (-12) 13 e.1 g.sx && okr (-15) 12 e.2.1 g.sy g.uy g.a))

theorem seg_partner (g : Seg) (h : segOK g = true) (m : Nat) (a c : Int) :
    vl (segE (m + 1) g) a c = vl (segE m g) (fx a) (fy c) := by
  simp only [segOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hw, hv⟩ := h
  have hW : vl (g.evW.map (sh (((m + 1 : Nat) : Int) * (g.sx + g.ux)) (((m + 1 : Nat) : Int) * (g.sy + g.uy)))) a c
      = vl (g.evW.map (sh ((m : Int) * (g.sx + g.ux)) ((m : Int) * (g.sy + g.uy)))) (fx a) (fy c) := by
    apply vl_congr
    intro e he
    have := hw e he
    exact and_congr (okc_spec (by decide) this.1 m a) (okc_spec (by decide) this.2 m c)
  unfold segE
  rw [vl_append, vl_append, hW]
  congr 1
  rw [vl_flatMap, vl_flatMap]
  have key : ((∀ j : Nat, j < g.a + m → ∀ e ∈ g.evV,
        ((e.1 + (((m + 1 : Nat) : Int) * g.sx + j * g.ux) = a ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + j * g.uy) = c)
          ↔ (e.1 + ((m : Int) * g.sx + j * g.ux) = fx a ∧ e.2.1 + ((m : Int) * g.sy + j * g.uy) = fy c)))
      ∧ ∀ e ∈ g.evV, ¬ (e.1 + (((m + 1 : Nat) : Int) * g.sx + ((g.a + m : Nat) : Int) * g.ux) = a
          ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + ((g.a + m : Nat) : Int) * g.uy) = c))
    ∨ ((∀ j : Nat, j < g.a + m → ∀ e ∈ g.evV,
        ((e.1 + (((m + 1 : Nat) : Int) * g.sx + ((j + 1 : Nat) : Int) * g.ux) = a
            ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + ((j + 1 : Nat) : Int) * g.uy) = c)
          ↔ (e.1 + ((m : Int) * g.sx + j * g.ux) = fx a ∧ e.2.1 + ((m : Int) * g.sy + j * g.uy) = fy c)))
      ∧ ∀ e ∈ g.evV, ¬ (e.1 + (((m + 1 : Nat) : Int) * g.sx + ((0 : Nat) : Int) * g.ux) = a
          ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + ((0 : Nat) : Int) * g.uy) = c)) := by
    rcases hv with ⟨h0, hv⟩ | ⟨h0, hv⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side (-12) 13 g.sx g.ux a
      · right
        exact ⟨fun j hj e he => and_congr ((okr_false (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_false (by decide) (hv e he).1 m a hs).2 h'.1⟩
      · left
        exact ⟨fun j hj e he => and_congr ((okr_true (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_true (by decide) (hv e he).1 m a hs).2 h'.1⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side (-15) 12 g.sy g.uy c
      · right
        exact ⟨fun j hj e he => and_congr (okc_spec (by decide) (hv e he).1 m a) ((okr_false (by decide) (hv e he).2 m c hs).1 j hj),
          fun e he h' => (okr_false (by decide) (hv e he).2 m c hs).2 h'.2⟩
      · left
        exact ⟨fun j hj e he => and_congr (okc_spec (by decide) (hv e he).1 m a) ((okr_true (by decide) (hv e he).2 m c hs).1 j hj),
          fun e he h' => (okr_true (by decide) (hv e he).2 m c hs).2 h'.2⟩
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show g.a + (m + 1) = (g.a + m) + 1 from rfl, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, vl_nil _ _ _ _ _ h2, List.append_nil]
    exact flatMap_congr' _ _ _ fun j hj => vl_congr _ _ _ _ _ _ _ _ _ (h1 j (List.mem_range.1 hj))
  · rw [show g.a + (m + 1) = (g.a + m) + 1 from rfl, List.range_succ_eq_map, List.flatMap_cons,
      vl_nil _ _ _ _ _ h2, List.nil_append, List.flatMap_map]
    exact flatMap_congr' _ _ _ fun j hj => vl_congr _ _ _ _ _ _ _ _ _ (h1 j (List.mem_range.1 hj))

/-- turns made at `(a, c)` during double lap `m` -/
def T (m : Nat) (a c : Int) : List Bool := vl (segs.flatMap (segE m)) a c

theorem segs_ok : segs.all segOK = true := by decide +kernel

theorem segs_chain : chain segs 33 1 1 0 4 0 (37, 1, 1, 0, 4, 0) = true := by decide +kernel

theorem partner (m : Nat) (a c : Int) : T (m + 1) a c = T m (fx a) (fy c) := by
  unfold T
  rw [vl_flatMap, vl_flatMap]
  exact flatMap_congr' _ _ _ fun g hg => seg_partner g (List.all_eq_true.1 segs_ok g hg) m a c

/-! ## The induction over double laps -/

def tm : Nat → Nat
  | 0 => 18713
  | m + 1 => tm m + (lapW m).length

def Z (m : Nat) : State := run (tm m) start

theorem run_add (n k : Nat) : ∀ s, run (n + k) s = run k (run n s) := by
  induction n with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ n ih => intro s; rw [Nat.succ_add]; exact ih _

theorem Z_succ (m) : Z (m + 1) = run (lapW m).length (Z m) := run_add _ _ _

def Pos (m : Nat) : Prop := (Z m).x = 33 + m * 4 ∧ (Z m).y = 1 + m * 0 ∧ (Z m).dx = 1 ∧ (Z m).dy = 0

structure Inv (m : Nat) : Prop where
  pos : Pos m
  fol : foll (lapW m) (Z m)
  col : ∀ a c, (∃ k, T (m + 1 + k) a c ≠ []) → (Z (m + 1)).black a c = (Z m).black (fx a) (fy c)

theorem evZ (m) (h : Pos m) : evS (lapW m) (Z m) = segs.flatMap (segE m) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [evS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ segs _ _ _ _ _ _ segs_chain).1

theorem finZ (m) (h : Pos m) : finS (lapW m) (Z m) = (37 + (m : Int) * 4, 1 + (m : Int) * 0, 1, 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [finS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ segs _ _ _ _ _ _ segs_chain).2

theorem Inv.succ {m} (h : Inv m) : Inv (m + 1) := by
  have hg := good_of_foll _ _ h.fol
  have hp : Pos (m + 1) := by
    have := hg.2
    rw [finZ m h.pos, ← Z_succ] at this
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, h2, h3, h4⟩ := this
    refine ⟨?_, ?_, h3, h4⟩
    · rw [h1]; omega
    · rw [h2]; omega
  have hf : foll (lapW (m + 1)) (Z (m + 1)) := by
    apply foll_of_good
    intro a c
    rw [evZ _ hp]
    change good _ (T (m + 1) a c) = true
    by_cases he : T (m + 1) a c = []
    · rw [he]; rfl
    · rw [h.col a c ⟨0, he⟩, partner]
      have := (hg.1 (fx a) (fy c)).1
      rwa [evZ _ h.pos] at this
  refine ⟨hp, hf, ?_⟩
  rintro a c ⟨k, hk⟩
  have h1 := ((good_of_foll _ _ hf).1 a c).2
  rw [← Z_succ, evZ _ hp] at h1
  have h2 := (hg.1 (fx a) (fy c)).2
  rw [← Z_succ, evZ _ h.pos] at h2
  rw [h1, h2, h.col a c ⟨k + 1, by rw [show m + 1 + (k + 1) = m + 1 + 1 + k by omega]; exact hk⟩]
  change par _ (T (m + 1) a c) = par _ (T m (fx a) (fy c))
  rw [partner]

/-! ## Double lap 0, checked by computation in the kernel

The board inside the window `[-64, 64) × [-64, 64)` is stored as the bits of one natural number. -/

def idx (a c : Int) : Nat := ((c + 64) * 128 + (a + 64)).toNat

def bd (N : Nat) (a c : Int) : Bool :=
  decide (-64 ≤ a ∧ a < 64 ∧ -64 ≤ c ∧ c < 64) && N.testBit (idx a c)

/-- evaluate a natural number before going on (keeps kernel terms small) -/
def force {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k (m + 1)) n

theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

/-- headings 0,1,2,3 = north, east, south, west -/
def hdx (d : Nat) : Int := if d = 1 then 1 else if d = 3 then -1 else 0
def hdy (d : Nat) : Int := if d = 0 then 1 else if d = 2 then -1 else 0

structure Rel (N p d : Nat) (s : State) : Prop where
  b : ∀ a c, s.black a c = bd N a c
  x : s.x = (p % 128 : Nat) - 64
  y : s.y = (p / 128 : Nat) - 64
  hd : d < 4
  dx : s.dx = hdx d
  dy : s.dy = hdy d

def inside (p : Nat) : Bool :=
  Nat.ble 128 p && (Nat.ble p 16255 && (Nat.ble 1 (p % 128) && Nat.ble (p % 128) 126))

def nd (b : Bool) (d : Nat) : Nat := (d + cond b 3 1) % 4
/-- index after one move with heading `d`; the four offsets +128, +1, -128, -1 are packed in one number -/
def np (p d : Nat) : Nat := p + (Nat.shiftRight 17045717760 (9 * d)) % 512 - 128
def bit (N p : Nat) : Bool := Nat.beq (Nat.shiftRight N p % 2) 1

theorem bit_eq (N p) : bit N p = N.testBit p := by
  have h : N.testBit p = decide (N / 2 ^ p % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [h, bit, show Nat.shiftRight N p = N >>> p from rfl, Nat.shiftRight_eq_div_pow]
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

theorem inside_iff {p} : inside p = true → 128 ≤ p ∧ p ≤ 16255 ∧ 1 ≤ p % 128 ∧ p % 128 ≤ 126 := by
  simp only [inside, Bool.and_eq_true, Nat.ble_eq]; exact id

theorem idx_self {p : Nat} : idx ((p % 128 : Nat) - 64) ((p / 128 : Nat) - 64) = p := by
  unfold idx; omega

theorem Rel.read {N p d s} (h : Rel N p d s) (hp : inside p = true) : s.black s.x s.y = bit N p := by
  have := inside_iff hp
  rw [h.b, h.x, h.y, bd, idx_self, bit_eq]
  have : (-64 : Int) ≤ (p % 128 : Nat) - 64 ∧ ((p % 128 : Nat) : Int) - 64 < 64
      ∧ (-64 : Int) ≤ (p / 128 : Nat) - 64 ∧ ((p / 128 : Nat) : Int) - 64 < 64 := by omega
  rw [decide_eq_true this, Bool.true_and]

theorem Rel.step {N p d s} (h : Rel N p d s) (hp : inside p = true) :
    Rel (Nat.xor N (2 ^ p)) (np p (nd (bit N p) d)) (nd (bit N p) d) (step s) := by
  have hr := h.read hp
  have hi := inside_iff hp
  have hd := h.hd
  have hd4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have e0 : Nat.shiftRight 17045717760 (9 * 0) % 512 = 256 := by decide
  have e1 : Nat.shiftRight 17045717760 (9 * 1) % 512 = 129 := by decide
  have e2 : Nat.shiftRight 17045717760 (9 * 2) % 512 = 0 := by decide
  have e3 : Nat.shiftRight 17045717760 (9 * 3) % 512 = 127 := by decide
  refine ⟨fun a c => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := h.b a c
    show (if a = s.x ∧ c = s.y then !(s.black s.x s.y) else s.black a c) = _
    rw [bd] at hb ⊢
    rw [show Nat.xor N (2 ^ p) = N ^^^ (2 ^ p) from rfl, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hz : a = s.x ∧ c = s.y
    · rw [if_pos hz, hr, bit_eq]
      obtain ⟨rfl, rfl⟩ := hz
      have hw : (-64 : Int) ≤ s.x ∧ s.x < 64 ∧ -64 ≤ s.y ∧ s.y < 64 := by rw [h.x, h.y]; omega
      have he : idx s.x s.y = p := by rw [h.x, h.y]; exact idx_self
      simp [hw, he]
    · rw [if_neg hz, hb]
      by_cases hw : -64 ≤ a ∧ a < 64 ∧ -64 ≤ c ∧ c < 64
      · have : ¬ p = idx a c := by
          intro he; apply hz; rw [h.x, h.y]; unfold idx at he; omega
        simp [this]
      · simp [hw]
  all_goals
    try simp only [Langton.step, hr]
    try simp only [h.x, h.y, h.dx, h.dy]
    rcases hd4 with rfl | rfl | rfl | rfl <;> cases bit N p <;>
      simp [nd, np, hdx, hdy, e0, e1, e2, e3] <;> omega

/-- run `n` steps, then ask `k` about the result -/
def sim : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool
  | 0, N, p, d, k => k N p d
  | n + 1, N, p, d, k =>
    cond (inside p)
      (force (nd (bit N p) d) fun d' => force (np p d') fun p' => force (Nat.xor N (2 ^ p)) fun N' => sim n N' p' d' k)
      false

theorem sim_spec (k) (n : Nat) : ∀ {N p d s}, Rel N p d s → sim n N p d k = true →
    ∃ N' p' d', Rel N' p' d' (run n s) ∧ k N' p' d' = true := by
  induction n with
  | zero => intro N p d s h hk; exact ⟨N, p, d, h, hk⟩
  | succ n ih =>
    intro N p d s h hk
    simp only [sim, force_eq] at hk
    cases hp : inside p
    · rw [hp] at hk; cases hk
    · rw [hp] at hk; exact ih (h.step hp) hk

def sameB (a b : Bool) : Bool := cond a b (!b)

theorem sameB_eq {a b : Bool} : sameB a b = true → a = b := by cases a <;> cases b <;> decide

/-- follow the word `w`, recording the visited squares in `v` -/
noncomputable def simW (w : List Bool) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool)
    (fun N p d v k => k N p d v)
    (fun b _ ih N p d v k =>
      cond (inside p && sameB (bit N p) b)
        (force (nd b d) fun d' => force (np p d') fun p' => force (Nat.xor N (2 ^ p)) fun N' =>
          force (Nat.lor v (2 ^ p)) fun v' => ih N' p' d' v' k)
        false) w

theorem simW_nil (N p d v k) : simW [] N p d v k = k N p d v := rfl
theorem simW_cons (b w N p d v k) : simW (b :: w) N p d v k =
    cond (inside p && sameB (bit N p) b)
      (force (nd b d) fun d' => force (np p d') fun p' => force (Nat.xor N (2 ^ p)) fun N' =>
        force (Nat.lor v (2 ^ p)) fun v' => simW w N' p' d' v' k)
      false := rfl

theorem bd_lor {v p : Nat} {a c : Int} (h : bd v a c = true) : bd (Nat.lor v (2 ^ p)) a c = true := by
  rw [bd, show Nat.lor v (2 ^ p) = v ||| (2 ^ p) from rfl, Nat.testBit_or]
  simp only [bd, Bool.and_eq_true] at h
  simp [h.1, h.2]

theorem simW_spec (k) (w : List Bool) : ∀ {N p d v s}, Rel N p d s → simW w N p d v k = true →
    foll w s ∧ ∃ N' p' d' v', Rel N' p' d' (run w.length s) ∧ k N' p' d' v' = true
      ∧ (∀ a c, bd v a c = true → bd v' a c = true)
      ∧ ∀ a c, vl (evS w s) a c ≠ [] → bd v' a c = true := by
  induction w with
  | nil => intro N p d v s h hk; exact ⟨trivial, N, p, d, v, h, hk, fun _ _ => id, fun _ _ h => (h rfl).elim⟩
  | cons b w ih =>
    intro N p d v s h hk
    rw [simW_cons] at hk
    simp only [force_eq] at hk
    cases hc : (inside p && sameB (bit N p) b)
    · rw [hc] at hk; cases hk
    · rw [hc] at hk
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hp, hb⟩ := hc
      obtain rfl := sameB_eq hb
      have hr := h.read hp
      obtain ⟨hf, N', p', d', v', h1, h2, h3, h4⟩ := ih (h.step hp) hk
      refine ⟨⟨hr, hf⟩, N', p', d', v', h1, h2, fun a c ha => h3 a c (bd_lor ha), fun a c ha => ?_⟩
      rw [evS_cons _ w s hr, vl_cons] at ha
      by_cases hz : s.x = a ∧ s.y = c
      · apply h3
        obtain ⟨rfl, rfl⟩ := hz
        have hi := inside_iff hp
        have hw : (-64 : Int) ≤ s.x ∧ s.x < 64 ∧ -64 ≤ s.y ∧ s.y < 64 := by rw [h.x, h.y]; omega
        have he : idx s.x s.y = p := by rw [h.x, h.y]; exact idx_self
        rw [bd, he, show Nat.lor v (2 ^ p) = v ||| (2 ^ p) from rfl, Nat.testBit_or, Nat.testBit_two_pow]
        simp [hw]
      · rw [if_neg hz] at ha; exact h4 a c ha

/-- `Leg w`: whoever stands at board `N`, square `p`, heading `d` makes the turns `w`, reaches
`N'`, `p'`, `d'`, and visits only squares recorded in `v'` -/
def Leg (w : List Bool) (N p d v N' p' d' v' : Nat) : Prop :=
  ∀ s, Rel N p d s → foll w s ∧ Rel N' p' d' (run w.length s)
    ∧ (∀ a c, bd v a c = true → bd v' a c = true) ∧ ∀ a c, vl (evS w s) a c ≠ [] → bd v' a c = true

def isAtV (N p d v N' p' d' v' : Nat) : Bool :=
  Nat.beq N' N && (Nat.beq p' p && (Nat.beq d' d && Nat.beq v' v))

theorem Leg.of_sim {w N p d v N' p' d' v'} (hk : simW w N p d v (isAtV N' p' d' v') = true) :
    Leg w N p d v N' p' d' v' := by
  intro s h
  obtain ⟨hf, N₁, p₁, d₁, v₁, hr, h1, h2, h3⟩ := simW_spec _ _ h hk
  simp only [isAtV, Bool.and_eq_true] at h1
  obtain rfl := Nat.eq_of_beq_eq_true h1.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.2.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.2.2
  exact ⟨hf, hr, h2, h3⟩

theorem foll_append (w₁ w₂ : List Bool) : ∀ s, foll w₁ s → foll w₂ (run w₁.length s) → foll (w₁ ++ w₂) s := by
  induction w₁ with
  | nil => intro s _ h; exact h
  | cons b w ih => intro s h1 h2; exact ⟨h1.1, ih _ h1.2 h2⟩

theorem evS_append (w₁ w₂ s) (h : foll w₁ s) :
    evS (w₁ ++ w₂) s = evS w₁ s ++ evS w₂ (run w₁.length s) := by
  have := (good_of_foll _ _ h).2
  rw [evS, ev_append]
  change _ ++ ev w₂ (finS w₁ s).1 (finS w₁ s).2.1 (finS w₁ s).2.2.1 (finS w₁ s).2.2.2 = _
  rw [← this]; rfl

theorem Leg.trans {w₁ w₂ N p d v N' p' d' v' M q e u} (h1 : Leg w₁ N p d v N' p' d' v')
    (h2 : Leg w₂ N' p' d' v' M q e u) : Leg (w₁ ++ w₂) N p d v M q e u := by
  intro s h
  obtain ⟨f1, r1, m1, z1⟩ := h1 s h
  obtain ⟨f2, r2, m2, z2⟩ := h2 _ r1
  refine ⟨foll_append _ _ _ f1 f2, by rw [List.length_append, run_add]; exact r2,
    fun a c h => m2 a c (m1 a c h), fun a c h => ?_⟩
  rw [evS_append _ _ _ f1, vl_append] at h
  by_cases h' : vl (evS w₁ s) a c = []
  · rw [h', List.nil_append] at h; exact z2 a c h
  · exact m2 a c (z1 a c h')

/-- the partners of `(a, c)` on all earlier double laps are never visited -/
def orb (v : Nat) : Nat → Int → Int → Bool
  | 0, _, _ => false
  | n + 1, a, c => !bd v (fx a) (fy c) && ((fx a == a && fy c == c) || orb v n (fx a) (fy c))

def itx : Nat → Int → Int
  | 0, a => a
  | n + 1, a => itx n (fx a)
def ity : Nat → Int → Int
  | 0, a => a
  | n + 1, a => ity n (fy a)

theorem itx_fix {a} (h : fx a = a) : ∀ k, itx k a = a
  | 0 => rfl
  | k + 1 => by rw [itx, h]; exact itx_fix h k
theorem ity_fix {a} (h : fy a = a) : ∀ k, ity k a = a
  | 0 => rfl
  | k + 1 => by rw [ity, h]; exact ity_fix h k

theorem orb_spec (v n) : ∀ a c, orb v n a c = true → ∀ k, bd v (itx (k + 1) a) (ity (k + 1) c) = false := by
  induction n with
  | zero => intro a c h; cases h
  | succ n ih =>
    intro a c h k
    simp only [orb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rcases h.2 with h2 | h2
    · have := h.1
      rw [itx_fix h2.1, ity_fix h2.2]; rwa [h2.1, h2.2] at this
    · cases k with
      | zero => exact h.1
      | succ k => exact ih _ _ h2 k

theorem T_iter (k : Nat) : ∀ a c, T k a c = T 0 (itx k a) (ity k c) := by
  induction k with
  | zero => intro a c; rfl
  | succ k ih => intro a c; rw [partner, ih]; rfl

/-- all squares of the window `[-68, 68)²`: the new colour equals the partner's old colour,
or no later double lap ever comes back to the square -/
def chkD (S0 S1 v : Nat) : Bool :=
  (List.range 136).all fun i => (List.range 136).all fun j =>
    (bd S1 ((i : Int) - 68) ((j : Int) - 68) == bd S0 (fx ((i : Int) - 68)) (fy ((j : Int) - 68)))
      || orb v 40 ((i : Int) - 68) ((j : Int) - 68)

theorem bd_out {N : Nat} {a c : Int} (h : ¬ (-64 ≤ a ∧ a < 64 ∧ -64 ≤ c ∧ c < 64)) : bd N a c = false := by
  simp [bd, h]

theorem chkD_spec {S0 S1 v} (h : chkD S0 S1 v = true) (a c : Int) :
    bd S1 a c = bd S0 (fx a) (fy c) ∨ ∀ k, bd v (itx (k + 1) a) (ity (k + 1) c) = false := by
  by_cases hw : -68 ≤ a ∧ a < 68 ∧ -68 ≤ c ∧ c < 68
  · have h1 := List.all_eq_true.1 h (a + 68).toNat (List.mem_range.2 (by omega))
    have h2 := List.all_eq_true.1 h1 (c + 68).toNat (List.mem_range.2 (by omega))
    rw [show (((a + 68).toNat : Nat) : Int) - 68 = a by omega,
      show (((c + 68).toNat : Nat) : Int) - 68 = c by omega] at h2
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h2 | h2
    · exact .inl h2
    · exact .inr (orb_spec _ _ _ _ h2)
  · left
    rw [bd_out (by omega), bd_out]
    unfold fx fy fo
    (repeat' split) <;> omega

def pack : List (Int × Int) → Nat
  | [] => 0
  | z :: l => Nat.lor (pack l) (2 ^ idx z.1 z.2)

theorem pack_spec (l : List (Int × Int))
    (h : l.all (fun z => decide (-64 ≤ z.1 ∧ z.1 < 64 ∧ -64 ≤ z.2 ∧ z.2 < 64)) = true) (a c : Int) :
    l.contains (a, c) = bd (pack l) a c := by
  induction l with
  | nil => simp [pack, bd]
  | cons z l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := ih h.2
    rw [List.contains_cons, ih, pack, bd, bd,
      show Nat.lor (pack l) (2 ^ idx z.1 z.2) = pack l ||| 2 ^ idx z.1 z.2 from rfl, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hw : -64 ≤ a ∧ a < 64 ∧ -64 ≤ c ∧ c < 64
    · by_cases he : (a, c) = z
      · subst he; simp [hw]
      · have : ¬ idx z.1 z.2 = idx a c := by
          intro h'; apply he; unfold idx at h'
          have : a = z.1 ∧ c = z.2 := by omega
          rw [this.1, this.2]
        have hb : ((a, c) == z) = false := by simpa using he
        simp [hw, this, hb]
    · have hb : ((a, c) == z) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact hw h.1
      simp [hw, hb]

/-! ### Boards at intermediate times (each one is checked below, not trusted) -/

def B0 : Nat :=
  0x60000000000000000000000000000000800000000000000000000000000000010000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000210000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000040080000000000000000000000000000202000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000042000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B1 : Nat :=
  0x180000000000000000000000000000003cf300000000000000000000000000005b3c99800000000000000000000000004a31f240000000000000000000000000296898e0000000000000000000000000208f0fa000000000000000000000000074ea10000000000000000000000000007c64dd800000000000000000000000002af10080000000000000000000000000270a75c00000000000000000000000007daa47c0000000000000000000000000a2891c8000000000000000000000000086941e8000000000000000000000000048ac5fc000000000000000000000000059b25dc0000000000000000000000000e2aae680000000000000000000000000f8a244800000000000000000000000009860fc40000000000000000000000000887725400000000000000000000000005af613800000000000000000000000006ed25100000000000000000000000000021041000000000000000000000000017c094380000000000000000000000001c664168000000000000000000000000093f354000000000000000000000000006667d9000000000000000000000000000003388000000000000000000000000000001a8000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B2 : Nat :=
  0x180000000000000000000000000000003ccf33000000000000000000000000005bf3fc998000000000000000000000004ac331f2400000000000000000000000285b6898e0000000000000000000000022ffff0fa00000000000000000000000723cf2100000000000000000000000007b387edd80000000000000000000000028168b008000000000000000000000002488f275c000000000000000000000007f4ea241c00000000000000000000000a8c64d108000000000000000000000008caf10008000000000000000000000004a70a741c000000000000000000000005bdaa461c00000000000000000000000ee2891c0800000000000000000000000fe6941e08000000000000000000000005e8ac5e1c000000000000000000000004d9b25c7c00000000000000000000000f82aae6c800000000000000000000000f98a245e8000000000000000000000008d860fdfc000000000000000000000009e87725dc000000000000000000000005faf61368000000000000000000000004e2d2514800000000000000000000000f89104fc400000000000000000000000eb9095254000000000000000000000004030401380000000000000000000000062d004d100000000000000000000000089010041000000000000000000000001fd03e15b800000000000000000000001e704f016800000000000000000000000bd0ff854000000000000000000000000659168050000000000000000000000000ff8ccd48000000000000000000000000193fff6800000000000000000000000000cccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B3 : Nat :=
  0x180000000000000000000000000000003cccf3330000000000000000000000005bff3ffc9980000000000000000000004acc3331f240000000000000000000002805a16898e0000000000000000000002287e1ff0fa0000000000000000000007203c0f21000000000000000000000007b21807edd80000000000000000000002805b68b00800000000000000000000024affff275c0000000000000000000007f23cf2241c000000000000000000000a8b387ed1080000000000000000000008c8168b00080000000000000000000004a488f2741c0000000000000000000005bf4ea2401c000000000000000000000ee8c64d1008000000000000000000000fecaf1000080000000000000000000005ea70a7401c0000000000000000000004dbdaa4601c000000000000000000000f8e2891c008000000000000000000000e1e6941e00800000000000000000000041e8ac5e01c00000000000000000000040d9b25c61c000000000000000000000e182aae6c08000000000000000000000f998a245e080000000000000000000008cd860fde1c0000000000000000000009fe87725c7c0000000000000000000005ffaf6136c80000000000000000000004ce2d2515e8000000000000000000000f989104fdfc000000000000000000000e0b909525dc00000000000000000000040030401368000000000000000000000422d004d148000000000000000000000e0901004fc4000000000000000000000eb903e1525400000000000000000000040304f001380000000000000000000006ed0ff84d10000000000000000000000020116804100000000000000000000017c0380015b8000000000000000000001c664600016800000000000000000000093fe333354000000000000000000000066649fffd500000000000000000000000003333334800000000000000000000000000000168000000000000000000000000000000300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B4 : Nat :=
  0x180000000000000000000000000000003cc000000000000000000000000000005be000000000000000000000000000004ad330cccc0000000000000000000000282fe7ff92660000000000000000000022b324ccc7f90000000000000000000072000c006263800000000000000000007b2000001ecf8000000000000000000028005a168b010000000000000000000024a87e1ff276000000000000000000007f203c0f224200000000000000000000a8b21807ed17000000000000000000008c805b68b007000000000000000000004a4affff2742000000000000000000005bf23cf2240200000000000000000000ee8b387ed10700000000000000000000fec8168b0007000000000000000000005ea488f27402000000000000000000004dbf4ea2400200000000000000000000f8e8c64d100700000000000000000000e1ecaf1000070000000000000000000041ea70a740020000000000000000000040dbdaa4600200000000000000000000e18e2891c00700000000000000000000e01e6941e00700000000000000000000401e8ac5e00200000000000000000000400d9b25c60200000000000000000000e0182aae6c0700000000000000000000f9998a245e07000000000000000000008ccd860fde02000000000000000000009ffe87725c62000000000000000000005fffaf6136c7000000000000000000004cce2d2515e700000000000000000000f9989104fde200000000000000000000e00b909525c200000000000000000000400030401367000000000000000000004022d004d14d00000000000000000000e00901004fc800000000000000000000e0b903e1525200000000000000000000400304f0013100000000000000000000422d0ff84d1500000000000000000000e090116804fe00000000000000000000eb903e0015240000000000000000000040304f000014000000000000000000006ed0ff8004de0000000000000000000002011680004e000000000000000000017c038000014400000000000000000001c664600000140000000000000000000093fe333333520000000000000000000066649fffffda0000000000000000000000033333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B5 : Nat :=
  0x60000000000000000000000000000000c33330ccccc0000000000000000000016fffe7fff926600000000000000000012b3324cccc7f90000000000000000000a0000c000626380000000000000000002a00000001ecf800000000000000000168005a0168b010000000000000000001da807e01ff276000000000000000000082003c00f224200000000000000000008b2018007ed170000000000000000001c8005a168b0070000000000000000002a4a87e1ff274200000000000000000023f203c0f22402000000000000000000128b21807ed10700000000000000000004c805b68b00070000000000000000002ca4affff2740200000000000000000039bf23cf22400200000000000000000010e8b387ed100700000000000000000011ec8168b0000700000000000000000039ea488f27400200000000000000000038dbf4ea240002000000000000000000118e8c64d10007000000000000000000101ecaf1000007000000000000000000381ea70a740002000000000000000000380dbdaa4600020000000000000000001018e2891c00070000000000000000001001e6941e00070000000000000000003801e8ac5e00020000000000000000003800d9b25c6002000000000000000000100182aae6c007000000000000000000119998a245e0070000000000000000001cccd860fde00200000000000000000005ffe87725c60200000000000000000021fffaf6136c0700000000000000000038cce2d2515e07000000000000000000119989104fde020000000000000000001000b909525c62000000000000000000380003040136c700000000000000000038022d004d15e70000000000000000001000901004fde2000000000000000000100b903e1525c20000000000000000003800304f0013670000000000000000003822d0ff84d14d00000000000000000010090116804fc800000000000000000010b903e0015258000000000000000000380304f00001380000000000000000003a2d0ff8004d10000000000000000000109011680004100000000000000000001b903e000015b800000000000000000020304f000001680000000000000000007cd0ff800005400000000000000000007199168000005000000000000000000027ff8ccccccd4800000000000000000019993fffffff680000000000000000000000cccccccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B6 : Nat :=
  0x180000000000000000000000000000003cccccf33333000000000000000000005bffff3ffffc998000000000000000004acccc333331f2400000000000000000280005a0016898e00000000000000000228007e001ff0fa00000000000000000720003c000f2100000000000000000007b200180007edd800000000000000000280005a0168b0080000000000000000024a807e01ff275c000000000000000007f2003c00f2241c00000000000000000a8b2018007ed108000000000000000008c8005a168b0008000000000000000004a4a87e1ff2741c000000000000000005bf203c0f22401c00000000000000000ee8b21807ed100800000000000000000fec805b68b00008000000000000000005ea4affff27401c000000000000000004dbf23cf224001c00000000000000000f8e8b387ed1000800000000000000000e1ec8168b0000080000000000000000041ea488f274001c0000000000000000040dbf4ea240001c00000000000000000e18e8c64d10000800000000000000000e01ecaf1000000800000000000000000401ea70a740001c00000000000000000400dbdaa460001c00000000000000000e018e2891c0000800000000000000000e001e6941e00008000000000000000004001e8ac5e0001c000000000000000004000d9b25c6001c00000000000000000e00182aae6c000800000000000000000f99998a245e0008000000000000000008cccd860fde001c000000000000000009fffe87725c601c000000000000000005ffffaf6136c008000000000000000004ccce2d2515e00800000000000000000f99989104fde01c00000000000000000e000b909525c61c00000000000000000400003040136c080000000000000000040022d004d15e0800000000000000000e000901004fde1c00000000000000000e00b903e1525c7c000000000000000004000304f00136c8000000000000000004022d0ff84d15e800000000000000000e0090116804fdfc00000000000000000e0b903e001525dc00000000000000000400304f0000136800000000000000000422d0ff8004d14800000000000000000e09011680004fc400000000000000000eb903e0000152540000000000000000040304f000000138000000000000000006ed0ff800004d1000000000000000000020116800000410000000000000000017c03e00000015b800000000000000001c664c00000001680000000000000000093ffe0000000540000000000000000006665f00000000500000000000000000000032cccccccd480000000000000000000007ffffffff680000000000000000000000cccccccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B7 : Nat :=
  0x60000000000000000000000000000000c333330cccccc00000000000000000016ffffe7ffff9266000000000000000012b33324ccccc7f900000000000000000a00000c00006263800000000000000002a0000000001ecf80000000000000001680005a00168b0100000000000000001da8007e001ff27600000000000000000820003c000f2242000000000000000008b200180007ed1700000000000000001c80005a0168b00700000000000000002a4a807e01ff2742000000000000000023f2003c00f224020000000000000000128b2018007ed107000000000000000004c8005a168b000700000000000000002ca4a87e1ff27402000000000000000039bf203c0f224002000000000000000010e8b21807ed1007000000000000000011ec805b68b00007000000000000000039ea4affff274002000000000000000038dbf23cf22400020000000000000000118e8b387ed100070000000000000000101ec8168b0000070000000000000000381ea488f27400020000000000000000380dbf4ea240000200000000000000001018e8c64d10000700000000000000001001ecaf1000000700000000000000003801ea70a740000200000000000000003800dbdaa4600002000000000000000010018e2891c00007000000000000000010001e6941e00007000000000000000038001e8ac5e00002000000000000000038000d9b25c6000200000000000000001000182aae6c000700000000000000001199998a245e000700000000000000001ccccd860fde0002000000000000000065fffe87725c6002000000000000000011ffffaf6136c007000000000000000058ccce2d2515e0070000000000000000e199989104fde0020000000000000000e0000b909525c60200000000000000004000003040136c070000000000000000400022d004d15e070000000000000000e0000901004fde020000000000000000e000b903e1525c62000000000000000040000304f00136c7000000000000000040022d0ff84d15e70000000000000000e00090116804fde20000000000000000e00b903e001525c200000000000000004000304f0000136700000000000000004022d0ff8004d14d0000000000000000e009011680004fc80000000000000000e0b903e0000152520000000000000000400304f0000001310000000000000000422d0ff800004d150000000000000000e0901168000004fe0000000000000000eb903e0000001524000000000000000040304f000000001400000000000000006ed0ff80000004de0000000000000000020116800000004e00000000000000017c038000000001440000000000000001c664600000000014000000000000000093fe333333333352000000000000000066649fffffffffda0000000000000000000333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B8 : Nat :=
  0x180000000000000000000000000000003ccccccf3333330000000000000000005bfffff3fffffc9980000000000000004accccc3333331f240000000000000002800005a00016898e0000000000000002280007e0001ff0fa0000000000000007200003c0000f21000000000000000007b20001800007edd80000000000000002800005a00168b00800000000000000024a8007e001ff275c0000000000000007f20003c000f2241c000000000000000a8b200180007ed1080000000000000008c80005a0168b00080000000000000004a4a807e01ff2741c0000000000000005bf2003c00f22401c000000000000000ee8b2018007ed1008000000000000000fec8005a168b000080000000000000005ea4a87e1ff27401c0000000000000004dbf203c0f224001c000000000000000f8e8b21807ed10008000000000000000e1ec805b68b00000800000000000000041ea4affff274001c00000000000000040dbf23cf2240001c000000000000000e18e8b387ed100008000000000000000e01ec8168b0000008000000000000000401ea488f2740001c000000000000000400dbf4ea2400001c000000000000000e018e8c64d1000008000000000000000e001ecaf1000000080000000000000004001ea70a7400001c0000000000000004000dbdaa4600001c000000000000000e0018e2891c000008000000000000000e0001e6941e00000800000000000000140001e8ac5e00001c00000000000000080000d9b25c60001c0000000000000010000182aae6c000080000000000000011999998a245e00008000000000000001cccccd860fde0001c0000000000000005ffffe87725c6001c0000000000000021fffffaf6136c00080000000000000038cccce2d2515e00080000000000000011999989104fde001c00000000000000100000b909525c601c0000000000000038000003040136c008000000000000003800022d004d15e00800000000000000100000901004fde01c0000000000000010000b903e1525c61c00000000000000380000304f00136c0800000000000000380022d0ff84d15e08000000000000001000090116804fde1c000000000000001000b903e001525c7c0000000000000038000304f0000136c80000000000000038022d0ff8004d15e80000000000000010009011680004fdfc00000000000000100b903e00001525dc000000000000003800304f0000001368000000000000003822d0ff800004d14800000000000000100901168000004fc40000000000000010b903e0000001525400000000000000380304f00000000138000000000000003a2d0ff80000004d1000000000000000109011680000000410000000000000001b903e0000000015b80000000000000020304f000000000168000000000000007cd0ff800000000540000000000000007199168000000000500000000000000027ff8ccccccccccd480000000000000019993fffffffffff68000000000000000000cccccccccccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def E1 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000005bffffff3ffffffc99800000000000004acccccc33333331f24000000000000028000005a000016898e000000000000022800007e00001ff0fa000000000000072000003c00000f210000000000000007b2000018000007edd8000000000000028000005a000168b008000000000000024a80007e0001ff275c00000000000007f200003c0000f2241c0000000000000a8b20001800007ed10800000000000008c800005a00168b000800000000000004a4a8007e001ff2741c00000000000005bf20003c000f22401c0000000000000ee8b200180007ed10080000000000000fec80005a0168b0000800000000000005ea4a807e01ff27401c00000000000004dbf2003c00f224001c0000000000000f8e8b2018007ed100080000000000000e1ec8005a168b000008000000000000041ea4a87e1ff274001c000000000000040dbf203c0f2240001c0000000000000e18e8b21807ed1000080000000000000e01ec805b68b00000080000000000000401ea4affff2740001c0000000000000400dbf23cf22400001c0000000000000e018e8b387ed10000080000000000000e001ec8168b0000000800000000000004001ea488f27400001c00000000000004000dbf4ea24000001c0000000000000e0018e8c64d100000080000000000000e0001ecaf1000000008000000000000040001ea70a74000001c000000000000040000dbdaa46000001c0000000000000e00018e2891c00000080000000000000e00001e6941e00000080000000000001400001e8ac5e000001c0000000000000800000d9b25c600001c000000000000100000182aae6c000008000000000000119999998a245e0000080000000000001ccccccd860fde00001c00000000000005fffffe87725c60001c00000000000021ffffffaf6136c0000800000000000038ccccce2d2515e00008000000000000119999989104fde0001c0000000000001000000b909525c6001c000000000000380000003040136c000800000000000038000022d004d15e00080000000000001000000901004fde001c000000000000100000b903e1525c601c0000000000003800000304f00136c0080000000000003800022d0ff84d15e00800000000000010000090116804fde01c00000000000010000b903e001525c61c000000000000380000304f0000136c08000000000000380022d0ff8004d15e08000000000000100009011680004fde1c0000000000001000b903e00001525c7c00000000000038000304f000000136c800000000000038022d0ff800004d15e80000000000001000901168000004fdfc000000000000100b903e0000001525dc0000000000003800304f0000000013680000000000003822d0ff80000004d14800000000000010090116800000004fc400000000000010b903e0000000015254000000000000380304f00000000001380000000000003a2d0ff8000000004d10000000000000109011680000000004100000000000001b903e000000000015b800000000000020304f000000000001680000000000007cd0ff800000000005400000000000007199168000000000005000000000000027ff8ccccccccccccd4800000000000019993fffffffffffff680000000000000000cccccccccccccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- squares visited during double lap 0 -/
def Vis : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000007fffffffffffffff99800000000000007ffffffffffffffffbc00000000000003ffffffffffffffeffe00000000000003f7fffffffffffffffe00000000000007ffffffffffffffbff800000000000007f8ccccdb3333363ff800000000000003f80000000000003ff800000000000003f80000000000003ffc00000000000007f00000000000003ffc0000000000000ef00000000000000cf80000000000000fe000000000000000f8000000000000078000000000000001fc00000000000007c000000000000001fc0000000000000fc000000000000000f80000000000000fe000000000000000f800000000000007e000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000017c000000000000001fc0000000000001f8000000000000001fc0000000000001f0000000000000000f80000000000001f8000000000000000f80000000000001f8000000000000001fc0000000000000fe000000000000001fc0000000000003fe000000000000000f80000000000003fc000000000000000f80000000000001f8000000000000001fc0000000000001f0000000000000001fc0000000000003f8000000000000000f80000000000003f8000000000000000f80000000000001f0000000000000001fc0000000000001f0000000000000001fc0000000000003f8000000000000000f80000000000003f8000000000000000f80000000000001f0000000000000001fc0000000000001f0000000000000001fc0000000000003f8000000000000000f80000000000003f8000000000000000f80000000000001f0000000000000001fc0000000000001f0000000000000001fc0000000000003f8000000000000000f80000000000003f8000000000000001f80000000000001f0000000000000001fc0000000000001f0000000000000000fc0000000000003f8000000000000000f80000000000003f8000000000000000780000000000001f000000000000000ffc0000000000001f000000000000000fdc0000000000003f000000000000001ff80000000000003de00000000000001ff00000000000001ff98000000000000ff00000000000001fffc6cccccccccccff80000000000003fffdffffffffffffff80000000000007fffffffffffffffffe00000000000007fff7ffffffffffffff00000000000003ffffffffffffffffff80000000000001999fffffffffffffff80000000000000000cccccccccccccc700000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def isAt (N p d : Nat) (N' p' d' : Nat) : Bool := Nat.beq N' N && (Nat.beq p' p && Nat.beq d' d)

def C1 : Nat :=
  0x60000000000000000000000000000000c30000000000000000000000000000016fe000000000000000000000000000012b0ccccf333333000000000000000000a01ffff3fffffc9980000000000000002a0cccc3333331f240000000000000016800005a00016898e000000000000001da80007e0001ff0fa0000000000000008200003c0000f21000000000000000008b20001800007edd8000000000000001c800005a00168b008000000000000002a4a8007e001ff275c0000000000000023f20003c000f2241c00000000000000128b200180007ed1080000000000000004c80005a0168b0008000000000000002ca4a807e01ff2741c0000000000000039bf2003c00f22401c0000000000000010e8b2018007ed10080000000000000011ec8005a168b000080000000000000039ea4a87e1ff27401c0000000000000038dbf203c0f224001c00000000000000118e8b21807ed1000800000000000000101ec805b68b00000800000000000000381ea4affff274001c00000000000000380dbf23cf2240001c000000000000001018e8b387ed100008000000000000001001ec8168b0000008000000000000003801ea488f2740001c000000000000003800dbf4ea2400001c0000000000000010018e8c64d10000080000000000000010001ecaf1000000080000000000000038001ea70a7400001c0000000000000038000dbdaa4600001c00000000000000100018e2891c00000800000000000000100001e6941e00000800000000000000380001e8ac5e00001c00000000000000380000d9b25c60001c0000000000000010000182aae6c000080000000000000011999998a245e00008000000000000001cccccd860fde0001c0000000000000005ffffe87725c6001c0000000000000021fffffaf6136c00080000000000000038cccce2d2515e00080000000000000011999989104fde001c00000000000000100000b909525c601c0000000000000038000003040136c008000000000000003800022d004d15e00800000000000000100000901004fde01c0000000000000010000b903e1525c61c00000000000000380000304f00136c0800000000000000380022d0ff84d15e08000000000000001000090116804fde1c000000000000001000b903e001525c7c0000000000000038000304f0000136c80000000000000038022d0ff8004d15e80000000000000010009011680004fdfc00000000000000100b903e00001525dc000000000000003800304f0000001368000000000000003822d0ff800004d14800000000000000100901168000004fc40000000000000010b903e0000001525400000000000000380304f00000000138000000000000003a2d0ff80000004d1000000000000000109011680000000410000000000000001b903e0000000015b80000000000000020304f000000000168000000000000007cd0ff800000000540000000000000007199168000000000500000000000000027ff8ccccccccccd480000000000000019993fffffffffff68000000000000000000cccccccccccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U1 : Nat :=
  0x60000000000000000000000000000000e3000000000000000000000000000001f7e00000000000000000000000000001f7e00000000000000000000000000000ffe0000000000000000000000000000078c00000000000000000000000000001d8000000000000000000000000000001f8000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e000000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001c0000000000000000000000000000000c000000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C2 : Nat :=
  0x60000000000000000000000000000000c3333330ccccc00000000000000000016fffffe7ffffe00000000000000000012b333324ccccd3000000000000000000a000000c00002c9980000000000000002a000000000021f240000000000000016800005a00016898e000000000000001da80007e0001ff0fa0000000000000008200003c0000f21000000000000000008b20001800007edd8000000000000001c800005a00168b008000000000000002a4a8007e001ff275c0000000000000023f20003c000f2241c00000000000000128b200180007ed1080000000000000004c80005a0168b0008000000000000002ca4a807e01ff2741c0000000000000039bf2003c00f22401c0000000000000010e8b2018007ed10080000000000000011ec8005a168b000080000000000000039ea4a87e1ff27401c0000000000000038dbf203c0f224001c00000000000000118e8b21807ed1000800000000000000101ec805b68b00000800000000000000381ea4affff274001c00000000000000380dbf23cf2240001c000000000000001018e8b387ed100008000000000000001001ec8168b0000008000000000000003801ea488f2740001c000000000000003800dbf4ea2400001c0000000000000010018e8c64d10000080000000000000010001ecaf1000000080000000000000038001ea70a7400001c0000000000000038000dbdaa4600001c00000000000000100018e2891c00000800000000000000100001e6941e00000800000000000000380001e8ac5e00001c00000000000000380000d9b25c60001c0000000000000010000182aae6c000080000000000000011999998a245e00008000000000000001cccccd860fde0001c0000000000000005ffffe87725c6001c0000000000000021fffffaf6136c00080000000000000038cccce2d2515e00080000000000000011999989104fde001c00000000000000100000b909525c601c0000000000000038000003040136c008000000000000003800022d004d15e00800000000000000100000901004fde01c0000000000000010000b903e1525c61c00000000000000380000304f00136c0800000000000000380022d0ff84d15e08000000000000001000090116804fde1c000000000000001000b903e001525c7c0000000000000038000304f0000136c80000000000000038022d0ff8004d15e80000000000000010009011680004fdfc00000000000000100b903e00001525dc000000000000003800304f0000001368000000000000003822d0ff800004d14800000000000000100901168000004fc40000000000000010b903e0000001525400000000000000380304f00000000138000000000000003a2d0ff80000004d1000000000000000109011680000000410000000000000001b903e0000000015b80000000000000020304f000000000168000000000000007cd0ff800000000540000000000000007199168000000000500000000000000027ff8ccccccccccd480000000000000019993fffffffffff68000000000000000000cccccccccccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U2 : Nat :=
  0x60000000000000000000000000000000e3333330ccccc0000000000000000001f7fffff7ffffe0000000000000000001f7ffffffffffe0000000000000000000fffffffffffff000000000000000000078ccccc3333310000000000000000001d8000000000000000000000000000001f8000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e000000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001c0000000000000000000000000000000c000000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C3 : Nat :=
  0x60000000000000000000000000000000c3333330ccccccc000000000000000016fffffe7fffff92660000000000000012b333324cccccc7f9000000000000000a000000c0000062638000000000000002a000000000001ecf8000000000000016800005a000168b01000000000000001da80007e0001ff2760000000000000008200003c0000f22420000000000000008b20001800007ed17000000000000001c800005a00168b007000000000000002a4a8007e001ff27420000000000000023f20003c000f2240200000000000000128b200180007ed1070000000000000004c80005a0168b0007000000000000002ca4a807e01ff274020000000000000039bf2003c00f2240020000000000000010e8b2018007ed10070000000000000011ec8005a168b000070000000000000039ea4a87e1ff2740020000000000000038dbf203c0f224000200000000000000118e8b21807ed1000600000000000000101ec805b68b00000800000000000000381ea4affff274001c00000000000000380dbf23cf2240001c000000000000001018e8b387ed100008000000000000001001ec8168b0000008000000000000003801ea488f2740001c000000000000003800dbf4ea2400001c0000000000000010018e8c64d10000080000000000000010001ecaf1000000080000000000000038001ea70a7400001c0000000000000038000dbdaa4600001c00000000000000100018e2891c00000800000000000000100001e6941e00000800000000000000380001e8ac5e00001c00000000000000380000d9b25c60001c0000000000000010000182aae6c000080000000000000011999998a245e00008000000000000001cccccd860fde0001c0000000000000005ffffe87725c6001c0000000000000021fffffaf6136c00080000000000000038cccce2d2515e00080000000000000011999989104fde001c00000000000000100000b909525c601c0000000000000038000003040136c008000000000000003800022d004d15e00800000000000000100000901004fde01c0000000000000010000b903e1525c61c00000000000000380000304f00136c0800000000000000380022d0ff84d15e08000000000000001000090116804fde1c000000000000001000b903e001525c7c0000000000000038000304f0000136c80000000000000038022d0ff8004d15e80000000000000010009011680004fdfc00000000000000100b903e00001525dc000000000000003800304f0000001368000000000000003822d0ff800004d14800000000000000100901168000004fc40000000000000010b903e0000001525400000000000000380304f00000000138000000000000003a2d0ff80000004d1000000000000000109011680000000410000000000000001b903e0000000015b80000000000000020304f000000000168000000000000007cd0ff800000000540000000000000007199168000000000500000000000000027ff8ccccccccccd480000000000000019993fffffffffff68000000000000000000cccccccccccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U3 : Nat :=
  0x60000000000000000000000000000000e3333330ccccccc00000000000000001f7fffff7fffffde66000000000000001f7fffffffffffffff000000000000000fffffffffffffbbff80000000000000078ccccc33333303ff800000000000001d80000000000003ff000000000000001f80000000000003fc000000000000000f00000000000003fe000000000000000f00000000000000cf000000000000001e000000000000000f0000000000000038000000000000001e000000000000003c000000000000001e000000000000001c000000000000000f000000000000000c000000000000000f0000000000000038000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000e000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C4 : Nat :=
  0x60000000000000000000000000000000c3333330ccccccc000000000000000016fffffe7fffff92660000000000000012b333324cccccc7f9000000000000000a000000c0000062638000000000000002a000000000001ecf8000000000000016800005a000168b01000000000000001da80007e0001ff2760000000000000008200003c0000f22420000000000000008b20001800007ed17000000000000001c800005a00168b007000000000000002a4a8007e001ff27420000000000000023f20003c000f2240200000000000000128b200180007ed1070000000000000004c80005a0168b0007000000000000002ca4a807e01ff274020000000000000039bf2003c00f2240020000000000000010e8b2018007ed10070000000000000011ec8005a168b000070000000000000039ea4a87e1ff2740020000000000000038dbf203c0f224000200000000000000118e8b21807ed1000700000000000000101ec805b68b00000700000000000000381ea4affff274000200000000000000380dbf23cf22400002000000000000001018e8b387ed100007000000000000001001ec8168b0000007000000000000003801ea488f27400002000000000000003800dbf4ea240000020000000000000010018e8c64d10000070000000000000010001ecaf1000000070000000000000038001ea70a740000020000000000000038000dbdaa4600000200000000000000100018e2891c00000700000000000000100001e6941e00000700000000000000380001e8ac5e00000200000000000000380000d9b25c6000020000000000000010000182aae6c000070000000000000011999998a245e00007000000000000001cccccd860fde000020000000000000005ffffe87725c600020000000000000021fffffaf6136c00070000000000000038cccce2d2515e00070000000000000011999989104fde000200000000000000100000b909525c60020000000000000038000003040136c007000000000000003800022d004d15e00700000000000000100000901004fde0020000000000000010000b903e1525c60200000000000000380000304f00136c0700000000000000380022d0ff84d15e07000000000000001000090116804fde02000000000000001000b903e001525c620000000000000038000304f0000136c70000000000000038022d0ff8004d15e70000000000000010009011680004fde200000000000000100b903e00001525c2000000000000003800304f0000001367000000000000003822d0ff800004d14d00000000000000100901168000004fc80000000000000010b903e0000001525200000000000000380304f00000000133000000000000003a2d0ff80000004d1300000000000000109011680000000416000000000000001b903e0000000015b80000000000000020304f000000000168000000000000007cd0ff800000000540000000000000007199168000000000500000000000000027ff8ccccccccccd480000000000000019993fffffffffff68000000000000000000cccccccccccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U4 : Nat :=
  0x60000000000000000000000000000000e3333330ccccccc00000000000000001f7fffff7fffffde66000000000000001f7fffffffffffffff000000000000000fffffffffffffbbff80000000000000078ccccc33333303ff800000000000001d80000000000003ff000000000000001f80000000000003fc000000000000000f00000000000003fe000000000000000f00000000000000cf000000000000001e000000000000000f0000000000000038000000000000001e000000000000003c000000000000001e000000000000001c000000000000000f000000000000000c000000000000000f0000000000000038000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e0000000000000030000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f000000000000000000000000000000070000000000000000000000000000000c0000000000000000000000000000000e0000000000000000000000000000000f0000000000000000000000000000000700000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C5 : Nat :=
  0x60000000000000000000000000000000c3333330ccccccc000000000000000016fffffe7fffff92660000000000000012b333324cccccc7f9000000000000000a000000c0000062638000000000000002a000000000001ecf8000000000000016800005a000168b01000000000000001da80007e0001ff2760000000000000008200003c0000f22420000000000000008b20001800007ed17000000000000001c800005a00168b007000000000000002a4a8007e001ff27420000000000000023f20003c000f2240200000000000000128b200180007ed1070000000000000004c80005a0168b0007000000000000002ca4a807e01ff274020000000000000039bf2003c00f2240020000000000000010e8b2018007ed10070000000000000011ec8005a168b000070000000000000039ea4a87e1ff2740020000000000000038dbf203c0f224000200000000000000118e8b21807ed1000700000000000000101ec805b68b00000700000000000000381ea4affff274000200000000000000380dbf23cf22400002000000000000001018e8b387ed100007000000000000001001ec8168b0000007000000000000003801ea488f27400002000000000000003800dbf4ea240000020000000000000010018e8c64d10000070000000000000010001ecaf1000000070000000000000038001ea70a740000020000000000000038000dbdaa4600000200000000000000100018e2891c00000700000000000000100001e6941e00000700000000000000380001e8ac5e00000200000000000000380000d9b25c6000020000000000000010000182aae6c000070000000000000011999998a245e00007000000000000001cccccd860fde000020000000000000005ffffe87725c600020000000000000021fffffaf6136c00070000000000000038cccce2d2515e00070000000000000011999989104fde000200000000000000100000b909525c60020000000000000038000003040136c007000000000000003800022d004d15e00700000000000000100000901004fde0020000000000000010000b903e1525c60200000000000000380000304f00136c0700000000000000380022d0ff84d15e07000000000000001000090116804fde02000000000000001000b903e001525c620000000000000038000304f0000136c70000000000000038022d0ff8004d15e70000000000000010009011680004fde200000000000000100b903e00001525c2000000000000003800304f0000001367000000000000003822d0ff800004d14d00000000000000100901168000004fc80000000000000010b903e0000001525200000000000000380304f00000000131000000000000003a2d0ff80000004d15000000000000001090116800000004fe000000000000001b903e0000000015240000000000000020304f000000000014000000000000007cd0ff8000000004de0000000000000071991680000000004e0000000000000027ff8ccccccc0001440000000000000019993ffffff8000014000000000000000000cccccccd33335200000000000000000000000005ffffda0000000000000000000000000333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U5 : Nat :=
  0x60000000000000000000000000000000e3333330ccccccc00000000000000001f7fffff7fffffde66000000000000001f7fffffffffffffff000000000000000fffffffffffffbbff80000000000000078ccccc33333303ff800000000000001d80000000000003ff000000000000001f80000000000003fc000000000000000f00000000000003fe000000000000000f00000000000000cf000000000000001e000000000000000f0000000000000038000000000000001e000000000000003c000000000000001e000000000000001c000000000000000f000000000000000c000000000000000f0000000000000038000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e0000000000000030000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f000000000000000000000000000000070000000000000000000000000000000c0000000000000000000000000000000e0000000000000000000000000000000f00000000000000000000000000000007000000000000000000000000000000fe000000000000000000000000000000fc000000000000000000000000000001fc000000000000000000000000000001fe000000000000000000000000000000fe00000000000000000000000000ccccfc00000000000000000000000007fffffc00000000000000000000000007fffffe00000000000000000000000007ffffbe0000000000000000000000000333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C6 : Nat :=
  0x60000000000000000000000000000000c3333330ccccccc000000000000000016fffffe7fffff92660000000000000012b333324cccccc7f9000000000000000a000000c0000062638000000000000002a000000000001ecf8000000000000016800005a000168b01000000000000001da80007e0001ff2760000000000000008200003c0000f22420000000000000008b20001800007ed17000000000000001c800005a00168b007000000000000002a4a8007e001ff27420000000000000023f20003c000f2240200000000000000128b200180007ed1070000000000000004c80005a0168b0007000000000000002ca4a807e01ff274020000000000000039bf2003c00f2240020000000000000010e8b2018007ed10070000000000000011ec8005a168b000070000000000000039ea4a87e1ff2740020000000000000038dbf203c0f224000200000000000000118e8b21807ed1000700000000000000101ec805b68b00000700000000000000381ea4affff274000200000000000000380dbf23cf22400002000000000000001018e8b387ed100007000000000000001001ec8168b0000007000000000000003801ea488f27400002000000000000003800dbf4ea240000020000000000000010018e8c64d10000070000000000000010001ecaf1000000070000000000000038001ea70a740000020000000000000038000dbdaa4600000200000000000000100018e2891c00000700000000000000100001e6941e00000700000000000000380001e8ac5e00000200000000000000380000d9b25c6000020000000000000010000182aae6c000070000000000000011999998a245e00007000000000000001cccccd860fde000020000000000000005ffffe87725c600020000000000000021fffffaf6136c00070000000000000038cccce2d2515e00070000000000000011999989104fde000200000000000000100000b909525c60020000000000000038000003040136c007000000000000003800022d004d15e00700000000000000100000901004fde0020000000000000010000b903e1525c60200000000000000380000304f00136c0700000000000000380022d0ff84d15e07000000000000001000090116804fde02000000000000001000b903e001525c620000000000000038000304f0000136c70000000000000038022d0ff8004d15e70000000000000010009011680004fde200000000000000100b903e00001525c2000000000000003800304f0000001367000000000000003822d0ff800004d14d00000000000000100901168000004fc80000000000000010b903e0000001525200000000000000380304f00000000131000000000000003a2d0ff80000004d15000000000000001090116800000004fe000000000000001b903e0000000015240000000000000020304f000000000014000000000000007cd0ff8000000004de0000000000000070011680000000004e000000000000003c0380000000000144000000000000003664600000000000140000000000000033fe333333333333520000000000000006649fffffffffffda0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U6 : Nat :=
  0x60000000000000000000000000000000e3333330ccccccc00000000000000001f7fffff7fffffde66000000000000001f7fffffffffffffff000000000000000fffffffffffffbbff80000000000000078ccccc33333303ff800000000000001d80000000000003ff000000000000001f80000000000003fc000000000000000f00000000000003fe000000000000000f00000000000000cf000000000000001e000000000000000f0000000000000038000000000000001e000000000000003c000000000000001e000000000000001c000000000000000f000000000000000c000000000000000f0000000000000038000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e0000000000000030000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f000000000000000000000000000000070000000000000000000000000000000c0000000000000000000000000000000e0000000000000000000000000000000f00000000000000000000000000000007000000000000000000000000000000fe000000000000000000000000000000fc000000000000000000000000000001fc000000000000000000000000000001fe000000000000000198000000000000fe000000000000001bfc0cccccccccccfc000000000000003ffddffffffffffffc0000000000000037fffffffffffffffe000000000000000667bfffffffffffbe0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C7 : Nat :=
  0x60000000000000000000000000000000c3333330ccccccc000000000000000016fffffe7fffff92660000000000000012b333324cccccc7f9000000000000000a000000c0000062638000000000000002a000000000001ecf8000000000000016800005a000168b01000000000000001da80007e0001ff2760000000000000008200003c0000f22420000000000000008b20001800007ed17000000000000001c800005a00168b007000000000000002a4a8007e001ff27420000000000000023f20003c000f2240200000000000000128b200180007ed1070000000000000004c80005a0168b0007000000000000002ca4a807e01ff274020000000000000039bf2003c00f2240020000000000000010e8b2018007ed10070000000000000011ec8005a168b000070000000000000039ea4a87e1ff2740020000000000000038dbf203c0f224000200000000000000118e8b21807ed1000700000000000000101ec805b68b00000700000000000000381ea4affff274000200000000000000380dbf23cf22400002000000000000001018e8b387ed100007000000000000001001ec8168b0000007000000000000003801ea488f27400002000000000000003800dbf4ea240000020000000000000010018e8c64d10000070000000000000010001ecaf1000000070000000000000038001ea70a740000020000000000000038000dbdaa4600000200000000000000100018e2891c00000700000000000000400001e6941e00000700000000000000600001e8ac5e00000200000000000000400000d9b25c60000200000000000000e0000182aae6c0000700000000000000f9999998a245e00007000000000000008cccccd860fde00002000000000000009fffffe87725c60002000000000000005ffffffaf6136c0007000000000000004ccccce2d2515e000700000000000000f9999989104fde000200000000000000e00000b909525c60020000000000000040000003040136c007000000000000004000022d004d15e00700000000000000e00000901004fde00200000000000000e0000b903e1525c60200000000000000400000304f00136c0700000000000000400022d0ff84d15e0700000000000000e000090116804fde0200000000000000e000b903e001525c620000000000000040000304f0000136c70000000000000040022d0ff8004d15e700000000000000e0009011680004fde200000000000000e00b903e00001525c2000000000000004000304f0000001367000000000000004022d0ff800004d14d00000000000000e00901168000004fc800000000000000e0b903e0000001525200000000000000400304f0000000013100000000000000422d0ff80000004d1500000000000000e090116800000004fe00000000000000eb903e0000000015240000000000000040304f000000000014000000000000006ed0ff8000000004de0000000000000002011680000000004e000000000000017c038000000000014400000000000001c664600000000000140000000000000093fe333333333333520000000000000066649fffffffffffda0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U7 : Nat :=
  0x60000000000000000000000000000000e3333330ccccccc00000000000000001f7fffff7fffffde66000000000000001f7fffffffffffffff000000000000000fffffffffffffbbff80000000000000078ccccc33333303ff800000000000001d80000000000003ff000000000000001f80000000000003fc000000000000000f00000000000003fe000000000000000f00000000000000cf000000000000001e000000000000000f0000000000000038000000000000001e000000000000003c000000000000001e000000000000001c000000000000000f000000000000000c000000000000000f0000000000000038000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000001e000000000000000f000000000000003c000000000000001e000000000000003c000000000000001e000000000000001e000000000000000f000000000000007e000000000000000f000000000000007c000000000000001e0000000000000078000000000000001e00000000000000f0000000000000000f00000000000000f8000000000000000f00000000000000f8000000000000001e00000000000000fe000000000000001e000000000000007e000000000000000f000000000000007c000000000000000f00000000000000f8000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000700000000000000f0000000000000000c00000000000000f0000000000000000e0000000000000078000000000000000f0000000000000078000000000000000700000000000000f000000000000000fe00000000000000f000000000000000fc000000000000007000000000000001fc000000000000001e00000000000001fe000000000000007f98000000000000fe00000000000001fbfc0cccccccccccfc00000000000001fffddffffffffffffc00000000000000f7fffffffffffffffe000000000000006667bfffffffffffbe0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C8 : Nat :=
  0x60000000000000000000000000000000f3333330ccccccc000000000000000016fffffe7fffff9266000000000000001eb333324cccccc7f9000000000000006a000000c000006263800000000000005b2000000000001ecf800000000000002e000005a000168b010000000000000024a80007e0001ff276000000000000007f200003c0000f224200000000000000a8b20001800007ed17000000000000008c800005a00168b007000000000000004a4a8007e001ff2742000000000000005bf20003c000f2240200000000000000ee8b200180007ed10700000000000000fec80005a0168b0007000000000000005ea4a807e01ff27402000000000000004dbf2003c00f22400200000000000000f8e8b2018007ed100700000000000000e1ec8005a168b000070000000000000041ea4a87e1ff2740020000000000000040dbf203c0f224000200000000000000e18e8b21807ed1000700000000000000e01ec805b68b00000700000000000000401ea4affff274000200000000000000400dbf23cf2240000200000000000000e018e8b387ed10000700000000000000e001ec8168b0000007000000000000004001ea488f27400002000000000000004000dbf4ea2400000200000000000000e0018e8c64d100000700000000000000e0001ecaf1000000070000000000000040001ea70a740000020000000000000040000dbdaa4600000200000000000000e00018e2891c00000700000000000000e00001e6941e00000700000000000000400001e8ac5e00000200000000000000400000d9b25c60000200000000000000e0000182aae6c0000700000000000000f9999998a245e00007000000000000008cccccd860fde00002000000000000009fffffe87725c60002000000000000005ffffffaf6136c0007000000000000004ccccce2d2515e000700000000000000f9999989104fde000200000000000000e00000b909525c60020000000000000040000003040136c007000000000000004000022d004d15e00700000000000000e00000901004fde00200000000000000e0000b903e1525c60200000000000000400000304f00136c0700000000000000400022d0ff84d15e0700000000000000e000090116804fde0200000000000000e000b903e001525c620000000000000040000304f0000136c70000000000000040022d0ff8004d15e700000000000000e0009011680004fde200000000000000e00b903e00001525c2000000000000004000304f0000001367000000000000004022d0ff800004d14d00000000000000e00901168000004fc800000000000000e0b903e0000001525200000000000000400304f0000000013100000000000000422d0ff80000004d1500000000000000e090116800000004fe00000000000000eb903e0000000015240000000000000040304f000000000014000000000000006ed0ff8000000004de0000000000000002011680000000004e000000000000017c038000000000014400000000000001c664600000000000140000000000000093fe333333333333520000000000000066649fffffffffffda0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U8 : Nat :=
  0x60000000000000000000000000000000f3333330ccccccc00000000000000001f7fffff7fffffde66000000000000001f7fffffffffffffff000000000000006fffffffffffffbbff800000000000007f8ccccc33333303ff800000000000003f80000000000003ff000000000000003f80000000000003fc000000000000007f00000000000003fe00000000000000ef00000000000000cf00000000000000fe000000000000000f0000000000000078000000000000001e000000000000007c000000000000001e00000000000000fc000000000000000f00000000000000fe000000000000000f000000000000007e000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e0000000000000078000000000000001e00000000000000f0000000000000000f00000000000000f8000000000000000f00000000000000f8000000000000001e00000000000000fe000000000000001e000000000000007e000000000000000f000000000000007c000000000000000f00000000000000f8000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000700000000000000f0000000000000000c00000000000000f0000000000000000e0000000000000078000000000000000f0000000000000078000000000000000700000000000000f000000000000000fe00000000000000f000000000000000fc000000000000007000000000000001fc000000000000001e00000000000001fe000000000000007f98000000000000fe00000000000001fbfc0cccccccccccfc00000000000001fffddffffffffffffc00000000000000f7fffffffffffffffe000000000000006667bfffffffffffbe0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C9 : Nat :=
  0x180000000000000000000000000000003cccccccc000000000000000000000005bffffff2000000000000000000000004acccccc6ccccccc000000000000000028000005bfffff926600000000000000228000078cccccc7f90000000000000072000003c000006263800000000000007b2000018000001ecf8000000000000028000005a000168b010000000000000024a80007e0001ff276000000000000007f200003c0000f224200000000000000a8b20001800007ed17000000000000008c800005a00168b007000000000000004a4a8007e001ff2742000000000000005bf20003c000f2240200000000000000ee8b200180007ed10700000000000000fec80005a0168b0007000000000000005ea4a807e01ff27402000000000000004dbf2003c00f22400200000000000000f8e8b2018007ed100700000000000000e1ec8005a168b000070000000000000041ea4a87e1ff2740020000000000000040dbf203c0f224000200000000000000e18e8b21807ed1000700000000000000e01ec805b68b00000700000000000000401ea4affff274000200000000000000400dbf23cf2240000200000000000000e018e8b387ed10000700000000000000e001ec8168b0000007000000000000004001ea488f27400002000000000000004000dbf4ea2400000200000000000000e0018e8c64d100000700000000000000e0001ecaf1000000070000000000000040001ea70a740000020000000000000040000dbdaa4600000200000000000000e00018e2891c00000700000000000000e00001e6941e00000700000000000000400001e8ac5e00000200000000000000400000d9b25c60000200000000000000e0000182aae6c0000700000000000000f9999998a245e00007000000000000008cccccd860fde00002000000000000009fffffe87725c60002000000000000005ffffffaf6136c0007000000000000004ccccce2d2515e000700000000000000f9999989104fde000200000000000000e00000b909525c60020000000000000040000003040136c007000000000000004000022d004d15e00700000000000000e00000901004fde00200000000000000e0000b903e1525c60200000000000000400000304f00136c0700000000000000400022d0ff84d15e0700000000000000e000090116804fde0200000000000000e000b903e001525c620000000000000040000304f0000136c70000000000000040022d0ff8004d15e700000000000000e0009011680004fde200000000000000e00b903e00001525c2000000000000004000304f0000001367000000000000004022d0ff800004d14d00000000000000e00901168000004fc800000000000000e0b903e0000001525200000000000000400304f0000000013100000000000000422d0ff80000004d1500000000000000e090116800000004fe00000000000000eb903e0000000015240000000000000040304f000000000014000000000000006ed0ff8000000004de0000000000000002011680000000004e000000000000017c038000000000014400000000000001c664600000000000140000000000000093fe333333333333520000000000000066649fffffffffffda0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U9 : Nat :=
  0x180000000000000000000000000000003cccccccc000000000000000000000007fffffffe000000000000000000000007fffffffeccccccc00000000000000003fffffffffffffde66000000000000003f7fffffffffffffff000000000000007fffffffffffffbbff800000000000007f8ccccdb3333303ff800000000000003f80000000000003ff000000000000003f80000000000003fc000000000000007f00000000000003fe00000000000000ef00000000000000cf00000000000000fe000000000000000f0000000000000078000000000000001e000000000000007c000000000000001e00000000000000fc000000000000000f00000000000000fe000000000000000f000000000000007e000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e0000000000000078000000000000001e00000000000000f0000000000000000f00000000000000f8000000000000000f00000000000000f8000000000000001e00000000000000fe000000000000001e000000000000007e000000000000000f000000000000007c000000000000000f00000000000000f8000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000700000000000000f0000000000000000c00000000000000f0000000000000000e0000000000000078000000000000000f0000000000000078000000000000000700000000000000f000000000000000fe00000000000000f000000000000000fc000000000000007000000000000001fc000000000000001e00000000000001fe000000000000007f98000000000000fe00000000000001fbfc0cccccccccccfc00000000000001fffddffffffffffffc00000000000000f7fffffffffffffffe000000000000006667bfffffffffffbe0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C10 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000005bffffff3ffffffc98000000000000004acccccc33333331f30000000000000028000005a00001689a0000000000000022800007e00001ff0e0000000000000072000003c00000f203800000000000007b2000018000007ecf8000000000000028000005a000168b010000000000000024a80007e0001ff276000000000000007f200003c0000f224200000000000000a8b20001800007ed17000000000000008c800005a00168b007000000000000004a4a8007e001ff2742000000000000005bf20003c000f2240200000000000000ee8b200180007ed10700000000000000fec80005a0168b0007000000000000005ea4a807e01ff27402000000000000004dbf2003c00f22400200000000000000f8e8b2018007ed100700000000000000e1ec8005a168b000070000000000000041ea4a87e1ff2740020000000000000040dbf203c0f224000200000000000000e18e8b21807ed1000700000000000000e01ec805b68b00000700000000000000401ea4affff274000200000000000000400dbf23cf2240000200000000000000e018e8b387ed10000700000000000000e001ec8168b0000007000000000000004001ea488f27400002000000000000004000dbf4ea2400000200000000000000e0018e8c64d100000700000000000000e0001ecaf1000000070000000000000040001ea70a740000020000000000000040000dbdaa4600000200000000000000e00018e2891c00000700000000000000e00001e6941e00000700000000000000400001e8ac5e00000200000000000000400000d9b25c60000200000000000000e0000182aae6c0000700000000000000f9999998a245e00007000000000000008cccccd860fde00002000000000000009fffffe87725c60002000000000000005ffffffaf6136c0007000000000000004ccccce2d2515e000700000000000000f9999989104fde000200000000000000e00000b909525c60020000000000000040000003040136c007000000000000004000022d004d15e00700000000000000e00000901004fde00200000000000000e0000b903e1525c60200000000000000400000304f00136c0700000000000000400022d0ff84d15e0700000000000000e000090116804fde0200000000000000e000b903e001525c620000000000000040000304f0000136c70000000000000040022d0ff8004d15e700000000000000e0009011680004fde200000000000000e00b903e00001525c2000000000000004000304f0000001367000000000000004022d0ff800004d14d00000000000000e00901168000004fc800000000000000e0b903e0000001525200000000000000400304f0000000013100000000000000422d0ff80000004d1500000000000000e090116800000004fe00000000000000eb903e0000000015240000000000000040304f000000000014000000000000006ed0ff8000000004de0000000000000002011680000000004e000000000000017c038000000000014400000000000001c664600000000000140000000000000093fe333333333333520000000000000066649fffffffffffda0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U10 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000007fffffffffffffff98000000000000007ffffffffffffffffb000000000000003ffffffffffffffeff000000000000003f7fffffffffffffff000000000000007ffffffffffffffbff800000000000007f8ccccdb3333363ff800000000000003f80000000000003ff000000000000003f80000000000003fc000000000000007f00000000000003fe00000000000000ef00000000000000cf00000000000000fe000000000000000f0000000000000078000000000000001e000000000000007c000000000000001e00000000000000fc000000000000000f00000000000000fe000000000000000f000000000000007e000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e000000000000007c000000000000001e00000000000000fe000000000000000f00000000000000fe000000000000000f000000000000007c000000000000001e0000000000000078000000000000001e00000000000000f0000000000000000f00000000000000f8000000000000000f00000000000000f8000000000000001e00000000000000fe000000000000001e000000000000007e000000000000000f000000000000007c000000000000000f00000000000000f8000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000700000000000000f0000000000000000c00000000000000f0000000000000000e0000000000000078000000000000000f0000000000000078000000000000000700000000000000f000000000000000fe00000000000000f000000000000000fc000000000000007000000000000001fc000000000000001e00000000000001fe000000000000007f98000000000000fe00000000000001fbfc0cccccccccccfc00000000000001fffddffffffffffffc00000000000000f7fffffffffffffffe000000000000006667bfffffffffffbe0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C11 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000005bffffff3ffffffc99800000000000004acccccc33333331f24000000000000028000005a000016898e000000000000022800007e00001ff0fa000000000000072000003c00000f210000000000000007b2000018000007edd8000000000000028000005a000168b008000000000000024a80007e0001ff275c00000000000007f200003c0000f2241c0000000000000a8b20001800007ed10800000000000008c800005a00168b000800000000000004a4a8007e001ff2741c00000000000005bf20003c000f22401c0000000000000ee8b200180007ed10080000000000000fec80005a0168b0000800000000000005ea4a807e01ff27401c00000000000004dbf2003c00f224001c0000000000000f8e8b2018007ed100080000000000000e1ec8005a168b000008000000000000041ea4a87e1ff274001c000000000000040dbf203c0f2240001c0000000000000e18e8b21807ed1000080000000000000e01ec805b68b00000080000000000000401ea4affff2740001c0000000000000400dbf23cf22400001c0000000000000e018e8b387ed10000080000000000000e001ec8168b0000000800000000000004001ea488f27400001c00000000000004000dbf4ea24000001c0000000000000e0018e8c64d100000080000000000000e0001ecaf1000000008000000000000040001ea70a74000001c000000000000040000dbdaa46000001c0000000000000e00018e2891c00000080000000000000e00001e6941e00000080000000000000400001e8ac5e000001c0000000000000400000d9b25c600001c0000000000000e0000182aae6c0000080000000000000f9999998a245e00000800000000000008cccccd860fde00001c00000000000009fffffe87725c60000400000000000005ffffffaf6136c0005000000000000004ccccce2d2515e000700000000000000f9999989104fde000200000000000000e00000b909525c60020000000000000040000003040136c007000000000000004000022d004d15e00700000000000000e00000901004fde00200000000000000e0000b903e1525c60200000000000000400000304f00136c0700000000000000400022d0ff84d15e0700000000000000e000090116804fde0200000000000000e000b903e001525c620000000000000040000304f0000136c70000000000000040022d0ff8004d15e700000000000000e0009011680004fde200000000000000e00b903e00001525c2000000000000004000304f0000001367000000000000004022d0ff800004d14d00000000000000e00901168000004fc800000000000000e0b903e0000001525200000000000000400304f0000000013100000000000000422d0ff80000004d1500000000000000e090116800000004fe00000000000000eb903e0000000015240000000000000040304f000000000014000000000000006ed0ff8000000004de0000000000000002011680000000004e000000000000017c038000000000014400000000000001c664600000000000140000000000000093fe333333333333520000000000000066649fffffffffffda0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U11 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000007fffffffffffffff99800000000000007ffffffffffffffffbc00000000000003ffffffffffffffeffe00000000000003f7fffffffffffffffe00000000000007ffffffffffffffbff800000000000007f8ccccdb3333363ff800000000000003f80000000000003ff800000000000003f80000000000003ffc00000000000007f00000000000003ffc0000000000000ef00000000000000cf80000000000000fe000000000000000f8000000000000078000000000000001fc00000000000007c000000000000001fc0000000000000fc000000000000000f80000000000000fe000000000000000f800000000000007e000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc000000000000078000000000000001fc0000000000000f0000000000000000f80000000000000f8000000000000000f80000000000000f8000000000000001fc0000000000000fe000000000000001fc00000000000007e000000000000000f000000000000007c000000000000000f00000000000000f8000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000f00000000000000f0000000000000001e00000000000000f0000000000000001e0000000000000078000000000000000f0000000000000078000000000000000700000000000000f0000000000000000c00000000000000f0000000000000000e0000000000000078000000000000000f0000000000000078000000000000000700000000000000f000000000000000fe00000000000000f000000000000000fc000000000000007000000000000001fc000000000000001e00000000000001fe000000000000007f98000000000000fe00000000000001fbfc0cccccccccccfc00000000000001fffddffffffffffffc00000000000000f7fffffffffffffffe000000000000006667bfffffffffffbe0000000000000000033333333333333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C12 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000005bffffff3ffffffc99800000000000004acccccc33333331f24000000000000028000005a000016898e000000000000022800007e00001ff0fa000000000000072000003c00000f210000000000000007b2000018000007edd8000000000000028000005a000168b008000000000000024a80007e0001ff275c00000000000007f200003c0000f2241c0000000000000a8b20001800007ed10800000000000008c800005a00168b000800000000000004a4a8007e001ff2741c00000000000005bf20003c000f22401c0000000000000ee8b200180007ed10080000000000000fec80005a0168b0000800000000000005ea4a807e01ff27401c00000000000004dbf2003c00f224001c0000000000000f8e8b2018007ed100080000000000000e1ec8005a168b000008000000000000041ea4a87e1ff274001c000000000000040dbf203c0f2240001c0000000000000e18e8b21807ed1000080000000000000e01ec805b68b00000080000000000000401ea4affff2740001c0000000000000400dbf23cf22400001c0000000000000e018e8b387ed10000080000000000000e001ec8168b0000000800000000000004001ea488f27400001c00000000000004000dbf4ea24000001c0000000000000e0018e8c64d100000080000000000000e0001ecaf1000000008000000000000040001ea70a74000001c000000000000040000dbdaa46000001c0000000000000e00018e2891c00000080000000000000e00001e6941e00000080000000000000400001e8ac5e000001c0000000000000400000d9b25c600001c0000000000000e0000182aae6c0000080000000000000f9999998a245e00000800000000000008cccccd860fde00001c00000000000009fffffe87725c60001c00000000000005ffffffaf6136c0000800000000000004ccccce2d2515e000080000000000000f9999989104fde0001c0000000000000e00000b909525c6001c000000000000040000003040136c000800000000000004000022d004d15e00080000000000000e00000901004fde001c0000000000000e0000b903e1525c601c0000000000000400000304f00136c0080000000000000400022d0ff84d15e0080000000000000e000090116804fde01c0000000000000e000b903e001525c61c000000000000040000304f0000136c08000000000000040022d0ff8004d15e080000000000000e0009011680004fde1c0000000000000e00b903e00001525c7c00000000000004000304f000000136c800000000000004022d0ff800004d15e80000000000000e00901168000004fdfc0000000000000e0b903e0000001525dc0000000000000400304f0000000013680000000000000422d0ff80000004d1480000000000000e090116800000004fc40000000000000eb903e0000000015254000000000000040304f000000000013800000000000006ed0ff8000000004d100000000000000020116800000000041000000000000017c038000000000015b80000000000001c664600000000000168000000000000093fe333333333333540000000000000066649fffffffffff8500000000000000000333333333333354800000000000000000000000000000368000000000000000000000000000000300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U12 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000007fffffffffffffff99800000000000007ffffffffffffffffbc00000000000003ffffffffffffffeffe00000000000003f7fffffffffffffffe00000000000007ffffffffffffffbff800000000000007f8ccccdb3333363ff800000000000003f80000000000003ff800000000000003f80000000000003ffc00000000000007f00000000000003ffc0000000000000ef00000000000000cf80000000000000fe000000000000000f8000000000000078000000000000001fc00000000000007c000000000000001fc0000000000000fc000000000000000f80000000000000fe000000000000000f800000000000007e000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc000000000000078000000000000001fc0000000000000f0000000000000000f80000000000000f8000000000000000f80000000000000f8000000000000001fc0000000000000fe000000000000001fc00000000000007e000000000000000f800000000000007c000000000000000f80000000000000f8000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000000f80000000000000f0000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000000f80000000000000f0000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000000f80000000000000f0000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000001f80000000000000f0000000000000001fc0000000000000f0000000000000000fc000000000000078000000000000000f8000000000000078000000000000000780000000000000f000000000000000ffc0000000000000f000000000000000fdc00000000000007000000000000001ff800000000000001e00000000000001ff000000000000007f98000000000000ff00000000000001fbfc0cccccccccccff80000000000001fffddfffffffffffff80000000000000f7fffffffffffffffe000000000000006667bfffffffffffff0000000000000000033333333333337f8000000000000000000000000000007f8000000000000000000000000000000700000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C13 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000005bffffff3ffffffc99800000000000004acccccc33333331f24000000000000028000005a000016898e000000000000022800007e00001ff0fa000000000000072000003c00000f210000000000000007b2000018000007edd8000000000000028000005a000168b008000000000000024a80007e0001ff275c00000000000007f200003c0000f2241c0000000000000a8b20001800007ed10800000000000008c800005a00168b000800000000000004a4a8007e001ff2741c00000000000005bf20003c000f22401c0000000000000ee8b200180007ed10080000000000000fec80005a0168b0000800000000000005ea4a807e01ff27401c00000000000004dbf2003c00f224001c0000000000000f8e8b2018007ed100080000000000000e1ec8005a168b000008000000000000041ea4a87e1ff274001c000000000000040dbf203c0f2240001c0000000000000e18e8b21807ed1000080000000000000e01ec805b68b00000080000000000000401ea4affff2740001c0000000000000400dbf23cf22400001c0000000000000e018e8b387ed10000080000000000000e001ec8168b0000000800000000000004001ea488f27400001c00000000000004000dbf4ea24000001c0000000000000e0018e8c64d100000080000000000000e0001ecaf1000000008000000000000040001ea70a74000001c000000000000040000dbdaa46000001c0000000000000e00018e2891c00000080000000000000e00001e6941e00000080000000000000400001e8ac5e000001c0000000000000400000d9b25c600001c0000000000000e0000182aae6c0000080000000000000f9999998a245e00000800000000000008cccccd860fde00001c00000000000009fffffe87725c60001c00000000000005ffffffaf6136c0000800000000000004ccccce2d2515e000080000000000000f9999989104fde0001c0000000000000e00000b909525c6001c000000000000040000003040136c000800000000000004000022d004d15e00080000000000000e00000901004fde001c0000000000000e0000b903e1525c601c0000000000000400000304f00136c0080000000000000400022d0ff84d15e0080000000000000e000090116804fde01c0000000000000e000b903e001525c61c000000000000040000304f0000136c08000000000000040022d0ff8004d15e080000000000000e0009011680004fde1c0000000000000e00b903e00001525c7c00000000000004000304f000000136c800000000000004022d0ff800004d15e80000000000000e00901168000004fdfc0000000000000e0b903e0000001525dc0000000000000400304f0000000013680000000000000422d0ff80000004d1480000000000000e090116800000004fc40000000000000eb903e0000000015254000000000000040304f000000000013800000000000006ed0ff8000000004d100000000000000020116800000000041000000000000017c038000000000015b80000000000001c664600000000000168000000000000093fe330000000000540000000000000066649f800000000005000000000000000003334cccccccccd4800000000000000000003ffffffffff6800000000000000000000cccccccccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U13 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000007fffffffffffffff99800000000000007ffffffffffffffffbc00000000000003ffffffffffffffeffe00000000000003f7fffffffffffffffe00000000000007ffffffffffffffbff800000000000007f8ccccdb3333363ff800000000000003f80000000000003ff800000000000003f80000000000003ffc00000000000007f00000000000003ffc0000000000000ef00000000000000cf80000000000000fe000000000000000f8000000000000078000000000000001fc00000000000007c000000000000001fc0000000000000fc000000000000000f80000000000000fe000000000000000f800000000000007e000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc000000000000078000000000000001fc0000000000000f0000000000000000f80000000000000f8000000000000000f80000000000000f8000000000000001fc0000000000000fe000000000000001fc00000000000007e000000000000000f800000000000007c000000000000000f80000000000000f8000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000000f80000000000000f0000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000000f80000000000000f0000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000000f80000000000000f0000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000001f80000000000000f0000000000000001fc0000000000000f0000000000000000fc000000000000078000000000000000f8000000000000078000000000000000780000000000000f000000000000000ffc0000000000000f000000000000000fdc00000000000007000000000000001ff800000000000001e00000000000001ff000000000000007f98000000000000ff00000000000001fbfc0cccccccccccff80000000000001fffddfffffffffffff80000000000000f7fffffffffffffffe000000000000006667bfffffffffffff000000000000000003337fffffffffff800000000000000000007fffffffffff800000000000000000000cccccccccc700000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C14 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000005bffffff3ffffffc99800000000000004acccccc33333331f24000000000000028000005a000016898e000000000000022800007e00001ff0fa000000000000072000003c00000f210000000000000007b2000018000007edd8000000000000028000005a000168b008000000000000024a80007e0001ff275c00000000000007f200003c0000f2241c0000000000000a8b20001800007ed10800000000000008c800005a00168b000800000000000004a4a8007e001ff2741c00000000000005bf20003c000f22401c0000000000000ee8b200180007ed10080000000000000fec80005a0168b0000800000000000005ea4a807e01ff27401c00000000000004dbf2003c00f224001c0000000000000f8e8b2018007ed100080000000000000e1ec8005a168b000008000000000000041ea4a87e1ff274001c000000000000040dbf203c0f2240001c0000000000000e18e8b21807ed1000080000000000000e01ec805b68b00000080000000000000401ea4affff2740001c0000000000000400dbf23cf22400001c0000000000000e018e8b387ed10000080000000000000e001ec8168b0000000800000000000004001ea488f27400001c00000000000004000dbf4ea24000001c0000000000000e0018e8c64d100000080000000000000e0001ecaf1000000008000000000000040001ea70a74000001c000000000000040000dbdaa46000001c0000000000000e00018e2891c00000080000000000000e00001e6941e00000080000000000000400001e8ac5e000001c0000000000000400000d9b25c600001c0000000000000e0000182aae6c0000080000000000000f9999998a245e00000800000000000008cccccd860fde00001c00000000000009fffffe87725c60001c00000000000005ffffffaf6136c0000800000000000004ccccce2d2515e000080000000000000f9999989104fde0001c0000000000000e00000b909525c6001c000000000000040000003040136c000800000000000004000022d004d15e00080000000000000e00000901004fde001c0000000000000e0000b903e1525c601c0000000000000400000304f00136c0080000000000000400022d0ff84d15e0080000000000000e000090116804fde01c0000000000000e000b903e001525c61c000000000000040000304f0000136c08000000000000040022d0ff8004d15e080000000000000e0009011680004fde1c0000000000000e00b903e00001525c7c00000000000004000304f000000136c800000000000004022d0ff800004d15e80000000000000e00901168000004fdfc0000000000000e0b903e0000001525dc0000000000000400304f0000000013680000000000000422d0ff80000004d1480000000000000e090116800000004fc40000000000000eb903e0000000015254000000000000040304f0000000000138000000000000062d0ff8000000004d10000000000000089011680000000004100000000000001fd03e000000000015b800000000000020704f000000000001680000000000007cd0ff800000000005400000000000007199168000000000005000000000000027ff8ccccccccccccd4800000000000019993fffffffffffff680000000000000000cccccccccccccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U14 : Nat :=
  0x180000000000000000000000000000003cccccccf333333300000000000000007fffffffffffffff99800000000000007ffffffffffffffffbc00000000000003ffffffffffffffeffe00000000000003f7fffffffffffffffe00000000000007ffffffffffffffbff800000000000007f8ccccdb3333363ff800000000000003f80000000000003ff800000000000003f80000000000003ffc00000000000007f00000000000003ffc0000000000000ef00000000000000cf80000000000000fe000000000000000f8000000000000078000000000000001fc00000000000007c000000000000001fc0000000000000fc000000000000000f80000000000000fe000000000000000f800000000000007e000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc00000000000007c000000000000001fc0000000000000fe000000000000000f80000000000000fe000000000000000f800000000000007c000000000000001fc000000000000078000000000000001fc0000000000000f0000000000000000f80000000000000f8000000000000000f80000000000000f8000000000000001fc0000000000000fe000000000000001fc00000000000007e000000000000000f800000000000007c000000000000000f80000000000000f8000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000000f80000000000000f0000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000000f80000000000000f0000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000000f80000000000000f0000000000000001fc0000000000000f0000000000000001fc000000000000078000000000000000f8000000000000078000000000000001f80000000000000f0000000000000001fc0000000000000f0000000000000000fc000000000000078000000000000000f8000000000000078000000000000000780000000000000f000000000000000ffc0000000000000f000000000000000fdc00000000000007000000000000001ff800000000000001e00000000000001ff00000000000000ff98000000000000ff00000000000001fffc6cccccccccccff80000000000003fffdffffffffffffff80000000000007fffffffffffffffffe00000000000007fff7ffffffffffffff00000000000003ffffffffffffffffff80000000000001999fffffffffffffff80000000000000000cccccccccccccc700000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-! The word of double lap 0, written out in pieces. -/

def W0 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L]

def W1 : List Bool :=
  [R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L]

def W2 : List Bool :=
  [L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R,
   R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L,
   L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R,
   R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R]

def W3 : List Bool :=
  [L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L]

def W4 : List Bool :=
  [L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L,
   L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L,
   L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R]

def W5 : List Bool :=
  [R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R]

def W6 : List Bool :=
  [L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L,
   R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L,
   L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L,
   L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L,
   L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L,
   L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L,
   L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L,
   L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L]

def W7 : List Bool :=
  [L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R,
   L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L,
   R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R]

def W8 : List Bool :=
  [R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L,
   R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R]

def W9 : List Bool :=
  [L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R,
   L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L]

def W10 : List Bool :=
  [L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L,
   L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R]

def W11 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L]

def W12 : List Bool :=
  [R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L]

def W13 : List Bool :=
  [R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R,
   R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L]

def W14 : List Bool :=
  [R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R]

def LW : List Bool :=
  W0 ++ (W1 ++ (W2 ++ (W3 ++ (W4 ++ (W5 ++ (W6 ++ (W7 ++ (W8 ++ (W9 ++ (W10 ++ (W11 ++ (W12 ++ (W13 ++ (W14))))))))))))))

theorem hop0 : sim 2340 B0 7612 0 (isAt B1 6326 2) = true := by decide +kernel
theorem hop1 : sim 2340 B1 6326 2 (isAt B2 6346 2) = true := by decide +kernel
theorem hop2 : sim 2340 B2 6346 2 (isAt B3 5808 2) = true := by decide +kernel
theorem hop3 : sim 2340 B3 5808 2 (isAt B4 10956 2) = true := by decide +kernel
theorem hop4 : sim 2340 B4 10956 2 (isAt B5 6054 2) = true := by decide +kernel
theorem hop5 : sim 2340 B5 6054 2 (isAt B6 4808 2) = true := by decide +kernel
theorem hop6 : sim 2340 B6 4808 2 (isAt B7 7646 2) = true := by decide +kernel
theorem hop7 : sim 2333 B7 7646 2 (isAt B8 8417 1) = true := by decide +kernel
theorem LW_eq : LW = lapW 0 := by decide +kernel

theorem leg0 : simW W0 B8 8417 1 0 (isAtV C1 12501 3 U1) = true := by decide +kernel
theorem leg1 : simW W1 C1 12501 3 U1 (isAtV C2 12205 1 U2) = true := by decide +kernel
theorem leg2 : simW W2 C2 12205 1 U2 (isAtV C3 10141 3 U3) = true := by decide +kernel
theorem leg3 : simW W3 C3 10141 3 U3 (isAtV C4 5021 3 U4) = true := by decide +kernel
theorem leg4 : simW W4 C4 5021 3 U4 (isAtV C5 3765 3 U5) = true := by decide +kernel
theorem leg5 : simW W5 C5 3765 3 U5 (isAtV C6 4065 1 U6) = true := by decide +kernel
theorem leg6 : simW W6 C6 4065 1 U6 (isAtV C7 8417 1 U7) = true := by decide +kernel
theorem leg7 : simW W7 C7 8417 1 U7 (isAtV C8 12257 3 U8) = true := by decide +kernel
theorem leg8 : simW W8 C8 12257 3 U8 (isAtV C9 12737 3 U9) = true := by decide +kernel
theorem leg9 : simW W9 C9 12737 3 U9 (isAtV C10 12445 1 U10) = true := by decide +kernel
theorem leg10 : simW W10 C10 12445 1 U10 (isAtV C11 7579 3 U11) = true := by decide +kernel
theorem leg11 : simW W11 C11 7579 3 U11 (isAtV C12 3491 1 U12) = true := by decide +kernel
theorem leg12 : simW W12 C12 3491 1 U12 (isAtV C13 3531 1 U13) = true := by decide +kernel
theorem leg13 : simW W13 C13 3531 1 U13 (isAtV C14 4065 3 U14) = true := by decide +kernel
theorem leg14 : simW W14 C14 4065 3 U14 (isAtV E1 8421 1 Vis) = true := by decide +kernel

/-- double lap 0 follows the predicted word -/
theorem lap0 : Leg LW B8 8417 1 0 E1 8421 1 Vis :=
  ((Leg.of_sim leg0).trans ((Leg.of_sim leg1).trans ((Leg.of_sim leg2).trans ((Leg.of_sim leg3).trans ((Leg.of_sim leg4).trans ((Leg.of_sim leg5).trans ((Leg.of_sim leg6).trans ((Leg.of_sim leg7).trans ((Leg.of_sim leg8).trans ((Leg.of_sim leg9).trans ((Leg.of_sim leg10).trans ((Leg.of_sim leg11).trans ((Leg.of_sim leg12).trans ((Leg.of_sim leg13).trans (Leg.of_sim leg14)))))))))))))))

def chkRow (S0 S1 v : Nat) (i : Nat) : Bool :=
  (List.range 136).all fun j =>
    (bd S1 ((i : Int) - 68) ((j : Int) - 68) == bd S0 (fx ((i : Int) - 68)) (fy ((j : Int) - 68)))
      || orb v 40 ((i : Int) - 68) ((j : Int) - 68)

theorem rows0 : (List.range 17).all (fun i => chkRow B8 E1 Vis (0 + i)) = true := by decide +kernel
theorem rows1 : (List.range 17).all (fun i => chkRow B8 E1 Vis (17 + i)) = true := by decide +kernel
theorem rows2 : (List.range 17).all (fun i => chkRow B8 E1 Vis (34 + i)) = true := by decide +kernel
theorem rows3 : (List.range 17).all (fun i => chkRow B8 E1 Vis (51 + i)) = true := by decide +kernel
theorem rows4 : (List.range 17).all (fun i => chkRow B8 E1 Vis (68 + i)) = true := by decide +kernel
theorem rows5 : (List.range 17).all (fun i => chkRow B8 E1 Vis (85 + i)) = true := by decide +kernel
theorem rows6 : (List.range 17).all (fun i => chkRow B8 E1 Vis (102 + i)) = true := by decide +kernel
theorem rows7 : (List.range 17).all (fun i => chkRow B8 E1 Vis (119 + i)) = true := by decide +kernel

theorem chk_all : chkD B8 E1 Vis = true := by
  rw [chkD, List.all_eq_true]
  intro i hi
  have hi := List.mem_range.1 hi
  have key : ∀ k, (List.range 17).all (fun i => chkRow B8 E1 Vis (17 * k + i)) = true → 17 * k ≤ i → i < 17 * k + 17 →
      chkRow B8 E1 Vis i = true := by
    intro k h h1 h2
    have := List.all_eq_true.1 h (i - 17 * k) (List.mem_range.2 (by omega))
    rwa [show 17 * k + (i - 17 * k) = i by omega] at this
  have : i / 17 < 8 := by omega
  rcases (by omega : i / 17 = 0 ∨ i / 17 = 1 ∨ i / 17 = 2 ∨ i / 17 = 3 ∨ i / 17 = 4 ∨ i / 17 = 5 ∨ i / 17 = 6 ∨ i / 17 = 7)
    with h | h | h | h | h | h | h | h
  · exact key 0 rows0 (by omega) (by omega)
  · exact key 1 rows1 (by omega) (by omega)
  · exact key 2 rows2 (by omega) (by omega)
  · exact key 3 rows3 (by omega) (by omega)
  · exact key 4 rows4 (by omega) (by omega)
  · exact key 5 rows5 (by omega) (by omega)
  · exact key 6 rows6 (by omega) (by omega)
  · exact key 7 rows7 (by omega) (by omega)

theorem hop {n N p d N' p' d' s} (h : Rel N p d s) (hk : sim n N p d (isAt N' p' d') = true) :
    Rel N' p' d' (run n s) := by
  obtain ⟨N₁, p₁, d₁, hr, h1⟩ := sim_spec _ _ h hk
  simp only [isAt, Bool.and_eq_true] at h1
  rw [← Nat.eq_of_beq_eq_true h1.1, ← Nat.eq_of_beq_eq_true h1.2.1, ← Nat.eq_of_beq_eq_true h1.2.2]
  exact hr

theorem pack_cells : pack cells = B0 := by decide +kernel

theorem inv0 : Inv 0 := by
  have h0 : Rel B0 7612 0 start :=
    ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells (by decide +kernel) a c,
      by decide, by decide, by decide, by decide, by decide⟩
  have h1 := hop h0 hop0
  have h2 := hop h1 hop1
  have h3 := hop h2 hop2
  have h4 := hop h3 hop3
  have h5 := hop h4 hop4
  have h6 := hop h5 hop5
  have h7 := hop h6 hop6
  have h8 := hop h7 hop7
  simp only [← run_add] at h8
  have hS : Rel B8 8417 1 (Z 0) := h8
  have hp : Pos 0 := ⟨by rw [hS.x]; decide, by rw [hS.y]; decide, by rw [hS.dx]; decide, by rw [hS.dy]; decide⟩
  obtain ⟨hf, hS', _, hv⟩ := lap0 _ hS
  rw [LW_eq] at hf hS' hv
  refine ⟨hp, hf, ?_⟩
  rintro a c ⟨k, hT⟩
  rw [Z_succ, hS'.b, hS.b]
  rcases chkD_spec chk_all a c with h1 | h1
  · exact h1
  · exfalso
    rw [T_iter, show 0 + 1 + k = k + 1 by omega] at hT
    have := hv (itx (k + 1) a) (ity (k + 1) c) (by rw [evZ 0 hp]; exact hT)
    rw [h1 k] at this; cases this

theorem inv : ∀ m, Inv m
  | 0 => inv0
  | m + 1 => (inv m).succ

/-! ## Consequences -/

theorem foll_get (w : List Bool) : ∀ s, foll w s → ∀ i (h : i < w.length),
    (run i s).black (run i s).x (run i s).y = w[i] := by
  induction w with
  | nil => intro s _ i h; cases h
  | cons b w ih =>
    intro s h i hi
    cases i with
    | zero => exact h.1
    | succ i => exact ih _ h.2 i (by simpa using hi)

theorem turn_lap (m i : Nat) (h : i < (lapW m).length) : turn (tm m + i) = (lapW m)[i] := by
  have := foll_get _ _ (inv m).fol i h
  simp only [Z, ← run_add] at this
  exact this

theorem V_length : V.length = 32 := by decide

theorem reps_length : ∀ n, (reps n).length = 32 * n
  | 0 => rfl
  | n + 1 => by rw [reps, List.length_append, reps_length n, V_length]; omega

theorem reps_get (n : Nat) (rest : List Bool) : ∀ q r, q < n → r < 32 →
    (reps n ++ rest)[32 * q + r]? = V[r]? := by
  induction n with
  | zero => intro q r h; cases h
  | succ n ih =>
    intro q r hq hr
    rw [reps, List.append_assoc]
    cases q with
    | zero => rw [List.getElem?_append_left (by rw [V_length]; omega)]; congr 1; omega
    | succ q =>
      rw [List.getElem?_append_right (by rw [V_length]; omega), V_length,
        show 32 * (q + 1) + r - 32 = 32 * q + r by omega]
      exact ih q r (by omega) hr

theorem lapW_head (m : Nat) : ∃ rest, lapW m = reps (5 + m) ++ (w0 ++ rest) := by
  refine ⟨(segs.tail).flatMap (segW m), ?_⟩
  rw [← List.append_assoc]; rfl

theorem tm_ge : ∀ m, m ≤ tm m
  | 0 => Nat.zero_le _
  | m + 1 => by
    have := tm_ge m
    obtain ⟨rest, h⟩ := lapW_head m
    have hl : (lapW m).length ≥ 32 * (5 + m) := by rw [h, List.length_append, reps_length]; omega
    rw [tm]; omega

/-- For no period `P > 0` does the sequence of turns ever become periodic. -/
theorem never_periodic (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn (t + P) = turn t := by
  rintro ⟨N, h⟩
  have h32 : ∀ q t, N ≤ t → turn (t + q * P) = turn t := by
    intro q
    induction q with
    | zero => intro t _; simp
    | succ q ih => intro t ht; rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih t ht]
  obtain ⟨rest, hw⟩ := lapW_head (N + P)
  have hm := tm_ge (N + P)
  have hlen : (lapW (N + P)).length = 32 * (5 + (N + P)) + (w0.length + rest.length) := by
    rw [hw, List.length_append, reps_length, List.length_append]
  have hw0 : 32 < w0.length := by decide +kernel
  have h1 := turn_lap (N + P) (32 * (5 + N) + 6) (by omega)
  have h2 := turn_lap (N + P) (32 * (5 + (N + P)) + 6) (by omega)
  have e1 : some (lapW (N + P))[32 * (5 + N) + 6]? = some V[6]? := by
    rw [hw, reps_get _ _ _ _ (by omega) (by decide)]
  have e2 : (lapW (N + P))[32 * (5 + (N + P)) + 6]? = w0[6]? := by
    rw [hw, List.getElem?_append_right (by rw [reps_length]; omega), reps_length,
      show 32 * (5 + (N + P)) + 6 - 32 * (5 + (N + P)) = 6 by omega,
      List.getElem?_append_left (by decide +kernel)]
  have h3 := h32 32 (tm (N + P) + (32 * (5 + N) + 6)) (by omega)
  rw [show tm (N + P) + (32 * (5 + N) + 6) + 32 * P = tm (N + P) + (32 * (5 + (N + P)) + 6) by omega,
    h1, h2] at h3
  have e1 := Option.some.inj e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e2
  rw [h3] at e2
  have : V[6]? = w0[6]? := e1.symm.trans e2
  exact absurd this (by decide +kernel)

/-- The highway is the case `P = 104`: the ant never settles into it. -/
theorem no_highway : ¬ ∃ N, ∀ t, N ≤ t → turn (t + 104) = turn t := never_periodic 104 (by decide)

theorem cells_count : cells.length = 19 ∧ cells.Nodup := by decide +kernel


/-! ## The growth constant -/

/-- the seed in its own coordinates: the ant at the origin facing north -/
def board : List (Int × Int) :=
  [(-1, 2), (0, 6), (1, -2), (1, 1), (1, 5), (1, 7), (2, -5), (4, 10), (5, 6), (5, 13),
   (6, -2), (6, 13), (7, 0), (7, 12), (8, 0), (8, 11), (9, 1), (10, 2), (10, 3)]

theorem start_eq : start = moveS (-4) (-5) (startOf board) := by
  apply State.ext'
  · intro a c
    have h1 : cells = board.map fun p => (p.1 + (-4), p.2 + (-5)) := by decide +kernel
    have h2 := contains_map (f := fun p => (p.1 + (-4), p.2 + (-5)))
      (by intro p q h; simp only [Prod.mk.injEq] at h; ext <;> omega) (a - (-4), c - (-5)) board
    simp only [Int.neg_neg, Int.sub_add_cancel] at h2
    show cells.contains (a, c) = board.contains (a - (-4), c - (-5))
    rw [h1]; exact h2
  all_goals decide

theorem board_black : HasBlack 19 (startOf board) := hasBlack_startOf (l := board) (by decide +kernel)

def S : List (Nat × List Bool) := segs.map fun g => (g.a, g.w)

theorem reps_rep : ∀ n, reps n = rep n
  | 0 => rfl
  | n + 1 => by rw [reps, rep, reps_rep n]; rfl

theorem lapW_lapS (m : Nat) : lapW m = lapS S m := by
  unfold lapW lapS S
  rw [List.flatMap_map]
  congr 1; funext g
  rw [segW, reps_rep]

/-- `lim B(t)/√t = 248/16` -/
theorem growth : GrowsLike 248 (startOf board) := by

  apply GrowsLike.move (-4) (-5)
  rw [← start_eq]
  refine growsLike_of_segs (k0 := 19) (by rw [start_eq]; exact hasBlack_moveS' _ _ (board_black)) S rfl tm
    (fun m => by rw [← lapW_lapS]; rfl) (fun m i h => ?_) 248 (by decide +kernel)
  have h' : i < (lapW m).length := by rw [lapW_lapS]; exact h
  have := turn_lap m i h'
  simp only [lapW_lapS] at this
  exact this

end Langton.S19b
