import LangtonAnt.Basic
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
namespace Langton.M649

/-- The 109 initially black squares, as (x, y); x grows to the east, y to the north. -/
def cells : List (Int × Int) :=
  [(-14, 4), (-14, 5), (-13, 4), (-13, 6), (-13, 7), (-13, 8), (-12, 2), (-12, 3), (-12, 5), (-12, 7),
   (-12, 8), (-12, 9), (-11, -1), (-11, 0), (-11, 1), (-11, 3), (-11, 4), (-11, 8), (-11, 10), (-10, -2),
   (-10, 0), (-10, 1), (-10, 2), (-10, 3), (-10, 5), (-10, 6), (-10, 10), (-9, -1), (-9, 0), (-9, 2),
   (-9, 6), (-9, 8), (-9, 9), (-8, -4), (-8, 3), (-8, 5), (-8, 9), (-7, -4), (-7, 1), (-7, 4),
   (-7, 10), (-6, -4), (-6, 0), (-6, 2), (-6, 4), (-6, 5), (-6, 10), (-5, -7), (-5, -5), (-5, -2),
   (-5, -1), (-5, 4), (-5, 5), (-5, 9), (-5, 10), (-4, -2), (-4, -1), (-4, 1), (-4, 3), (-4, 4),
   (-4, 5), (-4, 7), (-4, 11), (-3, -5), (-3, -4), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-3, 3),
   (-3, 5), (-3, 8), (-3, 9), (-3, 10), (-3, 11), (-3, 12), (-2, -7), (-2, -4), (-2, -3), (-2, 0),
   (-2, 3), (-2, 5), (-2, 6), (-2, 10), (-2, 11), (-2, 12), (-1, -6), (-1, -5), (-1, -2), (-1, -1),
   (-1, 2), (-1, 4), (-1, 5), (-1, 6), (-1, 7), (-1, 8), (-1, 11), (0, -2), (0, 3), (0, 5),
   (0, 6), (0, 9), (0, 10), (1, 2), (4, -3), (5, -5), (6, -4), (7, -3), (7, -2)]

/-- The ant starts at (-13, 5) facing north. -/
def start : State := { black := fun a c => cells.contains (a, c), x := -13, y := 5, dx := 0, dy := 1 }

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
   R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R,
   R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L,
   R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w1 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R]

def w2 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, L, R, R, R, R, L, L, R, L, R]

def w3 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R,
   L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R,
   L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w4 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R]

def w5 : List Bool :=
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

def w6 : List Bool :=
  [R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R]

def w7 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R]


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
  [⟨5, w0, 34, 1, 1, 0, 4, 0⟩,
   ⟨7, [], 25, 35, 0, 1, 4, 4⟩,
   ⟨5, w0, -3, 35, 0, 1, 0, 4⟩,
   ⟨7, [], -37, 26, -1, 0, -4, 4⟩,
   ⟨4, w1, -37, -2, -1, 0, -4, 0⟩,
   ⟨5, w2, -28, -36, 0, -1, -4, -4⟩,
   ⟨5, w3, -2, -36, 0, -1, 0, -4⟩,
   ⟨5, w2, 36, -27, 1, 0, 4, -4⟩,
   ⟨5, w4, 36, -1, 1, 0, 4, 0⟩,
   ⟨8, [], 27, 37, 0, 1, 4, 4⟩,
   ⟨4, w4, -5, 37, 0, 1, 0, 4⟩,
   ⟨8, [], -39, 28, -1, 0, -4, 4⟩,
   ⟨3, w5, -39, -4, -1, 0, -4, 0⟩,
   ⟨6, w6, -30, -38, 0, -1, -4, -4⟩,
   ⟨6, w7, 0, -38, 0, -1, 0, -4⟩,
   ⟨6, w6, 38, -29, 1, 0, 4, -4⟩]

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

def fx : Int → Int := fo (-16) 11
def fy : Int → Int := fo (-13) 12

def segOK (g : Seg) : Bool :=
  g.evW.all (fun e => okc (-16) 11 e.1 (g.sx + g.ux) && okc (-13) 12 e.2.1 (g.sy + g.uy))
  && ((g.uy == 0 && g.evV.all fun e => okr (-16) 11 e.1 g.sx g.ux g.a && okc (-13) 12 e.2.1 g.sy)
    || (g.ux == 0 && g.evV.all fun e => okc (-16) 11 e.1 g.sx && okr (-13) 12 e.2.1 g.sy g.uy g.a))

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
      cases hs : side (-16) 11 g.sx g.ux a
      · right
        exact ⟨fun j hj e he => and_congr ((okr_false (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_false (by decide) (hv e he).1 m a hs).2 h'.1⟩
      · left
        exact ⟨fun j hj e he => and_congr ((okr_true (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_true (by decide) (hv e he).1 m a hs).2 h'.1⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side (-13) 12 g.sy g.uy c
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

theorem segs_chain : chain segs 34 1 1 0 4 0 (38, 1, 1, 0, 4, 0) = true := by decide +kernel

theorem partner (m : Nat) (a c : Int) : T (m + 1) a c = T m (fx a) (fy c) := by
  unfold T
  rw [vl_flatMap, vl_flatMap]
  exact flatMap_congr' _ _ _ fun g hg => seg_partner g (List.all_eq_true.1 segs_ok g hg) m a c

/-! ## The induction over double laps -/

def tm : Nat → Nat
  | 0 => 19885
  | m + 1 => tm m + (lapW m).length

def Z (m : Nat) : State := run (tm m) start

theorem run_add (n k : Nat) : ∀ s, run (n + k) s = run k (run n s) := by
  induction n with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ n ih => intro s; rw [Nat.succ_add]; exact ih _

theorem Z_succ (m) : Z (m + 1) = run (lapW m).length (Z m) := run_add _ _ _

def Pos (m : Nat) : Prop := (Z m).x = 34 + m * 4 ∧ (Z m).y = 1 + m * 0 ∧ (Z m).dx = 1 ∧ (Z m).dy = 0

structure Inv (m : Nat) : Prop where
  pos : Pos m
  fol : foll (lapW m) (Z m)
  col : ∀ a c, (∃ k, T (m + 1 + k) a c ≠ []) → (Z (m + 1)).black a c = (Z m).black (fx a) (fy c)

theorem evZ (m) (h : Pos m) : evS (lapW m) (Z m) = segs.flatMap (segE m) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [evS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ segs _ _ _ _ _ _ segs_chain).1

theorem finZ (m) (h : Pos m) : finS (lapW m) (Z m) = (38 + (m : Int) * 4, 1 + (m : Int) * 0, 1, 0) := by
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
  0x60000000000000000000000000000000f00000000000000000000000000000016e60000000000000000000000000000129900000000000000000000000000000a0b8000000000000000000000000000090180000000000000000000000000001c0c80000000000000000000000000001fd5400000000000000000000000000009e2c000000000000000000000000000171700000000000000000000000000002a4d000000000000000000000000000003260000000000000000000000000000064e00000000000000000000000000000b8a00000000000000000000000000081984000000000000000000000000000904000000000000000000000000000004067000000000000000000000000000020a8000000000000000000000000000000800000000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B1 : Nat :=
  0xc0000000000000000000000000000001e6600000000000000000000000000002dc933000000000000000000000000002563fc80000000000000000000000000143131c0000000000000000000000000114f67c0000000000000000000000000390580800000000000000000000000003d993b40000000000000000000000000140521c000000000000000000000000012408b800000000000000000000000003f8ec3800000000000000000000000005430c5000000000000000000000000007614080000000000000000000000000024c8f200000000000000000000000000b0bec70000000000000000000000000151e0e7000000000000000000000000012d1e6200000000000000000000000000a2880200000000000000000000000000d7647700000000000000000000000000f3a02d000000000000000000000000005e9be8000000000000000000000000002c8b4a0000000000000000000000000007c629000000000000000000000000000c9e6d000000000000000000000000000067860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B2 : Nat :=
  0x3000000000000000000000000000000061998000000000000000000000000000b7ffe800000000000000000000000000959996000000000000000000000000005000bd330000000000000000000000001500fffc800000000000000000000000b4007931c00000000000000000000000ed403f67c00000000000000000000000410b4580800000000000000000000000459ff93b000000000000000000000000e40791210000000000000000000000015257f68b8000000000000000000000011f90581b800000000000000000000000945993b1000000000000000000000000b6405201000000000000000000000001dd240883800000000000000000000001fd83ec06800000000000000000000000bd568c440000000000000000000000009b82c089000000000000000000000001f0318f18800000000000000000000001f2e3fc0a8000000000000000000000011ae41e070000000000000000000000013da3e602000000000000000000000000be1881e20000000000000000000000009c364647000000000000000000000001f0da0027000000000000000000000001d169bda20000000000000000000000008488b482000000000000000000000000dc9f0eb700000000000000000000000101a79e2d000000000000000000000003e6ffffa80000000000000000000000038c8b6d0a0000000000000000000000013fc661a9000000000000000000000000cc9fe7ed000000000000000000000000006679860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B3 : Nat :=
  0x3000000000000000000000000000000061998000000000000000000000000000b7ffc0000000000000000000000000009599a66600000000000000000000000050003fc933000000000000000000000015006663fc8000000000000000000000b400003131c000000000000000000000ed40000f67c00000000000000000000041000b4580800000000000000000000045900ff93b0000000000000000000000e4000791210000000000000000000001525403f68b80000000000000000000011f90b4580380000000000000000000009459ff93a10000000000000000000000b6407912010000000000000000000001dd257f68838000000000000000000001fdf90581838000000000000000000000bd45993b0100000000000000000000009b640520310000000000000000000001f1d24088638000000000000000000001c3d83ec0f3800000000000000000000083d568c4f1000000000000000000000081b82c08e10000000000000000000001c30318f1b38000000000000000000001f32e3fc0a6800000000000000000000119ae41e06400000000000000000000013fda3e60290000000000000000000000bfe1881e18800000000000000000000099c364640a8000000000000000000001f30da002070000000000000000000001c1169bda02000000000000000000000080488b49e2000000000000000000000085c9f0ea470000000000000000000001c01a79e0270000000000000000000001d16ffff9a200000000000000000000008488b6d0820000000000000000000000dc9f00c2b7000000000000000000000101a781e02d0000000000000000000003e6ffc3f0a800000000000000000000038c8b42d00a00000000000000000000013fc66619a90000000000000000000000cc9ffe7fed000000000000000000000000666799860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B4 : Nat :=
  0xc0000000000000000000000000000001e6666666600000000000000000000002dffffffc933000000000000000000002566666663fc80000000000000000000140000003131c0000000000000000000114000000f67c00000000000000000003900000b4580800000000000000000003d90000ff93b000000000000000000001400000791210000000000000000000012540003f68b800000000000000000003f9000b4580380000000000000000000545900ff93a100000000000000000000464000791201000000000000000000002525403f68838000000000000000000009f90b4580038000000000000000000059459ff93a01000000000000000000007364079120010000000000000000000021d257f688038000000000000000000023df905818038000000000000000000073d45993b0010000000000000000000071b64052030100000000000000000000231d2408860380000000000000000000203d83ec0f0380000000000000000000703d568c4f0100000000000000000000701b82c08e31000000000000000000002030318f1b63800000000000000000002332e3fc0af380000000000000000000399ae41e06f1000000000000000000000bfda3e602e10000000000000000000043fe1881e1b380000000000000000000719c364640a6800000000000000000002330da00206400000000000000000000201169bda02900000000000000000000700488b49e1880000000000000000000705c9f0ea40a800000000000000000002001a79e0207000000000000000000002116ffff9a020000000000000000000070488b6d09e20000000000000000000075c9f00c2a4700000000000000000000201a781e002700000000000000000000316ffc3f09a2000000000000000000004488b42d008200000000000000000000fe9f000c02b700000000000000000000f3a7801e002d0000000000000000000076ffc03f00a8000000000000000000004c8b402d000a000000000000000000007fc6666199a9000000000000000000000c9fffe7ffed000000000000000000000066667999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B5 : Nat :=
  0xc0000000000000000000000000000001e6666666666000000000000000000002dffffffffc900000000000000000000256666666663e00000000000000000001400000000314c00000000000000000011400000000efa000000000000000000390000000b44ef0000000000000000003d9000000ff81d000000000000000000140000000790800000000000000000001254000003f6ec0000000000000000003f900000b4580400000000000000000054590000ff93ae0000000000000000004640000079120e000000000000000000252540003f688400000000000000000009f9000b4580040000000000000000005945900ff93a0e0000000000000000007364000791200e00000000000000000021d25403f6880400000000000000000023df90b458000400000000000000000073d459ff93a00e00000000000000000071b6407912000e000000000000000000231d257f688004000000000000000000203df905818004000000000000000000703d45993b000e000000000000000000701b640520300e0000000000000000002031d2408860040000000000000000002003d83ec0f0040000000000000000007003d568c4f00e0000000000000000007001b82c08e30e00000000000000000020030318f1b60400000000000000000023332e3fc0af040000000000000000003999ae41e06f0e0000000000000000000bffda3e602e3e00000000000000000043ffe1881e1b640000000000000000007199c364640af400000000000000000023330da00206fe0000000000000000002001169bda02ee0000000000000000007000488b49e1b40000000000000000007005c9f0ea40a400000000000000000020001a79e0206200000000000000000020116ffff9a02a000000000000000000700488b6d09e1c000000000000000000705c9f00c2a4080000000000000000002001a781e002080000000000000000002116ffc3f09a1c00000000000000000070488b42d009fc00000000000000000075c9f000c02a48000000000000000000201a7801e00028000000000000000000376ffc03f009bc0000000000000000000108b402d0009c000000000000000000be1c0000000288000000000000000000e323000180002800000000000000000049f199992666a40000000000000000003324ffff3fffb4000000000000000000001999986666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B6 : Nat :=
  0x3000000000000000000000000000000061999999999980000000000000000000b7fffffffffe4cc00000000000000000959999999998f92000000000000000005000000000b44c7000000000000000001500000000ff87d00000000000000000b4000000007908000000000000000000ed400000003f6ec00000000000000000410000000b4580400000000000000000459000000ff93ae00000000000000000e4000000079120e000000000000000015254000003f6884000000000000000011f900000b4580040000000000000000094590000ff93a0e00000000000000000b6400000791200e00000000000000001dd2540003f6880400000000000000001fdf9000b458000400000000000000000bd45900ff93a00e000000000000000009b640007912000e00000000000000001f1d25403f68800400000000000000001c3df90b458000040000000000000000083d459ff93a000e0000000000000000081b64079120000e00000000000000001c31d257f688000400000000000000001c03df905818000400000000000000000803d45993b0000e00000000000000000801b6405203000e00000000000000001c031d240886000400000000000000001c003d83ec0f0004000000000000000008003d568c4f000e000000000000000008001b82c08e300e00000000000000001c0030318f1b600400000000000000001f3332e3fc0af004000000000000000011999ae41e06f00e000000000000000013fffda3e602e30e00000000000000000bfffe1881e1b604000000000000000009999c364640af0400000000000000001f3330da00206f0e00000000000000001c001169bda02e3e000000000000000008000488b49e1b64000000000000000008005c9f0ea40af400000000000000001c0001a79e0206fe00000000000000001c0116ffff9a02ee00000000000000000800488b6d09e1b400000000000000000805c9f00c2a40a400000000000000001c001a781e00206200000000000000001c116ffc3f09a02a0000000000000000080488b42d009e1c0000000000000000085c9f000c02a40800000000000000001c01a7801e00020800000000000000001d16ffc03f009a1c000000000000000008488b402d0009fc00000000000000000dc9f0000c002a480000000000000000101a78001e0000e800000000000000003e6ffc003f0009bc000000000000000038c8b4002d00009c000000000000000013fc666661999ae800000000000000000cc9ffffe7fffec8000000000000000000066666799999d0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B7 : Nat :=
  0xc0000000000000000000000000000001e6666666666660000000000000000002dffffffffffc933000000000000000025666666666663fc80000000000000001400000000003131c0000000000000001140000000000f67c00000000000000039000000000b458080000000000000003d900000000ff93b000000000000000014000000000791210000000000000000125400000003f68b80000000000000003f90000000b4580380000000000000005459000000ff93a100000000000000004640000000791201000000000000000025254000003f6883800000000000000009f900000b4580038000000000000000594590000ff93a0100000000000000007364000007912001000000000000000021d2540003f68803800000000000000023df9000b4580003800000000000000073d45900ff93a001000000000000000071b64000791200010000000000000000231d25403f6880038000000000000000203df90b458000038000000000000000703d459ff93a00010000000000000000701b64079120000100000000000000002031d257f688000380000000000000002003df905818000380000000000000007003d45993b0000100000000000000007001b64052030001000000000000000020031d2408860003800000000000000020003d83ec0f0003800000000000000070003d568c4f0001000000000000000070001b82c08e30010000000000000000200030318f1b60038000000000000000233332e3fc0af003800000000000000039999ae41e06f00100000000000000000bfffda3e602e301000000000000000043fffe1881e1b603800000000000000071999c364640af038000000000000000233330da00206f01000000000000000020001169bda02e31000000000000000070000488b49e1b63800000000000000070005c9f0ea40af38000000000000000200001a79e0206f10000000000000000200116ffff9a02e100000000000000007000488b6d09e1b380000000000000007005c9f00c2a40a6800000000000000020001a781e002064000000000000000020116ffc3f09a0290000000000000000700488b42d009e188000000000000000705c9f000c02a40a80000000000000002001a7801e00020700000000000000002116ffc03f009a02000000000000000070488b402d0009e2000000000000000075c9f0000c002a470000000000000000201a78001e0000270000000000000000316ffc003f0009a200000000000000004788b4002d0000820000000000000000fd9f00000c0002b70000000000000000f12780001e00002d00000000000000005f7fc0003f0000a80000000000000000328b40002d00000a000000000000000007c66666619999a90000000000000000009fffffe7ffffed000000000000000000666666799999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B8 : Nat :=
  0x3000000000000000000000000000000061999999999999800000000000000000b7fffffffffffe4cc00000000000000095999999999998f92000000000000000500000000000b44c7000000000000000150000000000ff87d000000000000000b4000000000079080000000000000000ed40000000003f6ec00000000000000041000000000b4580400000000000000045900000000ff93ae000000000000000e400000000079120e000000000000001525400000003f68840000000000000011f90000000b4580040000000000000009459000000ff93a0e000000000000000b640000000791200e000000000000001dd254000003f68804000000000000001fdf900000b4580004000000000000000bd4590000ff93a00e0000000000000009b64000007912000e000000000000001f1d2540003f688004000000000000001c3df9000b4580000400000000000000083d45900ff93a000e00000000000000081b6400079120000e000000000000001c31d25403f6880004000000000000001c03df90b458000004000000000000000803d459ff93a0000e000000000000000801b640791200000e000000000000001c031d257f68800004000000000000001c003df905818000040000000000000008003d45993b00000e0000000000000008001b64052030000e000000000000001c0031d24088600004000000000000001c0003d83ec0f0000400000000000000280003d568c4f0000e00000000000000100001b82c08e3000e000000000000002000030318f1b60004000000000000002333332e3fc0af000400000000000000399999ae41e06f000e000000000000000bffffda3e602e300e0000000000000043ffffe1881e1b600400000000000000719999c364640af004000000000000002333330da00206f00e00000000000000200001169bda02e30e00000000000000700000488b49e1b60400000000000000700005c9f0ea40af04000000000000002000001a79e0206f0e000000000000002000116ffff9a02e3e0000000000000070000488b6d09e1b640000000000000070005c9f00c2a40af400000000000000200001a781e00206fe00000000000000200116ffc3f09a02ee000000000000007000488b42d009e1b4000000000000007005c9f000c02a40a40000000000000020001a7801e00020620000000000000020116ffc03f009a02a00000000000000700488b402d0009e1c00000000000000705c9f0000c002a408000000000000002001a78001e0000208000000000000002116ffc003f0009a1c0000000000000070488b4002d00009fc0000000000000075c9f00000c0002a4800000000000000201a780001e000002800000000000000376ffc0003f00009bc000000000000000108b40002d000009c00000000000000be1c0000000000028800000000000000e323000001800000280000000000000049f1999999266666a4000000000000003324ffffff3fffffb4000000000000000019999998666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def E1 : Nat :=
  0x3000000000000000000000000000000061999999999999998000000000000000b7fffffffffffffe4cc00000000000009599999999999998f92000000000000050000000000000b44c7000000000000015000000000000ff87d0000000000000b4000000000000790800000000000000ed4000000000003f6ec00000000000004100000000000b4580400000000000004590000000000ff93ae0000000000000e40000000000079120e000000000000152540000000003f688400000000000011f9000000000b4580040000000000000945900000000ff93a0e0000000000000b64000000000791200e0000000000001dd25400000003f688040000000000001fdf90000000b45800040000000000000bd459000000ff93a00e00000000000009b6400000007912000e0000000000001f1d254000003f6880040000000000001c3df900000b45800004000000000000083d4590000ff93a000e000000000000081b640000079120000e0000000000001c31d2540003f68800040000000000001c03df9000b4580000040000000000000803d45900ff93a0000e0000000000000801b64000791200000e0000000000001c031d25403f688000040000000000001c003df90b458000000400000000000008003d459ff93a00000e00000000000008001b6407912000000e0000000000001c0031d257f6880000040000000000001c0003df905818000004000000000000080003d45993b000000e000000000000080001b640520300000e0000000000001c00031d2408860000040000000000001c00003d83ec0f0000040000000000002800003d568c4f00000e0000000000001000001b82c08e30000e00000000000020000030318f1b60000400000000000023333332e3fc0af000040000000000003999999ae41e06f0000e0000000000000bfffffda3e602e3000e00000000000043fffffe1881e1b600040000000000007199999c364640af000400000000000023333330da00206f000e0000000000002000001169bda02e300e0000000000007000000488b49e1b60040000000000007000005c9f0ea40af00400000000000020000001a79e0206f00e00000000000020000116ffff9a02e30e000000000000700000488b6d09e1b604000000000000700005c9f00c2a40af040000000000002000001a781e00206f0e0000000000002000116ffc3f09a02e3e00000000000070000488b42d009e1b6400000000000070005c9f000c02a40af4000000000000200001a7801e000206fe000000000000200116ffc03f009a02ee0000000000007000488b402d0009e1b40000000000007005c9f0000c002a40a400000000000020001a78001e0000206200000000000020116ffc003f0009a02a000000000000700488b4002d00009e1c000000000000705c9f00000c0002a4080000000000002001a780001e000002080000000000002116ffc0003f00009a1c00000000000070488b40002d000009fc00000000000075c9f000000c00002a48000000000000201a7800001e00000028000000000000376ffc00003f000009bc0000000000000108b400002d0000009c000000000000be1c0000000000000288000000000000e323000000180000002800000000000049f199999992666666a40000000000003324fffffff3ffffffb4000000000000001999999986666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- squares visited during double lap 0 -/
def Vis : Nat :=
  0x3000000000000000000000000000000071999999999999998000000000000000ffffffffffffffffccc0000000000000fffffffffffffffffde00000000000007fffffffffffffff7ff00000000000003ffffffffffffffffff0000000000000fffffffffffffffdffc0000000000000ff999999999999b1ffc00000000000007f80000000000001ffc00000000000007fc0000000000001ffe0000000000000ffc0000000000001ffe0000000000001df8000000000000067c0000000000001ff8000000000000007c0000000000000f0000000000000000fe0000000000000f8000000000000000fe0000000000001f80000000000000007c0000000000001fc0000000000000007c0000000000000fc000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000002f8000000000000000fe0000000000003f0000000000000000fe0000000000003e00000000000000007c0000000000003f00000000000000007c0000000000003f0000000000000000fe0000000000001fc000000000000000fe0000000000007fc0000000000000007c0000000000007f80000000000000007c0000000000003f0000000000000000fe0000000000003e0000000000000000fe0000000000007f00000000000000007c0000000000007f00000000000000007c0000000000003e0000000000000000fe0000000000003e0000000000000000fe0000000000007f00000000000000007c0000000000007f00000000000000007c0000000000003e0000000000000000fe0000000000003e0000000000000000fe0000000000007f00000000000000007c0000000000007f0000000000000000fc0000000000003e0000000000000000fe0000000000003e00000000000000007e0000000000007f00000000000000007c0000000000007f00000000000000003c0000000000003e0000000000000000fe0000000000003e0000000000000001ee0000000000007f0000000000000001fc0000000000007f0000000000000000f80000000000003e0000000000000000f80000000000003e6000000000000001fc0000000000007ff800000000000001fc0000000000007ff83000000c000003f80000000000003ff87800000e000003f80000000000003ff8fd9999bf666663fc0000000000003ffbfffffffffffffffc000000000000fffffffffffffffffdf8000000000000ffeffffffffffffffff80000000000007bfffffffffffffffffc000000000000333dfffffff7fffffffc000000000000001999999986666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def isAt (N p d : Nat) (N' p' d' : Nat) : Bool := Nat.beq N' N && (Nat.beq p' p && Nat.beq d' d)

def C1 : Nat :=
  0xc0000000000000000000000000000001c0000000000000000000000000000002b00000000000000000000000000000023999999999999980000000000000000137fffffffffffe4cc00000000000000175999999999998f92000000000000003900000000000b44c7000000000000003d90000000000ff87d000000000000001700000000000790800000000000000012540000000003f6ec000000000000003f9000000000b4580400000000000000545900000000ff93ae0000000000000046400000000079120e000000000000002525400000003f68840000000000000009f90000000b4580040000000000000059459000000ff93a0e0000000000000073640000000791200e0000000000000021d254000003f688040000000000000023df900000b45800040000000000000073d4590000ff93a00e0000000000000071b64000007912000e00000000000000231d2540003f68800400000000000000203df9000b4580000400000000000000703d45900ff93a000e00000000000000701b6400079120000e000000000000002031d25403f6880004000000000000002003df90b458000004000000000000007003d459ff93a0000e000000000000007001b640791200000e0000000000000020031d257f688000040000000000000020003df905818000040000000000000070003d45993b00000e0000000000000070001b64052030000e00000000000000200031d2408860000400000000000000200003d83ec0f0000400000000000000700003d568c4f0000e00000000000000700001b82c08e3000e000000000000002000030318f1b60004000000000000002333332e3fc0af000400000000000000399999ae41e06f000e000000000000000bffffda3e602e300e0000000000000043ffffe1881e1b600400000000000000719999c364640af004000000000000002333330da00206f00e00000000000000200001169bda02e30e00000000000000700000488b49e1b60400000000000000700005c9f0ea40af04000000000000002000001a79e0206f0e000000000000002000116ffff9a02e3e0000000000000070000488b6d09e1b640000000000000070005c9f00c2a40af400000000000000200001a781e00206fe00000000000000200116ffc3f09a02ee000000000000007000488b42d009e1b4000000000000007005c9f000c02a40a40000000000000020001a7801e00020620000000000000020116ffc03f009a02a00000000000000700488b402d0009e1c00000000000000705c9f0000c002a408000000000000002001a78001e0000208000000000000002116ffc003f0009a1c0000000000000070488b4002d00009fc0000000000000075c9f00000c0002a4800000000000000201a780001e000002800000000000000376ffc0003f00009bc000000000000000108b40002d000009c00000000000000be1c0000000000028800000000000000e323000001800000280000000000000049f1999999266666a4000000000000003324ffffff3fffffb4000000000000000019999998666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U1 : Nat :=
  0xc0000000000000000000000000000001c000000000000000000000000000000380000000000000000000000000000003d8000000000000000000000000000001d8000000000000000000000000000001f8000000000000000000000000000003f8000000000000000000000000000003fc000000000000000000000000000001fc000000000000000000000000000001f8000000000000000000000000000003f8000000000000000000000000000007000000000000000000000000000000078000000000000000000000000000000380000000000000000000000000000001800000000000000000000000000000070000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C2 : Nat :=
  0xc0000000000000000000000000000001e6666666660000000000000000000002dfffffffff0000000000000000000002566666666799998000000000000000014000000000fffe4cc00000000000000114000000019998f92000000000000003900000000000b44c7000000000000003d90000000000ff87d000000000000001400000000000790800000000000000012540000000003f6ec000000000000003f9000000000b4580400000000000000545900000000ff93ae0000000000000046400000000079120e000000000000002525400000003f68840000000000000009f90000000b4580040000000000000059459000000ff93a0e0000000000000073640000000791200e0000000000000021d254000003f688040000000000000023df900000b45800040000000000000073d4590000ff93a00e0000000000000071b64000007912000e00000000000000231d2540003f68800400000000000000203df9000b4580000400000000000000703d45900ff93a000e00000000000000701b6400079120000e000000000000002031d25403f6880004000000000000002003df90b458000004000000000000007003d459ff93a0000e000000000000007001b640791200000e0000000000000020031d257f688000040000000000000020003df905818000040000000000000070003d45993b00000e0000000000000070001b64052030000e00000000000000200031d2408860000400000000000000200003d83ec0f0000400000000000000700003d568c4f0000e00000000000000700001b82c08e3000e000000000000002000030318f1b60004000000000000002333332e3fc0af000400000000000000399999ae41e06f000e000000000000000bffffda3e602e300e0000000000000043ffffe1881e1b600400000000000000719999c364640af004000000000000002333330da00206f00e00000000000000200001169bda02e30e00000000000000700000488b49e1b60400000000000000700005c9f0ea40af04000000000000002000001a79e0206f0e000000000000002000116ffff9a02e3e0000000000000070000488b6d09e1b640000000000000070005c9f00c2a40af400000000000000200001a781e00206fe00000000000000200116ffc3f09a02ee000000000000007000488b42d009e1b4000000000000007005c9f000c02a40a40000000000000020001a7801e00020620000000000000020116ffc03f009a02a00000000000000700488b402d0009e1c00000000000000705c9f0000c002a408000000000000002001a78001e0000208000000000000002116ffc003f0009a1c0000000000000070488b4002d00009fc0000000000000075c9f00000c0002a4800000000000000201a780001e000002800000000000000376ffc0003f00009bc000000000000000108b40002d000009c00000000000000be1c0000000000028800000000000000e323000001800000280000000000000049f1999999266666a4000000000000003324ffffff3fffffb4000000000000000019999998666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U2 : Nat :=
  0xc0000000000000000000000000000001e6666666660000000000000000000003efffffffff0000000000000000000003ffffffffff0000000000000000000001ffffffffff0000000000000000000001f9999999980000000000000000000003f8000000000000000000000000000003fc000000000000000000000000000001fc000000000000000000000000000001f8000000000000000000000000000003f8000000000000000000000000000007000000000000000000000000000000078000000000000000000000000000000380000000000000000000000000000001800000000000000000000000000000070000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C3 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000002dffffffffffffc933000000000000002566666666666663fc80000000000000140000000000003131c0000000000000114000000000000f67c00000000000003900000000000b4580800000000000003d90000000000ff93b000000000000001400000000000791270000000000000012540000000003f68d000000000000003f9000000000b4580400000000000000545900000000ff93ae0000000000000046400000000079120e000000000000002525400000003f68840000000000000009f90000000b4580040000000000000059459000000ff93a0e0000000000000073640000000791200e0000000000000021d254000003f688040000000000000023df900000b45800040000000000000073d4590000ff93a00e0000000000000071b64000007912000e00000000000000231d2540003f68800400000000000000203df9000b4580000400000000000000703d45900ff93a000e00000000000000701b6400079120000e000000000000002031d25403f6880004000000000000002003df90b458000004000000000000007003d459ff93a0000e000000000000007001b640791200000e0000000000000020031d257f688000040000000000000020003df905818000040000000000000070003d45993b00000e0000000000000070001b64052030000e00000000000000200031d2408860000400000000000000200003d83ec0f0000400000000000000700003d568c4f0000e00000000000000700001b82c08e3000e000000000000002000030318f1b60004000000000000002333332e3fc0af000400000000000000399999ae41e06f000e000000000000000bffffda3e602e300e0000000000000043ffffe1881e1b600400000000000000719999c364640af004000000000000002333330da00206f00e00000000000000200001169bda02e30e00000000000000700000488b49e1b60400000000000000700005c9f0ea40af04000000000000002000001a79e0206f0e000000000000002000116ffff9a02e3e0000000000000070000488b6d09e1b640000000000000070005c9f00c2a40af400000000000000200001a781e00206fe00000000000000200116ffc3f09a02ee000000000000007000488b42d009e1b4000000000000007005c9f000c02a40a40000000000000020001a7801e00020620000000000000020116ffc03f009a02a00000000000000700488b402d0009e1c00000000000000705c9f0000c002a408000000000000002001a78001e0000208000000000000002116ffc003f0009a1c0000000000000070488b4002d00009fc0000000000000075c9f00000c0002a4800000000000000201a780001e000002800000000000000376ffc0003f00009bc000000000000000108b40002d000009c00000000000000be1c0000000000028800000000000000e323000001800000280000000000000049f1999999266666a4000000000000003324ffffff3fffffb4000000000000000019999998666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U3 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000003effffffffffffef33000000000000003fffffffffffffffff800000000000001fffffffffffffddffc00000000000001f99999999999981ffc00000000000003f80000000000001ff800000000000003fc0000000000001fe000000000000001fc0000000000001ff000000000000001f8000000000000063000000000000003f8000000000000000000000000000007000000000000000000000000000000078000000000000000000000000000000380000000000000000000000000000001800000000000000000000000000000070000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C4 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000002dffffffffffffc933000000000000002566666666666663fc80000000000000140000000000003131c0000000000000114000000000000f67c00000000000003900000000000b4580800000000000003d90000000000ff93b000000000000001400000000000791210000000000000012540000000003f68b800000000000003f9000000000b4580380000000000000545900000000ff93a100000000000000464000000000791201000000000000002525400000003f68838000000000000009f90000000b4580038000000000000059459000000ff93a01000000000000007364000000079120010000000000000021d254000003f688038000000000000023df900000b45800038000000000000073d4590000ff93a0010000000000000071b64000007912000100000000000000231d2540003f68800380000000000000203df9000b4580000380000000000000703d45900ff93a000100000000000000701b64000791200001000000000000002031d25403f6880003800000000000002003df90b458000003800000000000007003d459ff93a00001000000000000007001b64079120000010000000000000020031d257f688000038000000000000020003df905818000038000000000000070003d45993b0000010000000000000070001b64052030000100000000000000200031d2408860000380000000000000200003d83ec0f0000380000000000000700003d568c4f0000100000000000000700001b82c08e30001000000000000002000030318f1b60003800000000000002333332e3fc0af000380000000000000399999ae41e06f0001000000000000000bffffda3e602e30010000000000000043ffffe1881e1b600380000000000000719999c364640af003800000000000002333330da00206f00100000000000000200001169bda02e30100000000000000700000488b49e1b60380000000000000700005c9f0ea40af03800000000000002000001a79e0206f01000000000000002000116ffff9a02e370000000000000070000488b6d09e1b650000000000000070005c9f00c2a40af400000000000000200001a781e00206fe00000000000000200116ffc3f09a02ee000000000000007000488b42d009e1b4000000000000007005c9f000c02a40a40000000000000020001a7801e00020620000000000000020116ffc03f009a02a00000000000000700488b402d0009e1c00000000000000705c9f0000c002a408000000000000002001a78001e0000208000000000000002116ffc003f0009a1c0000000000000070488b4002d00009fc0000000000000075c9f00000c0002a4800000000000000201a780001e000002800000000000000376ffc0003f00009bc000000000000000108b40002d000009c00000000000000be1c0000000000028800000000000000e323000001800000280000000000000049f1999999266666a4000000000000003324ffffff3fffffb4000000000000000019999998666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U4 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000003effffffffffffef33000000000000003fffffffffffffffff800000000000001fffffffffffffddffc00000000000001f99999999999981ffc00000000000003f80000000000001ff800000000000003fc0000000000001fe000000000000001fc0000000000001ff000000000000001f8000000000000067800000000000003f80000000000000078000000000000070000000000000000f0000000000000078000000000000000f00000000000000380000000000000007800000000000001800000000000000078000000000000070000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000060000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C5 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000002dffffffffffffc933000000000000002566666666666663fc80000000000000140000000000003131c0000000000000114000000000000f67c00000000000003900000000000b4580800000000000003d90000000000ff93b000000000000001400000000000791210000000000000012540000000003f68b800000000000003f9000000000b4580380000000000000545900000000ff93a100000000000000464000000000791201000000000000002525400000003f68838000000000000009f90000000b4580038000000000000059459000000ff93a01000000000000007364000000079120010000000000000021d254000003f688038000000000000023df900000b45800038000000000000073d4590000ff93a0010000000000000071b64000007912000100000000000000231d2540003f68800380000000000000203df9000b4580000380000000000000703d45900ff93a000100000000000000701b64000791200001000000000000002031d25403f6880003800000000000002003df90b458000003800000000000007003d459ff93a00001000000000000007001b64079120000010000000000000020031d257f688000038000000000000020003df905818000038000000000000070003d45993b0000010000000000000070001b64052030000100000000000000200031d2408860000380000000000000200003d83ec0f0000380000000000000700003d568c4f0000100000000000000700001b82c08e30001000000000000002000030318f1b60003800000000000002333332e3fc0af000380000000000000399999ae41e06f0001000000000000000bffffda3e602e30010000000000000043ffffe1881e1b600380000000000000719999c364640af003800000000000002333330da00206f00100000000000000200001169bda02e30100000000000000700000488b49e1b60380000000000000700005c9f0ea40af03800000000000002000001a79e0206f01000000000000002000116ffff9a02e310000000000000070000488b6d09e1b638000000000000070005c9f00c2a40af380000000000000200001a781e00206f100000000000000200116ffc3f09a02e1000000000000007000488b42d009e1b3800000000000007005c9f000c02a40a68000000000000020001a7801e00020640000000000000020116ffc03f009a02900000000000000700488b402d0009e1880000000000000705c9f0000c002a40a800000000000002001a78001e0000207000000000000002116ffc003f0009a020000000000000070488b4002d00009e20000000000000075c9f00000c0002a4700000000000000201a780001e000002700000000000000376ffc0003f00009a2000000000000000108b40002d000008200000000000000be1c000000000002b700000000000000e3230000018000002d0000000000000049f1999999260000a8000000000000003324ffffff3fc0000a000000000000000019999998669999a900000000000000000000000000bfffed000000000000000000000000001999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U5 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000003effffffffffffef33000000000000003fffffffffffffffff800000000000001fffffffffffffddffc00000000000001f99999999999981ffc00000000000003f80000000000001ff800000000000003fc0000000000001fe000000000000001fc0000000000001ff000000000000001f8000000000000067800000000000003f80000000000000078000000000000070000000000000000f0000000000000078000000000000000f00000000000000380000000000000007800000000000001800000000000000078000000000000070000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000060000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000780000000000000000000000000000003800000000000000000000000000000060000000000000000000000000000000700000000000000000000000000000007800000000000000000000000000000038000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003f000000000000000000000000000000370000000000000000000000000066663c000000000000000000000000007ffffe00000000000000000000000000ffffdf00000000000000000000000000bfffdf0000000000000000000000000019998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C6 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000002dffffffffffffc933000000000000002566666666666663fc80000000000000140000000000003131c0000000000000114000000000000f67c00000000000003900000000000b4580800000000000003d90000000000ff93b000000000000001400000000000791210000000000000012540000000003f68b800000000000003f9000000000b4580380000000000000545900000000ff93a100000000000000464000000000791201000000000000002525400000003f68838000000000000009f90000000b4580038000000000000059459000000ff93a01000000000000007364000000079120010000000000000021d254000003f688038000000000000023df900000b45800038000000000000073d4590000ff93a0010000000000000071b64000007912000100000000000000231d2540003f68800380000000000000203df9000b4580000380000000000000703d45900ff93a000100000000000000701b64000791200001000000000000002031d25403f6880003800000000000002003df90b458000003800000000000007003d459ff93a00001000000000000007001b64079120000010000000000000020031d257f688000038000000000000020003df905818000038000000000000070003d45993b0000010000000000000070001b64052030000100000000000000200031d2408860000380000000000000200003d83ec0f0000380000000000000700003d568c4f0000100000000000000700001b82c08e30001000000000000002000030318f1b60003800000000000002333332e3fc0af000380000000000000399999ae41e06f0001000000000000000bffffda3e602e30010000000000000043ffffe1881e1b600380000000000000719999c364640af003800000000000002333330da00206f00100000000000000200001169bda02e30100000000000000700000488b49e1b60380000000000000700005c9f0ea40af03800000000000002000001a79e0206f01000000000000002000116ffff9a02e310000000000000070000488b6d09e1b638000000000000070005c9f00c2a40af380000000000000200001a781e00206f100000000000000200116ffc3f09a02e1000000000000007000488b42d009e1b3800000000000007005c9f000c02a40a68000000000000020001a7801e00020640000000000000020116ffc03f009a02900000000000000700488b402d0009e1880000000000000705c9f0000c002a40a800000000000002001a78001e0000207000000000000002116ffc003f0009a020000000000000070488b4002d00009e20000000000000075c9f00000c0002a4700000000000000201a780001e000002700000000000000376ffc0003f00009a2000000000000000108b40002d000008200000000000000be1f000000c00002b700000000000000e327000001e000002d0000000000000049fe800003f00000a800000000000000332f800002d000000a000000000000000019666666199999a9000000000000000003fffffe7fffffed000000000000000000666667999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U6 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000003effffffffffffef33000000000000003fffffffffffffffff800000000000001fffffffffffffddffc00000000000001f99999999999981ffc00000000000003f80000000000001ff800000000000003fc0000000000001fe000000000000001fc0000000000001ff000000000000001f8000000000000067800000000000003f80000000000000078000000000000070000000000000000f0000000000000078000000000000000f00000000000000380000000000000007800000000000001800000000000000078000000000000070000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000060000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000780000000000000000000000000000003800000000000000000000000000000060000000000000000000000000000000700000000000000000000000000000007800000000000000000000000000000038000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e000000000000000003000000c000003f000000000000000007000000e000003700000000000000000f19999bf666663c00000000000000000ffffffffffffffe000000000000000003ffffffffffffdf000000000000000003ffffffffffffdf0000000000000000006666679999998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C7 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000002dffffffffffffc933000000000000002566666666666663fc80000000000000140000000000003131c0000000000000114000000000000f67c00000000000003900000000000b4580800000000000003d90000000000ff93b000000000000001400000000000791210000000000000012540000000003f68b800000000000003f9000000000b4580380000000000000545900000000ff93a100000000000000464000000000791201000000000000002525400000003f68838000000000000009f90000000b4580038000000000000059459000000ff93a01000000000000007364000000079120010000000000000021d254000003f688038000000000000023df900000b45800038000000000000073d4590000ff93a0010000000000000071b64000007912000100000000000000231d2540003f68800380000000000000203df9000b4580000380000000000000703d45900ff93a000100000000000000701b64000791200001000000000000002031d25403f6880003800000000000002003df90b458000003800000000000007003d459ff93a00001000000000000007001b64079120000010000000000000020031d257f688000038000000000000020003df905818000038000000000000070003d45993b0000010000000000000070001b64052030000100000000000000200031d2408860000380000000000000200003d83ec0f0000380000000000000700003d568c4f0000100000000000000700001b82c08e30001000000000000002000030318f1b60003800000000000002333332e3fc0af000380000000000000399999ae41e06f0001000000000000000bffffda3e602e30010000000000000043ffffe1881e1b600380000000000000719999c364640af003800000000000002333330da00206f00100000000000000200001169bda02e30100000000000000700000488b49e1b60380000000000000700005c9f0ea40af03800000000000002000001a79e0206f01000000000000002000116ffff9a02e310000000000000070000488b6d09e1b638000000000000070005c9f00c2a40af380000000000000200001a781e00206f100000000000000200116ffc3f09a02e1000000000000005000488b42d009e1b380000000000000b005c9f000c02a40a680000000000001c0001a7801e000206400000000000001c0116ffc03f009a02900000000000000800488b402d0009e1880000000000000805c9f0000c002a40a80000000000001c001a78001e000020700000000000001c116ffc003f0009a020000000000000080488b4002d00009e20000000000000085c9f00000c0002a4700000000000001c01a780001e000002700000000000001d16ffc0003f00009a2000000000000008488b40002d000008200000000000000dc9f000000c00002b70000000000000101a7800001e000002d00000000000003e6ffc00003f00000a8000000000000038c8b400002d000000a000000000000013fc6666666199999a900000000000000cc9ffffffe7fffffed000000000000000066666667999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U7 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000003effffffffffffef33000000000000003fffffffffffffffff800000000000001fffffffffffffddffc00000000000001f99999999999981ffc00000000000003f80000000000001ff800000000000003fc0000000000001fe000000000000001fc0000000000001ff000000000000001f8000000000000067800000000000003f80000000000000078000000000000070000000000000000f0000000000000078000000000000000f00000000000000380000000000000007800000000000001800000000000000078000000000000070000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000078000000000000000f000000000000003c0000000000000007800000000000003c00000000000000078000000000000078000000000000000f0000000000000060000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f0000000000000020000000000000000780000000000000e0000000000000000380000000000001e0000000000000000600000000000001e0000000000000000700000000000000f0000000000000000780000000000000f0000000000000000380000000000001e0000000000000000f00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000000f00000000000001e0000000000000000f00000000000001e6000000000000001e00000000000000ff800000000000001e000000000000007f83000000c000003f00000000000001ff87800000e000003700000000000003ff8fd9999bf666663c00000000000003ffbffffffffffffffe00000000000001ffffffffffffffffdf00000000000000ccffffffffffffffdf0000000000000000666666679999998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C8 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000002dffffffffffffc933000000000000002566666666666663fc80000000000000140000000000003131c0000000000000114000000000000f67c00000000000003900000000000b4580800000000000003d90000000000ff93b000000000000001400000000000791210000000000000012540000000003f68b800000000000003f9000000000b4580380000000000000545900000000ff93a100000000000000464000000000791201000000000000002525400000003f68838000000000000009f90000000b4580038000000000000059459000000ff93a01000000000000007364000000079120010000000000000121d254000003f6880380000000000001c3df900000b45800038000000000000083d4590000ff93a0010000000000000081b64000007912000100000000000001c31d2540003f68800380000000000001c03df9000b4580000380000000000000803d45900ff93a000100000000000000801b6400079120000100000000000001c031d25403f688000380000000000001c003df90b458000003800000000000008003d459ff93a00001000000000000008001b640791200000100000000000001c0031d257f6880000380000000000001c0003df905818000038000000000000080003d45993b0000010000000000000080001b64052030000100000000000001c00031d2408860000380000000000001c00003d83ec0f0000380000000000000800003d568c4f0000100000000000000800001b82c08e3000100000000000001c000030318f1b6000380000000000001f333332e3fc0af000380000000000001199999ae41e06f0001000000000000013fffffda3e602e300100000000000000bfffffe1881e1b600380000000000000999999c364640af00380000000000001f333330da00206f00100000000000001c00001169bda02e30100000000000000800000488b49e1b60380000000000000800005c9f0ea40af0380000000000001c000001a79e0206f0100000000000001c000116ffff9a02e310000000000000080000488b6d09e1b638000000000000080005c9f00c2a40af380000000000001c00001a781e00206f100000000000001c00116ffc3f09a02e1000000000000008000488b42d009e1b3800000000000008005c9f000c02a40a680000000000001c0001a7801e000206400000000000001c0116ffc03f009a02900000000000000800488b402d0009e1880000000000000805c9f0000c002a40a80000000000001c001a78001e000020700000000000001c116ffc003f0009a020000000000000080488b4002d00009e20000000000000085c9f00000c0002a4700000000000001c01a780001e000002700000000000001d16ffc0003f00009a2000000000000008488b40002d000008200000000000000dc9f000000c00002b70000000000000101a7800001e000002d00000000000003e6ffc00003f00000a8000000000000038c8b400002d000000a000000000000013fc6666666199999a900000000000000cc9ffffffe7fffffed000000000000000066666667999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U8 : Nat :=
  0xc0000000000000000000000000000001e6666666666666600000000000000003effffffffffffef33000000000000003fffffffffffffffff800000000000001fffffffffffffddffc00000000000001f99999999999981ffc00000000000003f80000000000001ff800000000000003fc0000000000001fe000000000000001fc0000000000001ff000000000000001f8000000000000067800000000000003f80000000000000078000000000000070000000000000000f0000000000000078000000000000000f00000000000000380000000000000007800000000000001800000000000000078000000000000070000000000000000f0000000000000078000000000000000f00000000000001bc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f0000000000000000f00000000000001e0000000000000000780000000000001f0000000000000000780000000000001f0000000000000000f00000000000001fc000000000000000f00000000000000fc000000000000000780000000000000f8000000000000000780000000000001f0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000780000000000001e0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000780000000000001e0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000380000000000001e0000000000000000600000000000001e0000000000000000700000000000000f0000000000000000780000000000000f0000000000000000380000000000001e0000000000000000f00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000000f00000000000001e0000000000000000f00000000000001e6000000000000001e00000000000000ff800000000000001e000000000000007f83000000c000003f00000000000001ff87800000e000003700000000000003ff8fd9999bf666663c00000000000003ffbffffffffffffffe00000000000001ffffffffffffffffdf00000000000000ccffffffffffffffdf0000000000000000666666679999998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C9 : Nat :=
  0x3000000000000000000000000000000061999800000000000000000000000000b7ffff0000000000000000000000000095999b66666666660000000000000000500003ffffffffc933000000000000001500006666666663fc80000000000000b40000000000003131c0000000000000ed4000000000000f67c00000000000004100000000000b4580800000000000004590000000000ff93b00000000000000e400000000000791210000000000000152540000000003f68b800000000000011f9000000000b4580380000000000000945900000000ff93a100000000000000b6400000000079120100000000000001dd25400000003f688380000000000001fdf90000000b45800380000000000000bd459000000ff93a01000000000000009b640000000791200100000000000001f1d254000003f6880380000000000001c3df900000b45800038000000000000083d4590000ff93a0010000000000000081b64000007912000100000000000001c31d2540003f68800380000000000001c03df9000b4580000380000000000000803d45900ff93a000100000000000000801b6400079120000100000000000001c031d25403f688000380000000000001c003df90b458000003800000000000008003d459ff93a00001000000000000008001b640791200000100000000000001c0031d257f6880000380000000000001c0003df905818000038000000000000080003d45993b0000010000000000000080001b64052030000100000000000001c00031d2408860000380000000000001c00003d83ec0f0000380000000000000800003d568c4f0000100000000000000800001b82c08e3000100000000000001c000030318f1b6000380000000000001f333332e3fc0af000380000000000001199999ae41e06f0001000000000000013fffffda3e602e300100000000000000bfffffe1881e1b600380000000000000999999c364640af00380000000000001f333330da00206f00100000000000001c00001169bda02e30100000000000000800000488b49e1b60380000000000000800005c9f0ea40af0380000000000001c000001a79e0206f0100000000000001c000116ffff9a02e310000000000000080000488b6d09e1b638000000000000080005c9f00c2a40af380000000000001c00001a781e00206f100000000000001c00116ffc3f09a02e1000000000000008000488b42d009e1b3800000000000008005c9f000c02a40a680000000000001c0001a7801e000206400000000000001c0116ffc03f009a02900000000000000800488b402d0009e1880000000000000805c9f0000c002a40a80000000000001c001a78001e000020700000000000001c116ffc003f0009a020000000000000080488b4002d00009e20000000000000085c9f00000c0002a4700000000000001c01a780001e000002700000000000001d16ffc0003f00009a2000000000000008488b40002d000008200000000000000dc9f000000c00002b70000000000000101a7800001e000002d00000000000003e6ffc00003f00000a8000000000000038c8b400002d000000a000000000000013fc6666666199999a900000000000000cc9ffffffe7fffffed000000000000000066666667999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U9 : Nat :=
  0x3000000000000000000000000000000071999800000000000000000000000000ffffff00000000000000000000000000ffffff666666666600000000000000007fffffffffffffef33000000000000003fffffffffffffffff80000000000000ffffffffffffffddffc0000000000000ff99999999999981ffc00000000000007f80000000000001ff800000000000007fc0000000000001fe00000000000000ffc0000000000001ff00000000000001df800000000000006780000000000001ff800000000000000780000000000000f0000000000000000f00000000000000f8000000000000000f00000000000001f8000000000000000780000000000001fc000000000000000780000000000000fc000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f0000000000000000f00000000000001e0000000000000000780000000000001f0000000000000000780000000000001f0000000000000000f00000000000001fc000000000000000f00000000000000fc000000000000000780000000000000f8000000000000000780000000000001f0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000780000000000001e0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000780000000000001e0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000380000000000001e0000000000000000600000000000001e0000000000000000700000000000000f0000000000000000780000000000000f0000000000000000380000000000001e0000000000000000f00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000000f00000000000001e0000000000000000f00000000000001e6000000000000001e00000000000000ff800000000000001e000000000000007f83000000c000003f00000000000001ff87800000e000003700000000000003ff8fd9999bf666663c00000000000003ffbffffffffffffffe00000000000001ffffffffffffffffdf00000000000000ccffffffffffffffdf0000000000000000666666679999998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C10 : Nat :=
  0x3000000000000000000000000000000061999999999999800000000000000000b7fffffffffffff0000000000000000095999999999999a6000000000000000050000000000000dd330000000000000015000000000000bffc80000000000000b40000000000007931c0000000000000ed4000000000003f67c00000000000004100000000000b4580800000000000004590000000000ff93b00000000000000e400000000000791210000000000000152540000000003f68b800000000000011f9000000000b4580380000000000000945900000000ff93a100000000000000b6400000000079120100000000000001dd25400000003f688380000000000001fdf90000000b45800380000000000000bd459000000ff93a01000000000000009b640000000791200100000000000001f1d254000003f6880380000000000001c3df900000b45800038000000000000083d4590000ff93a0010000000000000081b64000007912000100000000000001c31d2540003f68800380000000000001c03df9000b4580000380000000000000803d45900ff93a000100000000000000801b6400079120000100000000000001c031d25403f688000380000000000001c003df90b458000003800000000000008003d459ff93a00001000000000000008001b640791200000100000000000001c0031d257f6880000380000000000001c0003df905818000038000000000000080003d45993b0000010000000000000080001b64052030000100000000000001c00031d2408860000380000000000001c00003d83ec0f0000380000000000000800003d568c4f0000100000000000000800001b82c08e3000100000000000001c000030318f1b6000380000000000001f333332e3fc0af000380000000000001199999ae41e06f0001000000000000013fffffda3e602e300100000000000000bfffffe1881e1b600380000000000000999999c364640af00380000000000001f333330da00206f00100000000000001c00001169bda02e30100000000000000800000488b49e1b60380000000000000800005c9f0ea40af0380000000000001c000001a79e0206f0100000000000001c000116ffff9a02e310000000000000080000488b6d09e1b638000000000000080005c9f00c2a40af380000000000001c00001a781e00206f100000000000001c00116ffc3f09a02e1000000000000008000488b42d009e1b3800000000000008005c9f000c02a40a680000000000001c0001a7801e000206400000000000001c0116ffc03f009a02900000000000000800488b402d0009e1880000000000000805c9f0000c002a40a80000000000001c001a78001e000020700000000000001c116ffc003f0009a020000000000000080488b4002d00009e20000000000000085c9f00000c0002a4700000000000001c01a780001e000002700000000000001d16ffc0003f00009a2000000000000008488b40002d000008200000000000000dc9f000000c00002b70000000000000101a7800001e000002d00000000000003e6ffc00003f00000a8000000000000038c8b400002d000000a000000000000013fc6666666199999a900000000000000cc9ffffffe7fffffed000000000000000066666667999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U10 : Nat :=
  0x3000000000000000000000000000000071999999999999800000000000000000fffffffffffffff00000000000000000fffffffffffffff600000000000000007fffffffffffffff33000000000000003fffffffffffffffff80000000000000fffffffffffffffdffc0000000000000ff999999999999b1ffc00000000000007f80000000000001ff800000000000007fc0000000000001fe00000000000000ffc0000000000001ff00000000000001df800000000000006780000000000001ff800000000000000780000000000000f0000000000000000f00000000000000f8000000000000000f00000000000001f8000000000000000780000000000001fc000000000000000780000000000000fc000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f0000000000000000f00000000000001e0000000000000000780000000000001f0000000000000000780000000000001f0000000000000000f00000000000001fc000000000000000f00000000000000fc000000000000000780000000000000f8000000000000000780000000000001f0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000780000000000001e0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000780000000000001e0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000380000000000001e0000000000000000600000000000001e0000000000000000700000000000000f0000000000000000780000000000000f0000000000000000380000000000001e0000000000000000f00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000000f00000000000001e0000000000000000f00000000000001e6000000000000001e00000000000000ff800000000000001e000000000000007f83000000c000003f00000000000001ff87800000e000003700000000000003ff8fd9999bf666663c00000000000003ffbffffffffffffffe00000000000001ffffffffffffffffdf00000000000000ccffffffffffffffdf0000000000000000666666679999998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C11 : Nat :=
  0x3000000000000000000000000000000061999999999999998000000000000000b7fffffffffffffe4cc00000000000009599999999999998f92000000000000050000000000000b44c7000000000000015000000000000ff87d0000000000000b4000000000000790800000000000000ed4000000000003f6ec00000000000004100000000000b4580400000000000004590000000000ff93ae0000000000000e40000000000079120e000000000000152540000000003f688400000000000011f9000000000b4580040000000000000945900000000ff93a0e0000000000000b64000000000791200e0000000000001dd25400000003f688040000000000001fdf90000000b45800040000000000000bd459000000ff93a00e00000000000009b6400000007912000e0000000000001f1d254000003f6880040000000000001c3df900000b45800004000000000000083d4590000ff93a000e000000000000081b640000079120000e0000000000001c31d2540003f68800040000000000001c03df9000b4580000040000000000000803d45900ff93a0000e0000000000000801b64000791200000e0000000000001c031d25403f688000040000000000001c003df90b458000000400000000000008003d459ff93a00000e00000000000008001b6407912000000e0000000000001c0031d257f6880000240000000000001c0003df905818000038000000000000080003d45993b0000010000000000000080001b64052030000100000000000001c00031d2408860000380000000000001c00003d83ec0f0000380000000000000800003d568c4f0000100000000000000800001b82c08e3000100000000000001c000030318f1b6000380000000000001f333332e3fc0af000380000000000001199999ae41e06f0001000000000000013fffffda3e602e300100000000000000bfffffe1881e1b600380000000000000999999c364640af00380000000000001f333330da00206f00100000000000001c00001169bda02e30100000000000000800000488b49e1b60380000000000000800005c9f0ea40af0380000000000001c000001a79e0206f0100000000000001c000116ffff9a02e310000000000000080000488b6d09e1b638000000000000080005c9f00c2a40af380000000000001c00001a781e00206f100000000000001c00116ffc3f09a02e1000000000000008000488b42d009e1b3800000000000008005c9f000c02a40a680000000000001c0001a7801e000206400000000000001c0116ffc03f009a02900000000000000800488b402d0009e1880000000000000805c9f0000c002a40a80000000000001c001a78001e000020700000000000001c116ffc003f0009a020000000000000080488b4002d00009e20000000000000085c9f00000c0002a4700000000000001c01a780001e000002700000000000001d16ffc0003f00009a2000000000000008488b40002d000008200000000000000dc9f000000c00002b70000000000000101a7800001e000002d00000000000003e6ffc00003f00000a8000000000000038c8b400002d000000a000000000000013fc6666666199999a900000000000000cc9ffffffe7fffffed000000000000000066666667999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U11 : Nat :=
  0x3000000000000000000000000000000071999999999999998000000000000000ffffffffffffffffccc0000000000000fffffffffffffffffde00000000000007fffffffffffffff7ff00000000000003ffffffffffffffffff0000000000000fffffffffffffffdffc0000000000000ff999999999999b1ffc00000000000007f80000000000001ffc00000000000007fc0000000000001ffe0000000000000ffc0000000000001ffe0000000000001df8000000000000067c0000000000001ff8000000000000007c0000000000000f0000000000000000fe0000000000000f8000000000000000fe0000000000001f80000000000000007c0000000000001fc0000000000000007c0000000000000fc000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f8000000000000000f00000000000001fc000000000000000780000000000001fc000000000000000780000000000000f8000000000000000f00000000000000f0000000000000000f00000000000001e0000000000000000780000000000001f0000000000000000780000000000001f0000000000000000f00000000000001fc000000000000000f00000000000000fc000000000000000780000000000000f8000000000000000780000000000001f0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000780000000000001e0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000780000000000001e0000000000000000f00000000000001e0000000000000000f00000000000000f0000000000000000780000000000000f0000000000000000380000000000001e0000000000000000600000000000001e0000000000000000700000000000000f0000000000000000780000000000000f0000000000000000380000000000001e0000000000000000f00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000000f00000000000001e0000000000000000f00000000000001e6000000000000001e00000000000000ff800000000000001e000000000000007f83000000c000003f00000000000001ff87800000e000003700000000000003ff8fd9999bf666663c00000000000003ffbffffffffffffffe00000000000001ffffffffffffffffdf00000000000000ccffffffffffffffdf0000000000000000666666679999998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C12 : Nat :=
  0x3000000000000000000000000000000061999999999999998000000000000000b7fffffffffffffe4cc00000000000009599999999999998f92000000000000050000000000000b44c7000000000000015000000000000ff87d0000000000000b4000000000000790800000000000000ed4000000000003f6ec00000000000004100000000000b4580400000000000004590000000000ff93ae0000000000000e40000000000079120e000000000000152540000000003f688400000000000011f9000000000b4580040000000000000945900000000ff93a0e0000000000000b64000000000791200e0000000000001dd25400000003f688040000000000001fdf90000000b45800040000000000000bd459000000ff93a00e00000000000009b6400000007912000e0000000000001f1d254000003f6880040000000000001c3df900000b45800004000000000000083d4590000ff93a000e000000000000081b640000079120000e0000000000001c31d2540003f68800040000000000001c03df9000b4580000040000000000000803d45900ff93a0000e0000000000000801b64000791200000e0000000000001c031d25403f688000040000000000001c003df90b458000000400000000000008003d459ff93a00000e00000000000008001b6407912000000e0000000000001c0031d257f6880000040000000000001c0003df905818000004000000000000080003d45993b000000e000000000000080001b640520300000e0000000000001c00031d2408860000040000000000001c00003d83ec0f0000040000000000000800003d568c4f00000e0000000000000800001b82c08e30000e0000000000001c000030318f1b6000040000000000001f333332e3fc0af000040000000000001199999ae41e06f0000e00000000000013fffffda3e602e3000e0000000000000bfffffe1881e1b600040000000000000999999c364640af00040000000000001f333330da00206f000e0000000000001c00001169bda02e300e0000000000000800000488b49e1b60040000000000000800005c9f0ea40af0040000000000001c000001a79e0206f00e0000000000001c000116ffff9a02e30e000000000000080000488b6d09e1b604000000000000080005c9f00c2a40af040000000000001c00001a781e00206f0e0000000000001c00116ffc3f09a02e3e00000000000008000488b42d009e1b6400000000000008005c9f000c02a40af40000000000001c0001a7801e000206fe0000000000001c0116ffc03f009a02ee0000000000000800488b402d0009e1b40000000000000805c9f0000c002a40a40000000000001c001a78001e000020620000000000001c116ffc003f0009a02a000000000000080488b4002d00009e1c000000000000085c9f00000c0002a4080000000000001c01a780001e000002080000000000001d16ffc0003f00009a1c00000000000008488b40002d000008140000000000000dc9f000000c00002b40000000000000101a7800001e000002d00000000000003e6ffc00003f00000a8000000000000038c8b400002d000000a000000000000013fc6666666199999a900000000000000cc9ffffffe7fffffed000000000000000066666667999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U12 : Nat :=
  0x3000000000000000000000000000000071999999999999998000000000000000ffffffffffffffffccc0000000000000fffffffffffffffffde00000000000007fffffffffffffff7ff00000000000003ffffffffffffffffff0000000000000fffffffffffffffdffc0000000000000ff999999999999b1ffc00000000000007f80000000000001ffc00000000000007fc0000000000001ffe0000000000000ffc0000000000001ffe0000000000001df8000000000000067c0000000000001ff8000000000000007c0000000000000f0000000000000000fe0000000000000f8000000000000000fe0000000000001f80000000000000007c0000000000001fc0000000000000007c0000000000000fc000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f0000000000000000fe0000000000001e00000000000000007c0000000000001f00000000000000007c0000000000001f0000000000000000fe0000000000001fc000000000000000fe0000000000000fc0000000000000007c0000000000000f80000000000000007c0000000000001f0000000000000000fe0000000000001e0000000000000000fe0000000000000f00000000000000007c0000000000000f00000000000000007c0000000000001e0000000000000000fe0000000000001e0000000000000000fe0000000000000f00000000000000007c0000000000000f00000000000000007c0000000000001e0000000000000000fe0000000000001e0000000000000000fe0000000000000f00000000000000007c0000000000000f0000000000000000fc0000000000001e0000000000000000fe0000000000001e00000000000000007e0000000000000f00000000000000007c0000000000000f00000000000000003c0000000000001e0000000000000000fe0000000000001e0000000000000001ee0000000000000f0000000000000001fc0000000000000f0000000000000000f80000000000001e0000000000000000f80000000000001e6000000000000001fc0000000000000ff800000000000001fc00000000000007f83000000c000003f00000000000001ff87800000e000003700000000000003ff8fd9999bf666663c00000000000003ffbffffffffffffffe00000000000001ffffffffffffffffdf00000000000000ccffffffffffffffdf0000000000000000666666679999998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C13 : Nat :=
  0x3000000000000000000000000000000061999999999999998000000000000000b7fffffffffffffe4cc00000000000009599999999999998f92000000000000050000000000000b44c7000000000000015000000000000ff87d0000000000000b4000000000000790800000000000000ed4000000000003f6ec00000000000004100000000000b4580400000000000004590000000000ff93ae0000000000000e40000000000079120e000000000000152540000000003f688400000000000011f9000000000b4580040000000000000945900000000ff93a0e0000000000000b64000000000791200e0000000000001dd25400000003f688040000000000001fdf90000000b45800040000000000000bd459000000ff93a00e00000000000009b6400000007912000e0000000000001f1d254000003f6880040000000000001c3df900000b45800004000000000000083d4590000ff93a000e000000000000081b640000079120000e0000000000001c31d2540003f68800040000000000001c03df9000b4580000040000000000000803d45900ff93a0000e0000000000000801b64000791200000e0000000000001c031d25403f688000040000000000001c003df90b458000000400000000000008003d459ff93a00000e00000000000008001b6407912000000e0000000000001c0031d257f6880000040000000000001c0003df905818000004000000000000080003d45993b000000e000000000000080001b640520300000e0000000000001c00031d2408860000040000000000001c00003d83ec0f0000040000000000000800003d568c4f00000e0000000000000800001b82c08e30000e0000000000001c000030318f1b6000040000000000001f333332e3fc0af000040000000000001199999ae41e06f0000e00000000000013fffffda3e602e3000e0000000000000bfffffe1881e1b600040000000000000999999c364640af00040000000000001f333330da00206f000e0000000000001c00001169bda02e300e0000000000000800000488b49e1b60040000000000000800005c9f0ea40af0040000000000001c000001a79e0206f00e0000000000001c000116ffff9a02e30e000000000000080000488b6d09e1b604000000000000080005c9f00c2a40af040000000000001c00001a781e00206f0e0000000000001c00116ffc3f09a02e3e00000000000008000488b42d009e1b6400000000000008005c9f000c02a40af40000000000001c0001a7801e000206fe0000000000001c0116ffc03f009a02ee0000000000000800488b402d0009e1b40000000000000805c9f0000c002a40a40000000000001c001a78001e000020620000000000001c116ffc003f0009a02a000000000000080488b4002d00009e1c000000000000085c9f00000c0002a4080000000000001c01a780001e000002080000000000001d16ffc0003f00009a1c00000000000008488b40002d000009fc0000000000000dc9f000000c00002a48000000000000101a7800001e000000280000000000003e6ffc00003f000009bc00000000000038c8b400002d0000009c00000000000013fc66666661800002880000000000000cc9ffffffe7e0000028000000000000000666666679966666a40000000000000000000000000fffffb4000000000000000000000000066666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U13 : Nat :=
  0x3000000000000000000000000000000071999999999999998000000000000000ffffffffffffffffccc0000000000000fffffffffffffffffde00000000000007fffffffffffffff7ff00000000000003ffffffffffffffffff0000000000000fffffffffffffffdffc0000000000000ff999999999999b1ffc00000000000007f80000000000001ffc00000000000007fc0000000000001ffe0000000000000ffc0000000000001ffe0000000000001df8000000000000067c0000000000001ff8000000000000007c0000000000000f0000000000000000fe0000000000000f8000000000000000fe0000000000001f80000000000000007c0000000000001fc0000000000000007c0000000000000fc000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f0000000000000000fe0000000000001e00000000000000007c0000000000001f00000000000000007c0000000000001f0000000000000000fe0000000000001fc000000000000000fe0000000000000fc0000000000000007c0000000000000f80000000000000007c0000000000001f0000000000000000fe0000000000001e0000000000000000fe0000000000000f00000000000000007c0000000000000f00000000000000007c0000000000001e0000000000000000fe0000000000001e0000000000000000fe0000000000000f00000000000000007c0000000000000f00000000000000007c0000000000001e0000000000000000fe0000000000001e0000000000000000fe0000000000000f00000000000000007c0000000000000f0000000000000000fc0000000000001e0000000000000000fe0000000000001e00000000000000007e0000000000000f00000000000000007c0000000000000f00000000000000003c0000000000001e0000000000000000fe0000000000001e0000000000000001ee0000000000000f0000000000000001fc0000000000000f0000000000000000f80000000000001e0000000000000000f80000000000001e6000000000000001fc0000000000000ff800000000000001fc00000000000007f83000000c000003f80000000000001ff87800000e000003f80000000000003ff8fd9999bf666663fc0000000000003ffbfffffffffffffffc0000000000001ffffffffffffffffdf80000000000000ccffffffffffffffff80000000000000006666666799ffffffc0000000000000000000000000ffffffc000000000000000000000000066666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C14 : Nat :=
  0x3000000000000000000000000000000061999999999999998000000000000000b7fffffffffffffe4cc00000000000009599999999999998f92000000000000050000000000000b44c7000000000000015000000000000ff87d0000000000000b4000000000000790800000000000000ed4000000000003f6ec00000000000004100000000000b4580400000000000004590000000000ff93ae0000000000000e40000000000079120e000000000000152540000000003f688400000000000011f9000000000b4580040000000000000945900000000ff93a0e0000000000000b64000000000791200e0000000000001dd25400000003f688040000000000001fdf90000000b45800040000000000000bd459000000ff93a00e00000000000009b6400000007912000e0000000000001f1d254000003f6880040000000000001c3df900000b45800004000000000000083d4590000ff93a000e000000000000081b640000079120000e0000000000001c31d2540003f68800040000000000001c03df9000b4580000040000000000000803d45900ff93a0000e0000000000000801b64000791200000e0000000000001c031d25403f688000040000000000001c003df90b458000000400000000000008003d459ff93a00000e00000000000008001b6407912000000e0000000000001c0031d257f6880000040000000000001c0003df905818000004000000000000080003d45993b000000e000000000000080001b640520300000e0000000000001c00031d2408860000040000000000001c00003d83ec0f0000040000000000000800003d568c4f00000e0000000000000800001b82c08e30000e0000000000001c000030318f1b6000040000000000001f333332e3fc0af000040000000000001199999ae41e06f0000e00000000000013fffffda3e602e3000e0000000000000bfffffe1881e1b600040000000000000999999c364640af00040000000000001f333330da00206f000e0000000000001c00001169bda02e300e0000000000000800000488b49e1b60040000000000000800005c9f0ea40af0040000000000001c000001a79e0206f00e0000000000001c000116ffff9a02e30e000000000000080000488b6d09e1b604000000000000080005c9f00c2a40af040000000000001c00001a781e00206f0e0000000000001c00116ffc3f09a02e3e00000000000008000488b42d009e1b6400000000000008005c9f000c02a40af40000000000001c0001a7801e000206fe0000000000001c0116ffc03f009a02ee0000000000000800488b402d0009e1b40000000000000805c9f0000c002a40a40000000000001c001a78001e000020620000000000001c116ffc003f0009a02a000000000000080488b4002d00009e1c000000000000085c9f00000c0002a4080000000000001c01a780001e000002080000000000001d16ffc0003f00009a1c00000000000008488b40002d000009fc0000000000000dc9f000000c00002a48000000000000101a7800001e000000280000000000003e6ffc00003f000009bc00000000000038c8b400002d0000009c000000000000139c00000000000002880000000000000c830000001800000028000000000000001199999992666666a40000000000000024fffffff3ffffffb4000000000000001999999986666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U14 : Nat :=
  0x3000000000000000000000000000000071999999999999998000000000000000ffffffffffffffffccc0000000000000fffffffffffffffffde00000000000007fffffffffffffff7ff00000000000003ffffffffffffffffff0000000000000fffffffffffffffdffc0000000000000ff999999999999b1ffc00000000000007f80000000000001ffc00000000000007fc0000000000001ffe0000000000000ffc0000000000001ffe0000000000001df8000000000000067c0000000000001ff8000000000000007c0000000000000f0000000000000000fe0000000000000f8000000000000000fe0000000000001f80000000000000007c0000000000001fc0000000000000007c0000000000000fc000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f0000000000000000fe0000000000001e00000000000000007c0000000000001f00000000000000007c0000000000001f0000000000000000fe0000000000001fc000000000000000fe0000000000000fc0000000000000007c0000000000000f80000000000000007c0000000000001f0000000000000000fe0000000000001e0000000000000000fe0000000000000f00000000000000007c0000000000000f00000000000000007c0000000000001e0000000000000000fe0000000000001e0000000000000000fe0000000000000f00000000000000007c0000000000000f00000000000000007c0000000000001e0000000000000000fe0000000000001e0000000000000000fe0000000000000f00000000000000007c0000000000000f0000000000000000fc0000000000001e0000000000000000fe0000000000001e00000000000000007e0000000000000f00000000000000007c0000000000000f00000000000000003c0000000000001e0000000000000000fe0000000000001e0000000000000001ee0000000000000f0000000000000001fc0000000000000f0000000000000000f80000000000001e0000000000000000f80000000000001e6000000000000001fc0000000000000ff800000000000001fc00000000000007f83000000c000003f80000000000001ff87800000e000003f80000000000003ff8fd9999bf666663fc0000000000003ffbfffffffffffffffc0000000000001ffffffffffffffffdf80000000000000ceffffffffffffffff8000000000000003ffffffffffffffffc000000000000003dfffffff7fffffffc000000000000001999999986666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C15 : Nat :=
  0x3000000000000000000000000000000061999999999999998000000000000000b7fffffffffffffe4cc00000000000009599999999999998f92000000000000050000000000000b44c7000000000000015000000000000ff87d0000000000000b4000000000000790800000000000000ed4000000000003f6ec00000000000004100000000000b4580400000000000004590000000000ff93ae0000000000000e40000000000079120e000000000000152540000000003f688400000000000011f9000000000b4580040000000000000945900000000ff93a0e0000000000000b64000000000791200e0000000000001dd25400000003f688040000000000001fdf90000000b45800040000000000000bd459000000ff93a00e00000000000009b6400000007912000e0000000000001f1d254000003f6880040000000000001c3df900000b45800004000000000000083d4590000ff93a000e000000000000081b640000079120000e0000000000001c31d2540003f68800040000000000001c03df9000b4580000040000000000000803d45900ff93a0000e0000000000000801b64000791200000e0000000000001c031d25403f688000040000000000001c003df90b458000000400000000000008003d459ff93a00000e00000000000008001b6407912000000e0000000000001c0031d257f6880000040000000000001c0003df905818000004000000000000080003d45993b000000e000000000000080001b640520300000e0000000000001c00031d2408860000040000000000001c00003d83ec0f0000040000000000000800003d568c4f00000e0000000000003800001b82c08e30000e00000000000028000030318f1b60000400000000000023333332e3fc0af000040000000000003999999ae41e06f0000e0000000000000bfffffda3e602e3000e00000000000043fffffe1881e1b600040000000000007199999c364640af000400000000000023333330da00206f000e0000000000002000001169bda02e300e0000000000007000000488b49e1b60040000000000007000005c9f0ea40af00400000000000020000001a79e0206f00e00000000000020000116ffff9a02e30e000000000000700000488b6d09e1b604000000000000700005c9f00c2a40af040000000000002000001a781e00206f0e0000000000002000116ffc3f09a02e3e00000000000070000488b42d009e1b6400000000000070005c9f000c02a40af4000000000000200001a7801e000206fe000000000000200116ffc03f009a02ee0000000000007000488b402d0009e1b40000000000007005c9f0000c002a40a400000000000020001a78001e0000206200000000000020116ffc003f0009a02a000000000000700488b4002d00009e1c000000000000705c9f00000c0002a4080000000000002001a780001e000002080000000000002116ffc0003f00009a1c00000000000070488b40002d000009fc00000000000075c9f000000c00002a48000000000000201a7800001e00000028000000000000376ffc00003f000009bc0000000000000108b400002d0000009c000000000000be1c0000000000000288000000000000e323000000180000002800000000000049f199999992666666a40000000000003324fffffff3ffffffb4000000000000001999999986666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U15 : Nat :=
  0x3000000000000000000000000000000071999999999999998000000000000000ffffffffffffffffccc0000000000000fffffffffffffffffde00000000000007fffffffffffffff7ff00000000000003ffffffffffffffffff0000000000000fffffffffffffffdffc0000000000000ff999999999999b1ffc00000000000007f80000000000001ffc00000000000007fc0000000000001ffe0000000000000ffc0000000000001ffe0000000000001df8000000000000067c0000000000001ff8000000000000007c0000000000000f0000000000000000fe0000000000000f8000000000000000fe0000000000001f80000000000000007c0000000000001fc0000000000000007c0000000000000fc000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000000f8000000000000000fe0000000000001fc0000000000000007c0000000000001fc0000000000000007c0000000000000f8000000000000000fe0000000000003f0000000000000000fe0000000000003e00000000000000007c0000000000003f00000000000000007c0000000000003f0000000000000000fe0000000000001fc000000000000000fe0000000000007fc0000000000000007c0000000000007f80000000000000007c0000000000003f0000000000000000fe0000000000003e0000000000000000fe0000000000007f00000000000000007c0000000000007f00000000000000007c0000000000003e0000000000000000fe0000000000003e0000000000000000fe0000000000007f00000000000000007c0000000000007f00000000000000007c0000000000003e0000000000000000fe0000000000003e0000000000000000fe0000000000007f00000000000000007c0000000000007f0000000000000000fc0000000000003e0000000000000000fe0000000000003e00000000000000007e0000000000007f00000000000000007c0000000000007f00000000000000003c0000000000003e0000000000000000fe0000000000003e0000000000000001ee0000000000007f0000000000000001fc0000000000007f0000000000000000f80000000000003e0000000000000000f80000000000003e6000000000000001fc0000000000007ff800000000000001fc0000000000007ff83000000c000003f80000000000003ff87800000e000003f80000000000003ff8fd9999bf666663fc0000000000003ffbfffffffffffffffc000000000000fffffffffffffffffdf8000000000000ffeffffffffffffffff80000000000007bfffffffffffffffffc000000000000333dfffffff7fffffffc000000000000001999999986666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-! The word of double lap 0, written out in pieces. -/

def W0 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R,
   R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R]

def W1 : List Bool :=
  [L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L,
   R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R]

def W2 : List Bool :=
  [L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R,
   R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R,
   R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L,
   R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L,
   L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L]

def W3 : List Bool :=
  [L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L]

def W4 : List Bool :=
  [L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R]

def W5 : List Bool :=
  [R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R,
   L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R,
   L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R]

def W6 : List Bool :=
  [L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R,
   L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R,
   R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L,
   L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L,
   L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L]

def W7 : List Bool :=
  [L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R,
   L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R,
   L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L]

def W8 : List Bool :=
  [R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R,
   L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R]

def W9 : List Bool :=
  [L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R]

def W10 : List Bool :=
  [R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R,
   R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L]

def W11 : List Bool :=
  [R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L,
   L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L]

def W12 : List Bool :=
  [L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L,
   R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R,
   R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R,
   L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L]

def W13 : List Bool :=
  [R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R,
   R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L]

def W14 : List Bool :=
  [R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R]

def W15 : List Bool :=
  [R, L, L, L, L, R, L, R]

def LW : List Bool :=
  W0 ++ (W1 ++ (W2 ++ (W3 ++ (W4 ++ (W5 ++ (W6 ++ (W7 ++ (W8 ++ (W9 ++ (W10 ++ (W11 ++ (W12 ++ (W13 ++ (W14 ++ (W15)))))))))))))))

theorem hop0 : sim 2486 B0 8883 0 (isAt B1 7240 0) = true := by decide +kernel
theorem hop1 : sim 2486 B1 7240 0 (isAt B2 10427 0) = true := by decide +kernel
theorem hop2 : sim 2486 B2 10427 0 (isAt B3 10562 2) = true := by decide +kernel
theorem hop3 : sim 2486 B3 10562 2 (isAt B4 5589 0) = true := by decide +kernel
theorem hop4 : sim 2486 B4 5589 0 (isAt B5 11050 0) = true := by decide +kernel
theorem hop5 : sim 2486 B5 11050 0 (isAt B6 4515 2) = true := by decide +kernel
theorem hop6 : sim 2486 B6 4515 2 (isAt B7 4952 2) = true := by decide +kernel
theorem hop7 : sim 2483 B7 4952 2 (isAt B8 8418 1) = true := by decide +kernel
theorem LW_eq : LW = lapW 0 := by decide +kernel

theorem leg0 : simW W0 B8 8418 1 0 (isAtV C1 12766 3 U1) = true := by decide +kernel
theorem leg1 : simW W1 C1 12766 3 U1 (isAtV C2 12472 3 U2) = true := by decide +kernel
theorem leg2 : simW W2 C2 12472 3 U2 (isAtV C3 11678 1 U3) = true := by decide +kernel
theorem leg3 : simW W3 C3 11678 1 U3 (isAtV C4 6558 1 U4) = true := by decide +kernel
theorem leg4 : simW W4 C4 6558 1 U4 (isAtV C5 3762 3 U5) = true := by decide +kernel
theorem leg5 : simW W5 C5 3762 3 U5 (isAtV C6 4308 3 U6) = true := by decide +kernel
theorem leg6 : simW W6 C6 4308 3 U6 (isAtV C7 6112 3 U7) = true := by decide +kernel
theorem leg7 : simW W7 C7 6112 3 U7 (isAtV C8 10722 3 U8) = true := by decide +kernel
theorem leg8 : simW W8 C8 10722 3 U8 (isAtV C9 12748 3 U9) = true := by decide +kernel
theorem leg9 : simW W9 C9 12748 3 U9 (isAtV C10 12458 3 U10) = true := by decide +kernel
theorem leg10 : simW W10 C10 12458 3 U10 (isAtV C11 9116 1 U11) = true := by decide +kernel
theorem leg11 : simW W11 C11 9116 1 U11 (isAtV C12 4508 3 U12) = true := by decide +kernel
theorem leg12 : simW W12 C12 4508 3 U12 (isAtV C13 3764 1 U13) = true := by decide +kernel
theorem leg13 : simW W13 C13 3764 1 U13 (isAtV C14 3806 1 U14) = true := by decide +kernel
theorem leg14 : simW W14 C14 3806 1 U14 (isAtV C15 8164 3 U15) = true := by decide +kernel
theorem leg15 : simW W15 C15 8164 3 U15 (isAtV E1 8422 1 Vis) = true := by decide +kernel

/-- double lap 0 follows the predicted word -/
theorem lap0 : Leg LW B8 8418 1 0 E1 8422 1 Vis :=
  ((Leg.of_sim leg0).trans ((Leg.of_sim leg1).trans ((Leg.of_sim leg2).trans ((Leg.of_sim leg3).trans ((Leg.of_sim leg4).trans ((Leg.of_sim leg5).trans ((Leg.of_sim leg6).trans ((Leg.of_sim leg7).trans ((Leg.of_sim leg8).trans ((Leg.of_sim leg9).trans ((Leg.of_sim leg10).trans ((Leg.of_sim leg11).trans ((Leg.of_sim leg12).trans ((Leg.of_sim leg13).trans ((Leg.of_sim leg14).trans (Leg.of_sim leg15))))))))))))))))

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
  have h0 : Rel B0 8883 0 start :=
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
  have hS : Rel B8 8418 1 (Z 0) := h8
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

theorem cells_count : cells.length = 109 ∧ cells.Nodup := by decide +kernel


end Langton.M649
