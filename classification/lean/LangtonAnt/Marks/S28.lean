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
namespace Langton.S28

/-- The 28 initially black squares, as (x, y); x grows to the east, y to the north. -/
def cells : List (Int × Int) :=
  [(-7, 5), (-4, 3), (-3, -3), (-3, 5), (-3, 7), (-3, 8), (-2, -4), (-1, -5), (-1, -1), (0, -6),
   (0, 2), (0, 9), (1, -6), (1, -2), (1, 5), (1, 7), (2, -4), (2, -3), (2, 6), (3, 2),
   (3, 5), (3, 6), (3, 7), (4, 1), (4, 4), (5, -3), (5, -1), (8, 0)]

/-- The ant starts at (-4, 5) facing south. (The board is turned so that double laps start heading east, as in the proof.) -/
def start : State := { black := fun a c => cells.contains (a, c), x := -4, y := 5, dx := 0, dy := -1 }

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
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R,
   L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R,
   L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w1 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, L, R, R, R, R, L, L, R, L, R]

def w2 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L,
   L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L,
   L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w3 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R,
   R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L,
   R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w4 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R]

def w5 : List Bool :=
  [R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R]

def w6 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R]

def w7 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R]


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
  [⟨5, w0, 33, -1, 1, 0, 4, 0⟩,
   ⟨5, w1, 24, 37, 0, 1, 4, 4⟩,
   ⟨6, w2, -2, 37, 0, 1, 0, 4⟩,
   ⟨9, [], -35, 29, -1, 0, -4, 4⟩,
   ⟨3, w3, -35, -7, -1, 0, -4, 0⟩,
   ⟨7, [], -26, -37, 0, -1, -4, -4⟩,
   ⟨7, w4, 2, -37, 0, -1, 0, -4⟩,
   ⟨6, w5, 35, -29, 1, 0, 4, -4⟩,
   ⟨6, w6, 35, 1, 1, 0, 4, 0⟩,
   ⟨6, w5, 26, 39, 0, 1, 4, 4⟩,
   ⟨7, w4, -4, 39, 0, 1, 0, 4⟩,
   ⟨9, [], -37, 31, -1, 0, -4, 4⟩,
   ⟨3, w7, -37, -5, -1, 0, -4, 0⟩,
   ⟨8, [], -28, -39, 0, -1, -4, -4⟩,
   ⟨6, w2, 4, -39, 0, -1, 0, -4⟩,
   ⟨6, w1, 37, -31, 1, 0, 4, -4⟩]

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

def fx : Int → Int := fo (-16) 17
def fy : Int → Int := fo (-13) 6

def segOK (g : Seg) : Bool :=
  g.evW.all (fun e => okc (-16) 17 e.1 (g.sx + g.ux) && okc (-13) 6 e.2.1 (g.sy + g.uy))
  && ((g.uy == 0 && g.evV.all fun e => okr (-16) 17 e.1 g.sx g.ux g.a && okc (-13) 6 e.2.1 g.sy)
    || (g.ux == 0 && g.evV.all fun e => okc (-16) 17 e.1 g.sx && okr (-13) 6 e.2.1 g.sy g.uy g.a))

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
      cases hs : side (-16) 17 g.sx g.ux a
      · right
        exact ⟨fun j hj e he => and_congr ((okr_false (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_false (by decide) (hv e he).1 m a hs).2 h'.1⟩
      · left
        exact ⟨fun j hj e he => and_congr ((okr_true (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_true (by decide) (hv e he).1 m a hs).2 h'.1⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side (-13) 6 g.sy g.uy c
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

theorem segs_chain : chain segs 33 (-1) 1 0 4 0 (37, -1, 1, 0, 4, 0) = true := by decide +kernel

theorem partner (m : Nat) (a c : Int) : T (m + 1) a c = T m (fx a) (fy c) := by
  unfold T
  rw [vl_flatMap, vl_flatMap]
  exact flatMap_congr' _ _ _ fun g hg => seg_partner g (List.all_eq_true.1 segs_ok g hg) m a c

/-! ## The induction over double laps -/

def tm : Nat → Nat
  | 0 => 19133
  | m + 1 => tm m + (lapW m).length

def Z (m : Nat) : State := run (tm m) start

theorem run_add (n k : Nat) : ∀ s, run (n + k) s = run k (run n s) := by
  induction n with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ n ih => intro s; rw [Nat.succ_add]; exact ih _

theorem Z_succ (m) : Z (m + 1) = run (lapW m).length (Z m) := run_add _ _ _

def Pos (m : Nat) : Prop := (Z m).x = 33 + m * 4 ∧ (Z m).y = -1 + m * 0 ∧ (Z m).dx = 1 ∧ (Z m).dy = 0

structure Inv (m : Nat) : Prop where
  pos : Pos m
  fol : foll (lapW m) (Z m)
  col : ∀ a c, (∃ k, T (m + 1 + k) a c ≠ []) → (Z (m + 1)).black a c = (Z m).black (fx a) (fy c)

theorem evZ (m) (h : Pos m) : evS (lapW m) (Z m) = segs.flatMap (segE m) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [evS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ segs _ _ _ _ _ _ segs_chain).1

theorem finZ (m) (h : Pos m) : finS (lapW m) (Z m) = (37 + (m : Int) * 4, -1 + (m : Int) * 0, 1, 0) := by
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
  0x1000000000000000000000000000000002000000000000000000000000000000a2000000000000000000000000000000c0000000000000000000000000000000a2200000000000000000000000000001000000000000000000000000000000000100000000000000000000000000000090000000000000000000000000000001000000000000000000000000000000100000000000000000000000000000000208000000000000000000000000000000200000000000000000000000000000024200000000000000000000000000000044000000000000000000000000000000080000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B1 : Nat :=
  0x1800000000000000000000000000000030c333000000000000000000000000005b9fe4800000000000000000000000004a9331c000000000000000000000000028301f400000000000000000000000000a8020000000000000000000000000005a05bb0000000000000000000000000076b6010000000000000000000000000020a4eb8000000000000000000000000022dc8f8000000000000000000000000072021900000000000000000000000000a93e3d000000000000000000000000008fd33f800000000000000000000000004b763b800000000000000000000000001210cd00000000000000000000000000b3ae8900000000000000000000000000e43f18800000000000000000000000004d790a8000000000000000000000000058ec070000000000000000000000000072ee02000000000000000000000000001091e20000000000000000000000000080964400000000000000000000000000eb902b000000000000000000000000004039bc000000000000000000000000006ed09c00000000000000000000000000020288000000000000000000000000017c002800000000000000000000000001c666a40000000000000000000000000093ffb4000000000000000000000000006666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B2 : Nat :=
  0x1800000000000000000000000000000030cc33330000000000000000000000005bf9ffe48000000000000000000000004ac93331c000000000000000000000002803001f4000000000000000000000000a8000200000000000000000000000005a1685bb00000000000000000000000076bf8601000000000000000000000000208f04eb80000000000000000000000022ce048380000000000000000000000072005a21000000000000000000000000a92b60010000000000000000000000008fca4e838000000000000000000000004a2dc8c380000000000000000000000013202181000000000000000000000000b293e3c1000000000000000000000000e6fd33c380000000000000000000000043b7638f80000000000000000000000047a10cd9000000000000000000000000e7bae8bd000000000000000000000000e343f1bf80000000000000000000000046d790bb800000000000000000000000478ec06d000000000000000000000000732ee02900000000000000000000000017891e188000000000000000000000008789640a800000000000000000000000e3b9020700000000000000000000000046039a02000000000000000000000000422d09e2000000000000000000000000e0902a47000000000000000000000000eb900027000000000000000000000000403009a20000000000000000000000006ed00082000000000000000000000000020002b70000000000000000000000017c00002d000000000000000000000001c60000a80000000000000000000000009600000a000000000000000000000000699999a90000000000000000000000000fffffed000000000000000000000000019999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B3 : Nat :=
  0x1800000000000000000000000000000030ccc3333300000000000000000000005bff9fffe480000000000000000000004acc933331c000000000000000000000280030001f40000000000000000000000a8000002000000000000000000000005a016805bb000000000000000000000076a1f8060100000000000000000000002080f004eb800000000000000000000022c860048380000000000000000000007201685a210000000000000000000000a92bf8600100000000000000000000008fc8f04e8380000000000000000000004a2ce048038000000000000000000000132005a2010000000000000000000000b292b600010000000000000000000000e6fca4e803800000000000000000000043a2dc8c03800000000000000000000047b20218010000000000000000000000e7a93e3c010000000000000000000000e36fd33c038000000000000000000000463b7638c38000000000000000000000407a10cd810000000000000000000000e07bae8bc10000000000000000000000e0343f1bc38000000000000000000000406d790b8f80000000000000000000004678ec06d900000000000000000000007332ee02bd000000000000000000000017f891e1bf800000000000000000000087f89640bb8000000000000000000000e33b90206d0000000000000000000000466039a02900000000000000000000004022d09e188000000000000000000000e00902a40a8000000000000000000000e0b900020700000000000000000000004003009a1a0000000000000000000000422d0009e40000000000000000000000e090002a480000000000000000000000eb90000028000000000000000000000040300009bc00000000000000000000006ed000009c0000000000000000000000020000028800000000000000000000017c000000280000000000000000000001c6666666a4000000000000000000000093ffffffb4000000000000000000000066666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B4 : Nat :=
  0x60000000000000000000000000000000f3333cccccc0000000000000000000016fffcfffff20000000000000000000012b330ccccc7000000000000000000000a001680059f0000000000000000000008a01f800602000000000000000000001c800f0004ec000000000000000000001ec806000484000000000000000000000a0016805a2e00000000000000000000092a1f80600e000000000000000000001fc80f004e84000000000000000000002a2c860048040000000000000000000023201685a20e00000000000000000000d292bf86000e00000000000000000000e6fc8f04e8040000000000000000000043a2ce0480040000000000000000000047b2005a200e00000000000000000000e7a92b60000e00000000000000000000e36fca4e800400000000000000000000463a2dc8c00400000000000000000000407b2021800e00000000000000000000e07a93e3c00e00000000000000000000e036fd33c004000000000000000000004063b7638c04000000000000000000004007a10cd80e00000000000000000000e007bae8bc0e00000000000000000000e00343f1bc04000000000000000000004006d790b8c40000000000000000000046678ec06d8e0000000000000000000073332ee02bce0000000000000000000017ff891e1bc40000000000000000000087ff89640b8400000000000000000000e333b90206ce000000000000000000004666039a029a0000000000000000000040022d09e19000000000000000000000e000902a40a400000000000000000000e00b900020620000000000000000000040003009a02a000000000000000000004022d0009e1c00000000000000000000e0090002a40800000000000000000000e0b90000020800000000000000000000400300009a1c00000000000000000000422d000009fc00000000000000000000e09000002a4800000000000000000000eb9000000028000000000000000000004030000009bc000000000000000000006ed00000009c00000000000000000000020000000288000000000000000000017c000000002800000000000000000001c666666666a40000000000000000000093ffffffffb4000000000000000000006666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B5 : Nat :=
  0x60000000000000000000000000000000f33333ccccccc00000000000000000016ffffcffffff200000000000000000012b3330cccccc70000000000000000000a00016800059f00000000000000000008a001f80006020000000000000000001c8000f00004ec0000000000000000001ec800600004840000000000000000000a000168005a2e000000000000000000092a01f800600e0000000000000000001fc800f0004e840000000000000000002a2c80600048040000000000000000002320016805a2080000000000000000001292a1f806001000000000000000000016fc80f004e8380000000000000000003ba2c8600480380000000000000000003fb201685a201000000000000000000017a92bf8600010000000000000000000136fc8f04e80380000000000000000003e3a2ce0480038000000000000000000387b2005a20010000000000000000000107a92b60000100000000000000000001036fca4e800380000000000000000003863a2dc8c00380000000000000000003807b2021800100000000000000000001007a93e3c001000000000000000000010036fd33c003800000000000000000038063b7638c03800000000000000000038007a10cd801000000000000000000010007bae8bc0100000000000000000001000343f1bc03800000000000000000038006d790b8c380000000000000000003e6678ec06d810000000000000000000233332ee02bc1000000000000000000027fff891e1bc3800000000000000000017fff89640b8f800000000000000000013333b90206d900000000000000000003e666039a02bd0000000000000000000380022d09e1bf800000000000000000010000902a40bb80000000000000000001000b9000206d0000000000000000000380003009a029000000000000000000038022d0009e188000000000000000000100090002a40a8000000000000000000100b90000020700000000000000000003800300009a0200000000000000000003822d000009e200000000000000000001009000002a47000000000000000000010b9000000027000000000000000000038030000009a200000000000000000003a2d000000082000000000000000000010900000002b700000000000000000001b9000000002d000000000000000000020300000000a800000000000000000007cd000000000a000000000000000000071999999999a9000000000000000000027fffffffffed000000000000000000019999999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B6 : Nat :=
  0x1800000000000000000000000000000030ccccc33333330000000000000000005bffff9fffffe48000000000000000004acccc93333331c000000000000000002800003000001f4000000000000000000a8000000000200000000000000000005a0001680005bb00000000000000000076a001f8000601000000000000000000208000f00004eb80000000000000000022c8006000048380000000000000000072000168005a21000000000000000000a92a01f80060010000000000000000008fc800f0004e838000000000000000004a2c80600048038000000000000000001320016805a201000000000000000000b292a1f8060001000000000000000000e6fc80f004e80380000000000000000043a2c86004800380000000000000000047b201685a2001000000000000000000e7a92bf8600001000000000000000000e36fc8f04e8003800000000000000000463a2ce0480003800000000000000000407b2005a20001000000000000000000e07a92b6000001000000000000000000e036fca4e800038000000000000000004063a2dc8c00038000000000000000004007b202180001000000000000000000e007a93e3c0001000000000000000000e0036fd33c000380000000000000000040063b7638c00380000000000000000040007a10cd8001000000000000000000e0007bae8bc001000000000000000000e000343f1bc00380000000000000000040006d790b8c03800000000000000000466678ec06d801000000000000000000733332ee02bc0100000000000000000017fff891e1bc0380000000000000000087fff89640b8c3800000000000000000e3333b90206d8100000000000000000046666039a02bc1000000000000000000400022d09e1bc3800000000000000000e0000902a40b8f800000000000000000e000b9000206d9000000000000000000400003009a02bd00000000000000000040022d0009e1bf800000000000000000e00090002a40bb800000000000000000e00b900000206d0000000000000000004000300009a0290000000000000000004022d000009e18800000000000000000e009000002a40a800000000000000000e0b9000000020700000000000000000040030000009a02000000000000000000422d00000009e2000000000000000000e0900000002a47000000000000000000eb900000000027000000000000000000403000000009a20000000000000000006ed00000000082000000000000000000020000000002b70000000000000000017c00000000002d000000000000000001c66660000000a800000000000000000093fffc0000000a000000000000000000666665999999a9000000000000000000000003ffffffed000000000000000000000001999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B7 : Nat :=
  0x60000000000000000000000000000000f333333cccccccc000000000000000016fffffcfffffff2000000000000000012b33330ccccccc700000000000000000a0000168000059f000000000000000008a0001f8000060200000000000000001c80000f000004ec00000000000000001ec800060000048400000000000000000a00001680005a2e0000000000000000092a001f8000600e00000000000000001fc8000f00004e8400000000000000002a2c8006000048040000000000000000232000168005a20e00000000000000001292a01f8006000e000000000000000016fc800f0004e80400000000000000003ba2c8060004800400000000000000003fb20016805a200e000000000000000017a92a1f8060000e0000000000000000136fc80f004e800400000000000000003e3a2c86004800040000000000000000387b201685a2000e0000000000000000107a92bf8600000e00000000000000001036fc8f04e8000400000000000000003863a2ce0480000400000000000000003807b2005a20000e00000000000000001007a92b6000000e000000000000000010036fca4e800004000000000000000038063a2dc8c00004000000000000000038007b202180000e000000000000000010007a93e3c0000e0000000000000000100036fd33c000040000000000000000380063b7638c00040000000000000000380007a10cd8000e0000000000000000100007bae8bc000e000000000000000010000343f1bc00040000000000000000380006d790b8c00400000000000000003e66678ec06d800e00000000000000002333332ee02bc00e000000000000000027ffff891e1bc004000000000000000017ffff89640b8c040000000000000000133333b90206d80e00000000000000003e6666039a02bc0e00000000000000003800022d09e1bc040000000000000000100000902a40b8c4000000000000000010000b9000206d8e00000000000000003800003009a02bce0000000000000000380022d0009e1bc400000000000000001000090002a40b8400000000000000001000b900000206ce000000000000000038000300009a029a000000000000000038022d000009e190000000000000000010009000002a40a40000000000000000100b9000000020620000000000000000380030000009a02a00000000000000003822d00000009e1c0000000000000000100900000002a408000000000000000010b900000000020800000000000000003803000000009a1c00000000000000003a2d0000000009fc00000000000000001090000000002a4800000000000000001b90000000000028000000000000000020300000000009bc00000000000000007cd000000000009c0000000000000000700000000000028800000000000000002400000000000028000000000000000019666666666666a4000000000000000003ffffffffffffb4000000000000000000666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B8 : Nat :=
  0x1800000000000000000000000000000030cccccc3333333300000000000000005bfffff9ffffffe480000000000000004accccc933333331c000000000000000280000030000001f40000000000000000a8000000000002000000000000000005a000016800005bb000000000000000076a0001f8000060100000000000000002080000f000004eb800000000000000022c800060000048380000000000000007200001680005a210000000000000000a92a001f8000600100000000000000008fc8000f00004e8380000000000000004a2c8006000048038000000000000000132000168005a2010000000000000000b292a01f800600010000000000000000e6fc800f0004e803800000000000000043a2c80600048003800000000000000047b20016805a20010000000000000000e7a92a1f806000010000000000000000e36fc80f004e80038000000000000000463a2c86004800038000000000000000407b201685a200010000000000000000e07a92bf860000010000000000000000e036fc8f04e8000380000000000000004063a2ce0480000380000000000000004007b2005a2000010000000000000000e007a92b600000010000000000000000e0036fca4e800003800000000000000040063a2dc8c00003800000000000000040007b20218000010000000000000000e0007a93e3c000010000000000000000e00036fd33c000038000000000000000400063b7638c00038000000000000000400007a10cd800010000000000000000e00007bae8bc00010000000000000000e0000343f1bc00038000000000000001400006d790b8c0038000000000000000e666678ec06d800100000000000000023333332ee02bc00100000000000000027fffff891e1bc00380000000000000017fffff89640b8c038000000000000001333333b90206d8010000000000000003e66666039a02bc0100000000000000038000022d09e1bc038000000000000001000000902a40b8c3800000000000000100000b9000206d8100000000000000038000003009a02bc10000000000000003800022d0009e1bc380000000000000010000090002a40b8f80000000000000010000b900000206d9000000000000000380000300009a02bd000000000000000380022d000009e1bf800000000000000100009000002a40bb8000000000000001000b90000000206d0000000000000003800030000009a02900000000000000038022d00000009e188000000000000001000900000002a40a800000000000000100b900000000020700000000000000038003000000009a020000000000000003822d0000000009e200000000000000010090000000002a4700000000000000010b90000000000027000000000000000380300000000009a20000000000000003a2d0000000000082000000000000000109000000000002b70000000000000001b90000000000002d000000000000000203000000000000a80000000000000007cd0000000000000a000000000000000719999999999999a900000000000000027fffffffffffffed000000000000000199999999999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def E1 : Nat :=
  0x1800000000000000000000000000000030ccccccc333333333000000000000005bffffff9fffffffe4800000000000004acccccc9333333331c000000000000028000000300000001f400000000000000a8000000000000020000000000000005a00000168000005bb0000000000000076a00001f8000006010000000000000020800000f0000004eb8000000000000022c80000600000048380000000000000720000016800005a2100000000000000a92a0001f800006001000000000000008fc80000f000004e83800000000000004a2c800060000048038000000000000013200001680005a20100000000000000b292a001f80006000100000000000000e6fc8000f00004e8038000000000000043a2c80060000480038000000000000047b2000168005a200100000000000000e7a92a01f80060000100000000000000e36fc800f0004e800380000000000000463a2c80600048000380000000000000407b20016805a2000100000000000000e07a92a1f80600000100000000000000e036fc80f004e80003800000000000004063a2c86004800003800000000000004007b201685a20000100000000000000e007a92bf86000000100000000000000e0036fc8f04e8000038000000000000040063a2ce0480000038000000000000040007b2005a200000100000000000000e0007a92b60000000100000000000000e00036fca4e800000380000000000000400063a2dc8c00000380000000000000400007b2021800000100000000000000e00007a93e3c00000100000000000000e000036fd33c000003800000000000004000063b7638c00003800000000000004000007a10cd80000100000000000000e000007bae8bc0000100000000000000e00000343f1bc00003800000000000014000006d790b8c000380000000000000e6666678ec06d800010000000000000233333332ee02bc0001000000000000027ffffff891e1bc0003800000000000017ffffff89640b8c003800000000000013333333b90206d800100000000000003e666666039a02bc0010000000000000380000022d09e1bc003800000000000010000000902a40b8c0380000000000001000000b9000206d8010000000000000380000003009a02bc01000000000000038000022d0009e1bc038000000000000100000090002a40b8c38000000000000100000b900000206d8100000000000003800000300009a02bc100000000000003800022d000009e1bc380000000000001000009000002a40b8f800000000000010000b90000000206d9000000000000038000030000009a02bd0000000000000380022d00000009e1bf800000000000010000900000002a40bb80000000000001000b9000000000206d0000000000000380003000000009a029000000000000038022d0000000009e188000000000000100090000000002a40a8000000000000100b90000000000020700000000000003800300000000009a0200000000000003822d000000000009e200000000000001009000000000002a47000000000000010b9000000000000027000000000000038030000000000009a200000000000003a2d000000000000082000000000000010900000000000002b700000000000001b9000000000000002d000000000000020300000000000000a800000000000007cd000000000000000a000000000000071999999999999999a9000000000000027fffffffffffffffed000000000000019999999999999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- squares visited during double lap 0 -/
def Vis : Nat :=
  0x1800000000000000000000000000000038ccccccc333333333000000000000007fffffffdffffffff7800000000000007fffffffffffffffffc00000000000003fffffffffffffffffc00000000000001fffffffffffffffff000000000000007fffffffffffffffff000000000000007fcccccdfb333337ff000000000000003fc00000e0000007ff800000000000003fe0000060000007ff800000000000007fe00000000000019f00000000000000efc00000000000001f00000000000000ffc00000000000003f8000000000000078000000000000003f800000000000003c000000000000001f00000000000000fc000000000000001f00000000000000fe000000000000003f800000000000007f000000000000003f800000000000007f800000000000001f00000000000000ff800000000000001f00000000000000ff000000000000003f800000000000007e000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000017c000000000000003f80000000000001f8000000000000001f00000000000003f0000000000000001f00000000000003f8000000000000003f80000000000001f8000000000000003f80000000000001f0000000000000001f00000000000003f8000000000000001f00000000000003f8000000000000003f80000000000001f0000000000000003f80000000000001f0000000000000001f00000000000003f8000000000000001f00000000000003f8000000000000003f80000000000001f0000000000000003f80000000000001f0000000000000001f00000000000003f8000000000000001f00000000000003f8000000000000003f80000000000001f0000000000000003f80000000000001f0000000000000001f00000000000003f8000000000000003f00000000000003f8000000000000003f80000000000001f0000000000000001f80000000000001f0000000000000001f00000000000003f8000000000000000f00000000000003f8000000000000003f80000000000001f0000000000000007b80000000000001f0000000000000007f00000000000003f8000000000000003e00000000000003f800000000000001fe00000000000001f000000000000001ff00000000000001f000000000000003ff00000000000003f000000000000003fe00000000000003de00000000000001fe00000000000001ff99999999999999ff00000000000001ffffffffffffffffff00000000000003fffffffffffffffffc00000000000007fffffffffffffffffe00000000000007ffffffffffffffffff00000000000003ffffffffffffffffff0000000000000199999999999999998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def isAt (N p d : Nat) (N' p' d' : Nat) : Bool := Nat.beq N' N && (Nat.beq p' p && Nat.beq d' d)

def C1 : Nat :=
  0x180000000000000000000000000000003ccccccc3333333300000000000000005bfffff9ffffffe480000000000000007accccc933333331c000000000000000280000030000001f4000000000000000ac800000000000200000000000000000e4000016800005bb0000000000000000bea0001f800006010000000000000001cc80000f000004eb8000000000000002a2c800060000048380000000000000023200001680005a210000000000000001292a001f8000600100000000000000016fc8000f00004e838000000000000003ba2c8006000048038000000000000003fb2000168005a20100000000000000017a92a01f80060001000000000000000136fc800f0004e8038000000000000003e3a2c80600048003800000000000000387b20016805a2001000000000000000107a92a1f806000010000000000000001036fc80f004e80038000000000000003863a2c86004800038000000000000003807b201685a200010000000000000001007a92bf8600000100000000000000010036fc8f04e8000380000000000000038063a2ce0480000380000000000000038007b2005a20000100000000000000010007a92b60000001000000000000000100036fca4e800003800000000000000380063a2dc8c00003800000000000000380007b2021800001000000000000000100007a93e3c000010000000000000001000036fd33c000038000000000000003800063b7638c00038000000000000003800007a10cd800010000000000000001000007bae8bc0001000000000000000100000343f1bc00038000000000000003800006d790b8c0038000000000000003e666678ec06d800100000000000000023333332ee02bc00100000000000000027fffff891e1bc00380000000000000017fffff89640b8c038000000000000001333333b90206d8010000000000000003e66666039a02bc0100000000000000038000022d09e1bc038000000000000001000000902a40b8c3800000000000000100000b9000206d8100000000000000038000003009a02bc10000000000000003800022d0009e1bc380000000000000010000090002a40b8f80000000000000010000b900000206d9000000000000000380000300009a02bd000000000000000380022d000009e1bf800000000000000100009000002a40bb8000000000000001000b90000000206d0000000000000003800030000009a02900000000000000038022d00000009e188000000000000001000900000002a40a800000000000000100b900000000020700000000000000038003000000009a020000000000000003822d0000000009e200000000000000010090000000002a4700000000000000010b90000000000027000000000000000380300000000009a20000000000000003a2d0000000000082000000000000000109000000000002b70000000000000001b90000000000002d000000000000000203000000000000a80000000000000007cd0000000000000a000000000000000719999999999999a900000000000000027fffffffffffffed000000000000000199999999999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U1 : Nat :=
  0xc0000000000000000000000000000000c0000000000000000000000000000003c0000000000000000000000000000003c000000000000000000000000000000fe000000000000000000000000000000fe000000000000000000000000000000ec000000000000000000000000000001ec00000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001c0000000000000000000000000000001e0000000000000000000000000000003f0000000000000000000000000000003f8000000000000000000000000000001f8000000000000000000000000000001f0000000000000000000000000000003e0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c00000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C2 : Nat :=
  0x60000000000000000000000000000000f33333300000000000000000000000016ffffffe0000000000000000000000012b333334333333330000000000000000a0000002ffffffe480000000000000008a00000233333331c000000000000001c80000030000001f4000000000000001ec800006000000200000000000000000a0000016800005bb000000000000000092a0001f800006010000000000000001fc80000f000004eb8000000000000002a2c800060000048380000000000000023200001680005a210000000000000001292a001f8000600100000000000000016fc8000f00004e838000000000000003ba2c8006000048038000000000000003fb2000168005a20100000000000000017a92a01f80060001000000000000000136fc800f0004e8038000000000000003e3a2c80600048003800000000000000387b20016805a2001000000000000000107a92a1f806000010000000000000001036fc80f004e80038000000000000003863a2c86004800038000000000000003807b201685a200010000000000000001007a92bf8600000100000000000000010036fc8f04e8000380000000000000038063a2ce0480000380000000000000038007b2005a20000100000000000000010007a92b60000001000000000000000100036fca4e800003800000000000000380063a2dc8c00003800000000000000380007b2021800001000000000000000100007a93e3c000010000000000000001000036fd33c000038000000000000003800063b7638c00038000000000000003800007a10cd800010000000000000001000007bae8bc0001000000000000000100000343f1bc00038000000000000003800006d790b8c0038000000000000003e666678ec06d800100000000000000023333332ee02bc00100000000000000027fffff891e1bc00380000000000000017fffff89640b8c038000000000000001333333b90206d8010000000000000003e66666039a02bc0100000000000000038000022d09e1bc038000000000000001000000902a40b8c3800000000000000100000b9000206d8100000000000000038000003009a02bc10000000000000003800022d0009e1bc380000000000000010000090002a40b8f80000000000000010000b900000206d9000000000000000380000300009a02bd000000000000000380022d000009e1bf800000000000000100009000002a40bb8000000000000001000b90000000206d0000000000000003800030000009a02900000000000000038022d00000009e188000000000000001000900000002a40a800000000000000100b900000000020700000000000000038003000000009a020000000000000003822d0000000009e200000000000000010090000000002a4700000000000000010b90000000000027000000000000000380300000000009a20000000000000003a2d0000000000082000000000000000109000000000002b70000000000000001b90000000000002d000000000000000203000000000000a80000000000000007cd0000000000000a000000000000000719999999999999a900000000000000027fffffffffffffed000000000000000199999999999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U2 : Nat :=
  0x60000000000000000000000000000000f3333330000000000000000000000001f7fffffe000000000000000000000001fffffffe000000000000000000000000ffffffff000000000000000000000000fccccccf000000000000000000000001fc000006000000000000000000000001fe000006000000000000000000000000fe000000000000000000000000000000fc000000000000000000000000000001fc00000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001c0000000000000000000000000000001e0000000000000000000000000000003f0000000000000000000000000000003f8000000000000000000000000000001f8000000000000000000000000000001f0000000000000000000000000000003e0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c00000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C3 : Nat :=
  0x60000000000000000000000000000000f3333333cccccccc00000000000000016ffffffcfffffff800000000000000012b333330cccccccf0000000000000000a00000168000005e80000000000000008a00001f80000073c000000000000001c800000f0000005fc000000000000001ec800006000000488000000000000000a0000016800005a3000000000000000092a0001f800006010000000000000001fc80000f000004eb8000000000000002a2c800060000048380000000000000023200001680005a210000000000000001292a001f8000600100000000000000016fc8000f00004e838000000000000003ba2c8006000048038000000000000003fb2000168005a20100000000000000017a92a01f80060001000000000000000136fc800f0004e8038000000000000003e3a2c80600048003800000000000000387b20016805a2001000000000000000107a92a1f806000010000000000000001036fc80f004e80038000000000000003863a2c86004800038000000000000003807b201685a200010000000000000001007a92bf8600000100000000000000010036fc8f04e8000380000000000000038063a2ce0480000380000000000000038007b2005a20000100000000000000010007a92b60000001000000000000000100036fca4e800003800000000000000380063a2dc8c00003800000000000000380007b2021800001000000000000000100007a93e3c000010000000000000001000036fd33c000038000000000000003800063b7638c00038000000000000003800007a10cd800010000000000000001000007bae8bc0001000000000000000100000343f1bc00038000000000000003800006d790b8c0038000000000000003e666678ec06d800100000000000000023333332ee02bc00100000000000000027fffff891e1bc00380000000000000017fffff89640b8c038000000000000001333333b90206d8010000000000000003e66666039a02bc0100000000000000038000022d09e1bc038000000000000001000000902a40b8c3800000000000000100000b9000206d8100000000000000038000003009a02bc10000000000000003800022d0009e1bc380000000000000010000090002a40b8f80000000000000010000b900000206d9000000000000000380000300009a02bd000000000000000380022d000009e1bf800000000000000100009000002a40bb8000000000000001000b90000000206d0000000000000003800030000009a02900000000000000038022d00000009e188000000000000001000900000002a40a800000000000000100b900000000020700000000000000038003000000009a020000000000000003822d0000000009e200000000000000010090000000002a4700000000000000010b90000000000027000000000000000380300000000009a20000000000000003a2d0000000000082000000000000000109000000000002b70000000000000001b90000000000002d000000000000000203000000000000a80000000000000007cd0000000000000a000000000000000719999999999999a900000000000000027fffffffffffffed000000000000000199999999999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U3 : Nat :=
  0x60000000000000000000000000000000f3333333cccccccc0000000000000001f7fffffffffffffc0000000000000001fffffffffffffffc0000000000000000fffffffffffffffe0000000000000000fcccccdfb333337e0000000000000001fc00000e0000007f8000000000000001fe0000060000007f8000000000000000fe000000000000180000000000000000fc000000000000000000000000000001fc00000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001c0000000000000000000000000000001e0000000000000000000000000000003f0000000000000000000000000000003f8000000000000000000000000000001f8000000000000000000000000000001f0000000000000000000000000000003e0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c00000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C4 : Nat :=
  0x60000000000000000000000000000000f3333333ccccccccc0000000000000016ffffffcffffffff20000000000000012b333330cccccccc7000000000000000a000001680000059f0000000000000008a00001f800000602000000000000001c800000f0000004ec000000000000001ec800006000000484000000000000000a0000016800005a2e00000000000000092a0001f80000600e000000000000001fc80000f000004e84000000000000002a2c800060000048040000000000000023200001680005a20e000000000000001292a001f80006000e0000000000000016fc8000f00004e804000000000000003ba2c8006000048004000000000000003fb2000168005a200e0000000000000017a92a01f80060000e00000000000000136fc800f0004e8004000000000000003e3a2c80600048000400000000000000387b20016805a2000e00000000000000107a92a1f80600000e000000000000001036fc80f004e80004000000000000003863a2c86004800004000000000000003807b201685a20000e000000000000001007a92bf86000000e0000000000000010036fc8f04e8000040000000000000038063a2ce0480000040000000000000038007b2005a200000e0000000000000010007a92b60000000e00000000000000100036fca4e800000400000000000000380063a2dc8c00000400000000000000380007b2021800000e00000000000000100007a93e3c00000e000000000000001000036fd33c000004000000000000003800063b7638c00004000000000000003800007a10cd80000e000000000000001000007bae8bc0001200000000000000100000343f1bc00038000000000000003800006d790b8c0038000000000000003e666678ec06d800100000000000000023333332ee02bc00100000000000000027fffff891e1bc00380000000000000017fffff89640b8c038000000000000001333333b90206d8010000000000000003e66666039a02bc0100000000000000038000022d09e1bc038000000000000001000000902a40b8c3800000000000000100000b9000206d8100000000000000038000003009a02bc10000000000000003800022d0009e1bc380000000000000010000090002a40b8f80000000000000010000b900000206d9000000000000000380000300009a02bd000000000000000380022d000009e1bf800000000000000100009000002a40bb8000000000000001000b90000000206d0000000000000003800030000009a02900000000000000038022d00000009e188000000000000001000900000002a40a800000000000000100b900000000020700000000000000038003000000009a020000000000000003822d0000000009e200000000000000010090000000002a4700000000000000010b90000000000027000000000000000380300000000009a20000000000000003a2d0000000000082000000000000000109000000000002b70000000000000001b90000000000002d000000000000000203000000000000a80000000000000007cd0000000000000a000000000000000719999999999999a900000000000000027fffffffffffffed000000000000000199999999999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U4 : Nat :=
  0x60000000000000000000000000000000f3333333ccccccccc000000000000001f7ffffffffffffffe000000000000001fffffffffffffffff000000000000000fffffffffffffffff000000000000000fcccccdfb333337fe000000000000001fc00000e0000007f8000000000000001fe0000060000007fc000000000000000fe00000000000019e000000000000000fc00000000000001e000000000000001fc00000000000003c0000000000000038000000000000003c000000000000003c000000000000001e000000000000001c000000000000001e000000000000001e000000000000003c000000000000003f000000000000003c000000000000003f800000000000001e000000000000001f800000000000001e000000000000001f000000000000003c000000000000003e000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e0000000000000006000000000000001e0000000000000000000000000000003c00000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C5 : Nat :=
  0x60000000000000000000000000000000f3333333ccccccccc0000000000000016ffffffcffffffff20000000000000012b333330cccccccc7000000000000000a000001680000059f0000000000000008a00001f800000602000000000000001c800000f0000004ec000000000000001ec800006000000484000000000000000a0000016800005a2e00000000000000092a0001f80000600e000000000000001fc80000f000004e84000000000000002a2c800060000048040000000000000023200001680005a20e000000000000001292a001f80006000e0000000000000016fc8000f00004e804000000000000003ba2c8006000048004000000000000003fb2000168005a200e0000000000000017a92a01f80060000e00000000000000136fc800f0004e8004000000000000003e3a2c80600048000400000000000000387b20016805a2000e00000000000000107a92a1f80600000e000000000000001036fc80f004e80004000000000000003863a2c86004800004000000000000003807b201685a20000e000000000000001007a92bf86000000e0000000000000010036fc8f04e8000040000000000000038063a2ce0480000040000000000000038007b2005a200000e0000000000000010007a92b60000000e00000000000000100036fca4e800000400000000000000380063a2dc8c00000400000000000000380007b2021800000e00000000000000100007a93e3c00000e000000000000001000036fd33c000004000000000000003800063b7638c00004000000000000003800007a10cd80000e000000000000001000007bae8bc0000e00000000000000100000343f1bc00004000000000000003800006d790b8c0004000000000000003e666678ec06d8000e0000000000000023333332ee02bc000e0000000000000027fffff891e1bc00040000000000000017fffff89640b8c004000000000000001333333b90206d800e000000000000003e66666039a02bc00e0000000000000038000022d09e1bc004000000000000001000000902a40b8c0400000000000000100000b9000206d80e0000000000000038000003009a02bc0e000000000000003800022d0009e1bc040000000000000010000090002a40b8c40000000000000010000b900000206d8e00000000000000380000300009a02bce00000000000000380022d000009e1bc400000000000000100009000002a40b84000000000000001000b90000000206ce000000000000003800030000009a029a0000000000000038022d00000009e190000000000000001000900000002a40a400000000000000100b900000000020620000000000000038003000000009a02a000000000000003822d0000000009e1c0000000000000010090000000002a4080000000000000010b90000000000020800000000000000380300000000009a1c000000000000003a2d000000000009fc00000000000000109000000000002a48000000000000001b90000000000000e8000000000000002030000000000009bc000000000000007cd00000000000009c00000000000000719999999999999ae80000000000000027fffffffffffffee0000000000000001999999999999999f0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U5 : Nat :=
  0x60000000000000000000000000000000f3333333ccccccccc000000000000001f7ffffffffffffffe000000000000001fffffffffffffffff000000000000000fffffffffffffffff000000000000000fcccccdfb333337fe000000000000001fc00000e0000007f8000000000000001fe0000060000007fc000000000000000fe00000000000019e000000000000000fc00000000000001e000000000000001fc00000000000003c0000000000000038000000000000003c000000000000003c000000000000001e000000000000001c000000000000001e000000000000001e000000000000003c000000000000003f000000000000003c000000000000003f800000000000001e000000000000001f800000000000001e000000000000001f000000000000003c000000000000003e000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c0000000000000030000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000000e000000000000000000000000000000180000000000000000000000000000001c0000000000000000000000000000001e0000000000000000000000000000000e0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c000000000000000000000000000001fc000000000000000000000000000001f8000000000000000000000000000003f8000000000000000000000000000003fc000000000000000000000000000001fc000000000000000000000000000001f8000000000000000000000000000001b00000000000000000000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C6 : Nat :=
  0x60000000000000000000000000000000f3333333ccccccccc0000000000000016ffffffcffffffff20000000000000012b333330cccccccc7000000000000000a000001680000059f0000000000000008a00001f800000602000000000000001c800000f0000004ec000000000000001ec800006000000484000000000000000a0000016800005a2e00000000000000092a0001f80000600e000000000000001fc80000f000004e84000000000000002a2c800060000048040000000000000023200001680005a20e000000000000001292a001f80006000e0000000000000016fc8000f00004e804000000000000003ba2c8006000048004000000000000003fb2000168005a200e0000000000000017a92a01f80060000e00000000000000136fc800f0004e8004000000000000003e3a2c80600048000400000000000000387b20016805a2000e00000000000000107a92a1f80600000e000000000000001036fc80f004e80004000000000000003863a2c86004800004000000000000003807b201685a20000e000000000000001007a92bf86000000e0000000000000010036fc8f04e8000040000000000000038063a2ce0480000040000000000000038007b2005a200000e0000000000000010007a92b60000000e00000000000000100036fca4e800000400000000000000380063a2dc8c00000400000000000000380007b2021800000e00000000000000100007a93e3c00000e000000000000001000036fd33c000004000000000000003800063b7638c00004000000000000003800007a10cd80000e000000000000001000007bae8bc0000e00000000000000100000343f1bc00004000000000000003800006d790b8c0004000000000000003e666678ec06d8000e0000000000000023333332ee02bc000e0000000000000027fffff891e1bc00040000000000000017fffff89640b8c004000000000000001333333b90206d800e000000000000003e66666039a02bc00e0000000000000038000022d09e1bc004000000000000001000000902a40b8c0400000000000000100000b9000206d80e0000000000000038000003009a02bc0e000000000000003800022d0009e1bc040000000000000010000090002a40b8c40000000000000010000b900000206d8e00000000000000380000300009a02bce00000000000000380022d000009e1bc400000000000000100009000002a40b84000000000000001000b90000000206ce000000000000003800030000009a029a0000000000000038022d00000009e190000000000000001000900000002a40a400000000000000100b900000000020620000000000000038003000000009a02a000000000000003822d0000000009e1c0000000000000010090000000002a4080000000000000010b90000000000020800000000000000380300000000009a1c000000000000003a2d000000000009fc00000000000000109000000000002a48000000000000001b9000000000000028000000000000002030000000000009bc000000000000007cd00000000000009c000000000000007199999880000002880000000000000027fffffe8000000028000000000000001999999966666666a40000000000000000000000ffffffffb4000000000000000000000066666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U6 : Nat :=
  0x60000000000000000000000000000000f3333333ccccccccc000000000000001f7ffffffffffffffe000000000000001fffffffffffffffff000000000000000fffffffffffffffff000000000000000fcccccdfb333337fe000000000000001fc00000e0000007f8000000000000001fe0000060000007fc000000000000000fe00000000000019e000000000000000fc00000000000001e000000000000001fc00000000000003c0000000000000038000000000000003c000000000000003c000000000000001e000000000000001c000000000000001e000000000000001e000000000000003c000000000000003f000000000000003c000000000000003f800000000000001e000000000000001f800000000000001e000000000000001f000000000000003c000000000000003e000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c0000000000000030000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000000e000000000000000000000000000000180000000000000000000000000000001c0000000000000000000000000000001e0000000000000000000000000000000e0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c000000000000000000000000000001fc000000000000000000000000000001f8000000000000000000000000000003f8000000000000000000000000000003fc000000000000000000000000000001fc000000000000000000000119999999f80000000000000000000001fffffffff80000000000000000000000fffffffffc0000000000000000000000ffffffff7c000000000000000000000066666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C7 : Nat :=
  0x60000000000000000000000000000000f3333333ccccccccc0000000000000016ffffffcffffffff20000000000000012b333330cccccccc7000000000000000a000001680000059f0000000000000008a00001f800000602000000000000001c800000f0000004ec000000000000001ec800006000000484000000000000000a0000016800005a2e00000000000000092a0001f80000600e000000000000001fc80000f000004e84000000000000002a2c800060000048040000000000000023200001680005a20e000000000000001292a001f80006000e0000000000000016fc8000f00004e804000000000000003ba2c8006000048004000000000000003fb2000168005a200e0000000000000017a92a01f80060000e00000000000000136fc800f0004e8004000000000000003e3a2c80600048000400000000000000387b20016805a2000e00000000000000107a92a1f80600000e000000000000001036fc80f004e80004000000000000003863a2c86004800004000000000000003807b201685a20000e000000000000001007a92bf86000000e0000000000000010036fc8f04e8000040000000000000038063a2ce0480000040000000000000038007b2005a200000e0000000000000010007a92b60000000e00000000000000100036fca4e800000400000000000000380063a2dc8c00000400000000000000380007b2021800000e00000000000000100007a93e3c00000e000000000000001000036fd33c000004000000000000003800063b7638c00004000000000000003800007a10cd80000e000000000000001000007bae8bc0000e00000000000000100000343f1bc00004000000000000003800006d790b8c0004000000000000003e666678ec06d8000e0000000000000023333332ee02bc000e0000000000000027fffff891e1bc00040000000000000017fffff89640b8c004000000000000001333333b90206d800e000000000000003e66666039a02bc00e0000000000000038000022d09e1bc004000000000000001000000902a40b8c0400000000000000100000b9000206d80e0000000000000038000003009a02bc0e000000000000003800022d0009e1bc040000000000000010000090002a40b8c40000000000000010000b900000206d8e00000000000000380000300009a02bce00000000000000380022d000009e1bc400000000000000100009000002a40b84000000000000001000b90000000206ce000000000000003800030000009a029a0000000000000038022d00000009e190000000000000001000900000002a40a400000000000000100b900000000020620000000000000038003000000009a02a000000000000006822d0000000009e1c00000000000000c0090000000002a40800000000000000e0b90000000000020800000000000000400300000000009a1c00000000000000422d000000000009fc00000000000000e09000000000002a4800000000000000eb9000000000000028000000000000004030000000000009bc000000000000006ed00000000000009c00000000000000020000000000000288000000000000017c000000000000002800000000000001c666666666666666a40000000000000093ffffffffffffffb4000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U7 : Nat :=
  0x60000000000000000000000000000000f3333333ccccccccc000000000000001f7ffffffffffffffe000000000000001fffffffffffffffff000000000000000fffffffffffffffff000000000000000fcccccdfb333337fe000000000000001fc00000e0000007f8000000000000001fe0000060000007fc000000000000000fe00000000000019e000000000000000fc00000000000001e000000000000001fc00000000000003c0000000000000038000000000000003c000000000000003c000000000000001e000000000000001c000000000000001e000000000000001e000000000000003c000000000000003f000000000000003c000000000000003f800000000000001e000000000000001f800000000000001e000000000000001f000000000000003c000000000000003e000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c000000000000003c000000000000001e000000000000001e000000000000001e000000000000001e000000000000003c000000000000003c000000000000003c0000000000000030000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000000e000000000000000000000000000000180000000000000000000000000000001c0000000000000000000000000000001e0000000000000000000000000000000e0000000000000070000000000000003c00000000000000f0000000000000007800000000000000f000000000000000780000000000000078000000000000003c000000000000007800000000000001fc00000000000000f000000000000001f800000000000000f000000000000003f8000000000000007000000000000003fc000000000000001e00000000000001fc000000000000007f99999999999999f800000000000001fbfffffffffffffff800000000000001fffffffffffffffffc00000000000000f7ffffffffffffff7c000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C8 : Nat :=
  0x60000000000000000000000000000000f3333333ccccccccc0000000000000016ffffffcffffffff20000000000000012b333330cccccccc7000000000000000a000001680000059f0000000000000008a00001f800000602000000000000001c800000f0000004ec000000000000001ec800006000000484000000000000000a0000016800005a2e00000000000000092a0001f80000600e000000000000001fc80000f000004e84000000000000002a2c800060000048040000000000000023200001680005a20e000000000000001292a001f80006000e0000000000000016fc8000f00004e804000000000000003ba2c8006000048004000000000000003fb2000168005a200e0000000000000017a92a01f80060000e00000000000000136fc800f0004e8004000000000000003e3a2c80600048000400000000000000387b20016805a2000e00000000000000507a92a1f80600000e000000000000002036fc80f004e80004000000000000004063a2c86004800004000000000000004007b201685a20000e00000000000000e007a92bf86000000e00000000000000e0036fc8f04e8000040000000000000040063a2ce0480000040000000000000040007b2005a200000e00000000000000e0007a92b60000000e00000000000000e00036fca4e800000400000000000000400063a2dc8c00000400000000000000400007b2021800000e00000000000000e00007a93e3c00000e00000000000000e000036fd33c000004000000000000004000063b7638c00004000000000000004000007a10cd80000e00000000000000e000007bae8bc0000e00000000000000e00000343f1bc00004000000000000004000006d790b8c00040000000000000046666678ec06d8000e0000000000000073333332ee02bc000e0000000000000017fffff891e1bc00040000000000000087fffff89640b8c00400000000000000e333333b90206d800e000000000000004666666039a02bc00e0000000000000040000022d09e1bc00400000000000000e000000902a40b8c0400000000000000e00000b9000206d80e0000000000000040000003009a02bc0e000000000000004000022d0009e1bc0400000000000000e0000090002a40b8c400000000000000e0000b900000206d8e00000000000000400000300009a02bce00000000000000400022d000009e1bc400000000000000e00009000002a40b8400000000000000e000b90000000206ce000000000000004000030000009a029a0000000000000040022d00000009e19000000000000000e000900000002a40a400000000000000e00b900000000020620000000000000040003000000009a02a000000000000004022d0000000009e1c00000000000000e0090000000002a40800000000000000e0b90000000000020800000000000000400300000000009a1c00000000000000422d000000000009fc00000000000000e09000000000002a4800000000000000eb9000000000000028000000000000004030000000000009bc000000000000006ed00000000000009c00000000000000020000000000000288000000000000017c000000000000002800000000000001c666666666666666a40000000000000093ffffffffffffffb4000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U8 : Nat :=
  0x60000000000000000000000000000000f3333333ccccccccc000000000000001f7ffffffffffffffe000000000000001fffffffffffffffff000000000000000fffffffffffffffff000000000000000fcccccdfb333337fe000000000000001fc00000e0000007f8000000000000001fe0000060000007fc000000000000000fe00000000000019e000000000000000fc00000000000001e000000000000001fc00000000000003c0000000000000038000000000000003c000000000000003c000000000000001e000000000000001c000000000000001e000000000000001e000000000000003c000000000000003f000000000000003c000000000000003f800000000000001e000000000000001f800000000000001e000000000000001f000000000000003c000000000000003e000000000000003c000000000000003c000000000000001e000000000000005e000000000000001e000000000000007e000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c0000000000000078000000000000001e0000000000000070000000000000001e0000000000000030000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000000e0000000000000078000000000000001800000000000000f0000000000000001c00000000000000f0000000000000001e0000000000000078000000000000000e0000000000000078000000000000003c00000000000000f0000000000000007800000000000000f000000000000000780000000000000078000000000000003c000000000000007800000000000001fc00000000000000f000000000000001f800000000000000f000000000000003f8000000000000007000000000000003fc000000000000001e00000000000001fc000000000000007f99999999999999f800000000000001fbfffffffffffffff800000000000001fffffffffffffffffc00000000000000f7ffffffffffffff7c000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C9 : Nat :=
  0x1800000000000000000000000000000030cccc000000000000000000000000005bffff800000000000000000000000004acccc333ccccccccc000000000000002800007fcffffffff2000000000000000a8000330cccccccc7000000000000005a000001680000059f0000000000000076a00001f8000006020000000000000020800000f0000004ec0000000000000022c80000600000048400000000000000720000016800005a2e00000000000000a92a0001f80000600e000000000000008fc80000f000004e84000000000000004a2c800060000048040000000000000013200001680005a20e00000000000000b292a001f80006000e00000000000000e6fc8000f00004e8040000000000000043a2c80060000480040000000000000047b2000168005a200e00000000000000e7a92a01f80060000e00000000000000e36fc800f0004e800400000000000000463a2c80600048000400000000000000407b20016805a2000e00000000000000e07a92a1f80600000e00000000000000e036fc80f004e80004000000000000004063a2c86004800004000000000000004007b201685a20000e00000000000000e007a92bf86000000e00000000000000e0036fc8f04e8000040000000000000040063a2ce0480000040000000000000040007b2005a200000e00000000000000e0007a92b60000000e00000000000000e00036fca4e800000400000000000000400063a2dc8c00000400000000000000400007b2021800000e00000000000000e00007a93e3c00000e00000000000000e000036fd33c000004000000000000004000063b7638c00004000000000000004000007a10cd80000e00000000000000e000007bae8bc0000e00000000000000e00000343f1bc00004000000000000004000006d790b8c00040000000000000046666678ec06d8000e0000000000000073333332ee02bc000e0000000000000017fffff891e1bc00040000000000000087fffff89640b8c00400000000000000e333333b90206d800e000000000000004666666039a02bc00e0000000000000040000022d09e1bc00400000000000000e000000902a40b8c0400000000000000e00000b9000206d80e0000000000000040000003009a02bc0e000000000000004000022d0009e1bc0400000000000000e0000090002a40b8c400000000000000e0000b900000206d8e00000000000000400000300009a02bce00000000000000400022d000009e1bc400000000000000e00009000002a40b8400000000000000e000b90000000206ce000000000000004000030000009a029a0000000000000040022d00000009e19000000000000000e000900000002a40a400000000000000e00b900000000020620000000000000040003000000009a02a000000000000004022d0000000009e1c00000000000000e0090000000002a40800000000000000e0b90000000000020800000000000000400300000000009a1c00000000000000422d000000000009fc00000000000000e09000000000002a4800000000000000eb9000000000000028000000000000004030000000000009bc000000000000006ed00000000000009c00000000000000020000000000000288000000000000017c000000000000002800000000000001c666666666666666a40000000000000093ffffffffffffffb4000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U9 : Nat :=
  0x1800000000000000000000000000000038cccc000000000000000000000000007fffff800000000000000000000000007fffffb33ccccccccc000000000000003ffffffffffffffffe000000000000001fffffffffffffffff000000000000007fffffffffffffffff000000000000007fcccccdfb333337fe000000000000003fc00000e0000007f8000000000000003fe0000060000007fc000000000000007fe00000000000019e00000000000000efc00000000000001e00000000000000ffc00000000000003c0000000000000078000000000000003c000000000000003c000000000000001e00000000000000fc000000000000001e00000000000000fe000000000000003c000000000000007f000000000000003c000000000000007f800000000000001e00000000000000ff800000000000001e00000000000000ff000000000000003c000000000000007e000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c0000000000000078000000000000001e0000000000000070000000000000001e0000000000000030000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000000e0000000000000078000000000000001800000000000000f0000000000000001c00000000000000f0000000000000001e0000000000000078000000000000000e0000000000000078000000000000003c00000000000000f0000000000000007800000000000000f000000000000000780000000000000078000000000000003c000000000000007800000000000001fc00000000000000f000000000000001f800000000000000f000000000000003f8000000000000007000000000000003fc000000000000001e00000000000001fc000000000000007f99999999999999f800000000000001fbfffffffffffffff800000000000001fffffffffffffffffc00000000000000f7ffffffffffffff7c000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C10 : Nat :=
  0x1800000000000000000000000000000030ccccccc333333300000000000000005bffffff9fffffff80000000000000004acccccc933333334c000000000000002800000030000000b2000000000000000a8000000000000087000000000000005a000001680000059f0000000000000076a00001f8000006020000000000000020800000f0000004ec0000000000000022c80000600000048400000000000000720000016800005a2e00000000000000a92a0001f80000600e000000000000008fc80000f000004e84000000000000004a2c800060000048040000000000000013200001680005a20e00000000000000b292a001f80006000e00000000000000e6fc8000f00004e8040000000000000043a2c80060000480040000000000000047b2000168005a200e00000000000000e7a92a01f80060000e00000000000000e36fc800f0004e800400000000000000463a2c80600048000400000000000000407b20016805a2000e00000000000000e07a92a1f80600000e00000000000000e036fc80f004e80004000000000000004063a2c86004800004000000000000004007b201685a20000e00000000000000e007a92bf86000000e00000000000000e0036fc8f04e8000040000000000000040063a2ce0480000040000000000000040007b2005a200000e00000000000000e0007a92b60000000e00000000000000e00036fca4e800000400000000000000400063a2dc8c00000400000000000000400007b2021800000e00000000000000e00007a93e3c00000e00000000000000e000036fd33c000004000000000000004000063b7638c00004000000000000004000007a10cd80000e00000000000000e000007bae8bc0000e00000000000000e00000343f1bc00004000000000000004000006d790b8c00040000000000000046666678ec06d8000e0000000000000073333332ee02bc000e0000000000000017fffff891e1bc00040000000000000087fffff89640b8c00400000000000000e333333b90206d800e000000000000004666666039a02bc00e0000000000000040000022d09e1bc00400000000000000e000000902a40b8c0400000000000000e00000b9000206d80e0000000000000040000003009a02bc0e000000000000004000022d0009e1bc0400000000000000e0000090002a40b8c400000000000000e0000b900000206d8e00000000000000400000300009a02bce00000000000000400022d000009e1bc400000000000000e00009000002a40b8400000000000000e000b90000000206ce000000000000004000030000009a029a0000000000000040022d00000009e19000000000000000e000900000002a40a400000000000000e00b900000000020620000000000000040003000000009a02a000000000000004022d0000000009e1c00000000000000e0090000000002a40800000000000000e0b90000000000020800000000000000400300000000009a1c00000000000000422d000000000009fc00000000000000e09000000000002a4800000000000000eb9000000000000028000000000000004030000000000009bc000000000000006ed00000000000009c00000000000000020000000000000288000000000000017c000000000000002800000000000001c666666666666666a40000000000000093ffffffffffffffb4000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U10 : Nat :=
  0x1800000000000000000000000000000038ccccccc333333300000000000000007fffffffdfffffff80000000000000007fffffffffffffffcc000000000000003ffffffffffffffffe000000000000001fffffffffffffffff000000000000007fffffffffffffffff000000000000007fcccccdfb333337fe000000000000003fc00000e0000007f8000000000000003fe0000060000007fc000000000000007fe00000000000019e00000000000000efc00000000000001e00000000000000ffc00000000000003c0000000000000078000000000000003c000000000000003c000000000000001e00000000000000fc000000000000001e00000000000000fe000000000000003c000000000000007f000000000000003c000000000000007f800000000000001e00000000000000ff800000000000001e00000000000000ff000000000000003c000000000000007e000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c000000000000007c000000000000001e00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c0000000000000078000000000000001e0000000000000070000000000000001e0000000000000030000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000000e0000000000000078000000000000001800000000000000f0000000000000001c00000000000000f0000000000000001e0000000000000078000000000000000e0000000000000078000000000000003c00000000000000f0000000000000007800000000000000f000000000000000780000000000000078000000000000003c000000000000007800000000000001fc00000000000000f000000000000001f800000000000000f000000000000003f8000000000000007000000000000003fc000000000000001e00000000000001fc000000000000007f99999999999999f800000000000001fbfffffffffffffff800000000000001fffffffffffffffffc00000000000000f7ffffffffffffff7c000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C11 : Nat :=
  0x1800000000000000000000000000000030ccccccc333333333000000000000005bffffff9fffffffe4800000000000004acccccc9333333331c000000000000028000000300000001f400000000000000a8000000000000020000000000000005a00000168000005bb0000000000000076a00001f8000006010000000000000020800000f0000004eb8000000000000022c80000600000048380000000000000720000016800005a2100000000000000a92a0001f800006001000000000000008fc80000f000004e83800000000000004a2c800060000048038000000000000013200001680005a20100000000000000b292a001f80006000100000000000000e6fc8000f00004e8038000000000000043a2c80060000480038000000000000047b2000168005a200100000000000000e7a92a01f80060000100000000000000e36fc800f0004e800380000000000000463a2c80600048000380000000000000407b20016805a2000100000000000000e07a92a1f80600000100000000000000e036fc80f004e80003800000000000004063a2c86004800003800000000000004007b201685a20000100000000000000e007a92bf86000000100000000000000e0036fc8f04e8000038000000000000040063a2ce0480000038000000000000040007b2005a200000100000000000000e0007a92b60000000100000000000000e00036fca4e800000380000000000000400063a2dc8c00000380000000000000400007b2021800000100000000000000e00007a93e3c00000100000000000000e000036fd33c000003800000000000004000063b7638c00001800000000000004000007a10cd80000b00000000000000e000007bae8bc0000e00000000000000e00000343f1bc00004000000000000004000006d790b8c00040000000000000046666678ec06d8000e0000000000000073333332ee02bc000e0000000000000017fffff891e1bc00040000000000000087fffff89640b8c00400000000000000e333333b90206d800e000000000000004666666039a02bc00e0000000000000040000022d09e1bc00400000000000000e000000902a40b8c0400000000000000e00000b9000206d80e0000000000000040000003009a02bc0e000000000000004000022d0009e1bc0400000000000000e0000090002a40b8c400000000000000e0000b900000206d8e00000000000000400000300009a02bce00000000000000400022d000009e1bc400000000000000e00009000002a40b8400000000000000e000b90000000206ce000000000000004000030000009a029a0000000000000040022d00000009e19000000000000000e000900000002a40a400000000000000e00b900000000020620000000000000040003000000009a02a000000000000004022d0000000009e1c00000000000000e0090000000002a40800000000000000e0b90000000000020800000000000000400300000000009a1c00000000000000422d000000000009fc00000000000000e09000000000002a4800000000000000eb9000000000000028000000000000004030000000000009bc000000000000006ed00000000000009c00000000000000020000000000000288000000000000017c000000000000002800000000000001c666666666666666a40000000000000093ffffffffffffffb4000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U11 : Nat :=
  0x1800000000000000000000000000000038ccccccc333333333000000000000007fffffffdffffffff7800000000000007fffffffffffffffffc00000000000003fffffffffffffffffc00000000000001fffffffffffffffff000000000000007fffffffffffffffff000000000000007fcccccdfb333337ff000000000000003fc00000e0000007ff800000000000003fe0000060000007ff800000000000007fe00000000000019f00000000000000efc00000000000001f00000000000000ffc00000000000003f8000000000000078000000000000003f800000000000003c000000000000001f00000000000000fc000000000000001f00000000000000fe000000000000003f800000000000007f000000000000003f800000000000007f800000000000001f00000000000000ff800000000000001f00000000000000ff000000000000003f800000000000007e000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001e00000000000000fe000000000000003c000000000000007c000000000000003c0000000000000078000000000000001e0000000000000070000000000000001e0000000000000030000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000001e0000000000000078000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e0000000000000078000000000000000e0000000000000078000000000000001800000000000000f0000000000000001c00000000000000f0000000000000001e0000000000000078000000000000000e0000000000000078000000000000003c00000000000000f0000000000000007800000000000000f000000000000000780000000000000078000000000000003c000000000000007800000000000001fc00000000000000f000000000000001f800000000000000f000000000000003f8000000000000007000000000000003fc000000000000001e00000000000001fc000000000000007f99999999999999f800000000000001fbfffffffffffffff800000000000001fffffffffffffffffc00000000000000f7ffffffffffffff7c000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C12 : Nat :=
  0x1800000000000000000000000000000030ccccccc333333333000000000000005bffffff9fffffffe4800000000000004acccccc9333333331c000000000000028000000300000001f400000000000000a8000000000000020000000000000005a00000168000005bb0000000000000076a00001f8000006010000000000000020800000f0000004eb8000000000000022c80000600000048380000000000000720000016800005a2100000000000000a92a0001f800006001000000000000008fc80000f000004e83800000000000004a2c800060000048038000000000000013200001680005a20100000000000000b292a001f80006000100000000000000e6fc8000f00004e8038000000000000043a2c80060000480038000000000000047b2000168005a200100000000000000e7a92a01f80060000100000000000000e36fc800f0004e800380000000000000463a2c80600048000380000000000000407b20016805a2000100000000000000e07a92a1f80600000100000000000000e036fc80f004e80003800000000000004063a2c86004800003800000000000004007b201685a20000100000000000000e007a92bf86000000100000000000000e0036fc8f04e8000038000000000000040063a2ce0480000038000000000000040007b2005a200000100000000000000e0007a92b60000000100000000000000e00036fca4e800000380000000000000400063a2dc8c00000380000000000000400007b2021800000100000000000000e00007a93e3c00000100000000000000e000036fd33c000003800000000000004000063b7638c00003800000000000004000007a10cd80000100000000000000e000007bae8bc0000100000000000000e00000343f1bc00003800000000000004000006d790b8c00038000000000000046666678ec06d800010000000000000073333332ee02bc00010000000000000017fffff891e1bc00038000000000000087fffff89640b8c00380000000000000e333333b90206d8001000000000000004666666039a02bc0010000000000000040000022d09e1bc00380000000000000e000000902a40b8c0380000000000000e00000b9000206d8010000000000000040000003009a02bc01000000000000004000022d0009e1bc0380000000000000e0000090002a40b8c380000000000000e0000b900000206d8100000000000000400000300009a02bc100000000000000400022d000009e1bc380000000000000e00009000002a40b8f80000000000000e000b90000000206d9000000000000004000030000009a02bd0000000000000040022d00000009e1bf80000000000000e000900000002a40bb80000000000000e00b9000000000206d0000000000000040003000000009a029000000000000004022d0000000009e1880000000000000e0090000000002a40a80000000000000e0b90000000000020700000000000000400300000000009a0200000000000000422d000000000009e200000000000000e09000000000002a4700000000000000eb9000000000000027000000000000004030000000000009a2000000000000006ed00000000000008200000000000000020000000000000287000000000000017c000000000000002d00000000000001c666666666666666a00000000000000093ffffffffffffffb4000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U12 : Nat :=
  0x1800000000000000000000000000000038ccccccc333333333000000000000007fffffffdffffffff7800000000000007fffffffffffffffffc00000000000003fffffffffffffffffc00000000000001fffffffffffffffff000000000000007fffffffffffffffff000000000000007fcccccdfb333337ff000000000000003fc00000e0000007ff800000000000003fe0000060000007ff800000000000007fe00000000000019f00000000000000efc00000000000001f00000000000000ffc00000000000003f8000000000000078000000000000003f800000000000003c000000000000001f00000000000000fc000000000000001f00000000000000fe000000000000003f800000000000007f000000000000003f800000000000007f800000000000001f00000000000000ff800000000000001f00000000000000ff000000000000003f800000000000007e000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f8000000000000078000000000000001f0000000000000070000000000000001f0000000000000030000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000001f0000000000000078000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000001f0000000000000078000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000001f0000000000000078000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000003f0000000000000078000000000000003f80000000000000f0000000000000001f80000000000000f0000000000000001f0000000000000078000000000000000f0000000000000078000000000000003f80000000000000f0000000000000007b80000000000000f0000000000000007f0000000000000078000000000000003e000000000000007800000000000001fe00000000000000f000000000000001ff00000000000000f000000000000003ff000000000000007000000000000003fe000000000000001e00000000000001fe000000000000007f99999999999999ff00000000000001fbffffffffffffffff00000000000001fffffffffffffffffc00000000000000f7ffffffffffffff7c000000000000006666666666666666780000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C13 : Nat :=
  0x1800000000000000000000000000000030ccccccc333333333000000000000005bffffff9fffffffe4800000000000004acccccc9333333331c000000000000028000000300000001f400000000000000a8000000000000020000000000000005a00000168000005bb0000000000000076a00001f8000006010000000000000020800000f0000004eb8000000000000022c80000600000048380000000000000720000016800005a2100000000000000a92a0001f800006001000000000000008fc80000f000004e83800000000000004a2c800060000048038000000000000013200001680005a20100000000000000b292a001f80006000100000000000000e6fc8000f00004e8038000000000000043a2c80060000480038000000000000047b2000168005a200100000000000000e7a92a01f80060000100000000000000e36fc800f0004e800380000000000000463a2c80600048000380000000000000407b20016805a2000100000000000000e07a92a1f80600000100000000000000e036fc80f004e80003800000000000004063a2c86004800003800000000000004007b201685a20000100000000000000e007a92bf86000000100000000000000e0036fc8f04e8000038000000000000040063a2ce0480000038000000000000040007b2005a200000100000000000000e0007a92b60000000100000000000000e00036fca4e800000380000000000000400063a2dc8c00000380000000000000400007b2021800000100000000000000e00007a93e3c00000100000000000000e000036fd33c000003800000000000004000063b7638c00003800000000000004000007a10cd80000100000000000000e000007bae8bc0000100000000000000e00000343f1bc00003800000000000004000006d790b8c00038000000000000046666678ec06d800010000000000000073333332ee02bc00010000000000000017fffff891e1bc00038000000000000087fffff89640b8c00380000000000000e333333b90206d8001000000000000004666666039a02bc0010000000000000040000022d09e1bc00380000000000000e000000902a40b8c0380000000000000e00000b9000206d8010000000000000040000003009a02bc01000000000000004000022d0009e1bc0380000000000000e0000090002a40b8c380000000000000e0000b900000206d8100000000000000400000300009a02bc100000000000000400022d000009e1bc380000000000000e00009000002a40b8f80000000000000e000b90000000206d9000000000000004000030000009a02bd0000000000000040022d00000009e1bf80000000000000e000900000002a40bb80000000000000e00b9000000000206d0000000000000040003000000009a029000000000000004022d0000000009e1880000000000000e0090000000002a40a80000000000000e0b90000000000020700000000000000400300000000009a0200000000000000422d000000000009e200000000000000e09000000000002a4700000000000000eb9000000000000027000000000000004030000000000009a2000000000000006ed000000000000082000000000000000200000000000002b7000000000000017c000000000000002d00000000000001c666666600000000a80000000000000093ffffff000000000a000000000000006666666699999999a900000000000000000000017fffffffed000000000000000000000119999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U13 : Nat :=
  0x1800000000000000000000000000000038ccccccc333333333000000000000007fffffffdffffffff7800000000000007fffffffffffffffffc00000000000003fffffffffffffffffc00000000000001fffffffffffffffff000000000000007fffffffffffffffff000000000000007fcccccdfb333337ff000000000000003fc00000e0000007ff800000000000003fe0000060000007ff800000000000007fe00000000000019f00000000000000efc00000000000001f00000000000000ffc00000000000003f8000000000000078000000000000003f800000000000003c000000000000001f00000000000000fc000000000000001f00000000000000fe000000000000003f800000000000007f000000000000003f800000000000007f800000000000001f00000000000000ff800000000000001f00000000000000ff000000000000003f800000000000007e000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f8000000000000078000000000000001f0000000000000070000000000000001f0000000000000030000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000001f0000000000000078000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000001f0000000000000078000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000001f0000000000000078000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000003f0000000000000078000000000000003f80000000000000f0000000000000001f80000000000000f0000000000000001f0000000000000078000000000000000f0000000000000078000000000000003f80000000000000f0000000000000007b80000000000000f0000000000000007f0000000000000078000000000000003e000000000000007800000000000001fe00000000000000f000000000000001ff00000000000000f000000000000003ff000000000000007000000000000003fe000000000000001e00000000000001fe000000000000007f99999999999999ff00000000000001fbffffffffffffffff00000000000001fffffffffffffffffc00000000000000f7fffffffffffffffe0000000000000066666666ffffffffff0000000000000000000001ffffffffff0000000000000000000001199999998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C14 : Nat :=
  0x1800000000000000000000000000000030ccccccc333333333000000000000005bffffff9fffffffe4800000000000004acccccc9333333331c000000000000028000000300000001f400000000000000a8000000000000020000000000000005a00000168000005bb0000000000000076a00001f8000006010000000000000020800000f0000004eb8000000000000022c80000600000048380000000000000720000016800005a2100000000000000a92a0001f800006001000000000000008fc80000f000004e83800000000000004a2c800060000048038000000000000013200001680005a20100000000000000b292a001f80006000100000000000000e6fc8000f00004e8038000000000000043a2c80060000480038000000000000047b2000168005a200100000000000000e7a92a01f80060000100000000000000e36fc800f0004e800380000000000000463a2c80600048000380000000000000407b20016805a2000100000000000000e07a92a1f80600000100000000000000e036fc80f004e80003800000000000004063a2c86004800003800000000000004007b201685a20000100000000000000e007a92bf86000000100000000000000e0036fc8f04e8000038000000000000040063a2ce0480000038000000000000040007b2005a200000100000000000000e0007a92b60000000100000000000000e00036fca4e800000380000000000000400063a2dc8c00000380000000000000400007b2021800000100000000000000e00007a93e3c00000100000000000000e000036fd33c000003800000000000004000063b7638c00003800000000000004000007a10cd80000100000000000000e000007bae8bc0000100000000000000e00000343f1bc00003800000000000004000006d790b8c00038000000000000046666678ec06d800010000000000000073333332ee02bc00010000000000000017fffff891e1bc00038000000000000087fffff89640b8c00380000000000000e333333b90206d8001000000000000004666666039a02bc0010000000000000040000022d09e1bc00380000000000000e000000902a40b8c0380000000000000e00000b9000206d8010000000000000040000003009a02bc01000000000000004000022d0009e1bc0380000000000000e0000090002a40b8c380000000000000e0000b900000206d8100000000000000400000300009a02bc100000000000000400022d000009e1bc380000000000000e00009000002a40b8f80000000000000e000b90000000206d9000000000000004000030000009a02bd0000000000000040022d00000009e1bf80000000000000e000900000002a40bb80000000000000e00b9000000000206d0000000000000040003000000009a029000000000000004022d0000000009e1880000000000000e0090000000002a40a80000000000000e0b90000000000020700000000000000400300000000009a0200000000000000422d000000000009e200000000000000e09000000000002a4700000000000000eb9000000000000027000000000000004030000000000009a20000000000000062d000000000000082000000000000008900000000000002b700000000000001fd000000000000002d00000000000001e700000000000000a8000000000000062d000000000000000a000000000000051999999999999999a9000000000000027fffffffffffffffed000000000000019999999999999999860000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U14 : Nat :=
  0x1800000000000000000000000000000038ccccccc333333333000000000000007fffffffdffffffff7800000000000007fffffffffffffffffc00000000000003fffffffffffffffffc00000000000001fffffffffffffffff000000000000007fffffffffffffffff000000000000007fcccccdfb333337ff000000000000003fc00000e0000007ff800000000000003fe0000060000007ff800000000000007fe00000000000019f00000000000000efc00000000000001f00000000000000ffc00000000000003f8000000000000078000000000000003f800000000000003c000000000000001f00000000000000fc000000000000001f00000000000000fe000000000000003f800000000000007f000000000000003f800000000000007f800000000000001f00000000000000ff800000000000001f00000000000000ff000000000000003f800000000000007e000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f800000000000007c000000000000001f00000000000000fe000000000000001f00000000000000fe000000000000003f800000000000007c000000000000003f8000000000000078000000000000001f0000000000000070000000000000001f0000000000000030000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000001f0000000000000078000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000001f0000000000000078000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000001f0000000000000078000000000000003f80000000000000f0000000000000003f80000000000000f0000000000000001f0000000000000078000000000000003f0000000000000078000000000000003f80000000000000f0000000000000001f80000000000000f0000000000000001f0000000000000078000000000000000f0000000000000078000000000000003f80000000000000f0000000000000007b80000000000000f0000000000000007f0000000000000078000000000000003e000000000000007800000000000001fe00000000000000f000000000000001ff00000000000000f000000000000003ff000000000000007000000000000003fe000000000000001e00000000000001fe00000000000000ff99999999999999ff00000000000001ffffffffffffffffff00000000000001fffffffffffffffffc00000000000006fffffffffffffffffe00000000000007ffffffffffffffffff00000000000003ffffffffffffffffff0000000000000199999999999999998e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-! The word of double lap 0, written out in pieces. -/

def W0 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R]

def W1 : List Bool :=
  [L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R,
   L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L]

def W2 : List Bool :=
  [R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R,
   R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R,
   R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R]

def W3 : List Bool :=
  [L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L,
   R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L]

def W4 : List Bool :=
  [R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L,
   L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R,
   L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L,
   L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R]

def W5 : List Bool :=
  [R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L,
   R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L]

def W6 : List Bool :=
  [L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R,
   R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R]

def W7 : List Bool :=
  [R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L,
   R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def W8 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L]

def W9 : List Bool :=
  [R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L]

def W10 : List Bool :=
  [L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R,
   R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R]

def W11 : List Bool :=
  [R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L,
   L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L]

def W12 : List Bool :=
  [R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R]

def W13 : List Bool :=
  [R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L,
   L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L,
   R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R]

def W14 : List Bool :=
  [R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L,
   L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R,
   R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R]

def LW : List Bool :=
  W0 ++ (W1 ++ (W2 ++ (W3 ++ (W4 ++ (W5 ++ (W6 ++ (W7 ++ (W8 ++ (W9 ++ (W10 ++ (W11 ++ (W12 ++ (W13 ++ (W14))))))))))))))

theorem hop0 : sim 2392 B0 8892 2 (isAt B1 7604 0) = true := by decide +kernel
theorem hop1 : sim 2392 B1 7604 0 (isAt B2 6090 0) = true := by decide +kernel
theorem hop2 : sim 2392 B2 6090 0 (isAt B3 6832 0) = true := by decide +kernel
theorem hop3 : sim 2392 B3 6832 0 (isAt B4 9942 0) = true := by decide +kernel
theorem hop4 : sim 2392 B4 9942 0 (isAt B5 10406 2) = true := by decide +kernel
theorem hop5 : sim 2392 B5 10406 2 (isAt B6 4550 2) = true := by decide +kernel
theorem hop6 : sim 2392 B6 4550 2 (isAt B7 4312 2) = true := by decide +kernel
theorem hop7 : sim 2389 B7 4312 2 (isAt B8 8161 1) = true := by decide +kernel
theorem LW_eq : LW = lapW 0 := by decide +kernel

theorem leg0 : simW W0 B8 8161 1 0 (isAtV C1 11995 1 U1) = true := by decide +kernel
theorem leg1 : simW W1 C1 11995 1 U1 (isAtV C2 12483 1 U2) = true := by decide +kernel
theorem leg2 : simW W2 C2 12483 1 U2 (isAtV C3 12705 3 U3) = true := by decide +kernel
theorem leg3 : simW W3 C3 12705 3 U3 (isAtV C4 8351 1 U4) = true := by decide +kernel
theorem leg4 : simW W4 C4 8351 1 U4 (isAtV C5 3743 3 U5) = true := by decide +kernel
theorem leg5 : simW W5 C5 3743 3 U5 (isAtV C6 4035 3 U6) = true := by decide +kernel
theorem leg6 : simW W6 C6 4035 3 U6 (isAtV C7 5089 3 U7) = true := by decide +kernel
theorem leg7 : simW W7 C7 5089 3 U7 (isAtV C8 10467 1 U8) = true := by decide +kernel
theorem leg8 : simW W8 C8 10467 1 U8 (isAtV C9 13003 3 U9) = true := by decide +kernel
theorem leg9 : simW W9 C9 13003 3 U9 (isAtV C10 12707 1 U10) = true := by decide +kernel
theorem leg10 : simW W10 C10 12707 1 U10 (isAtV C11 8605 1 U11) = true := by decide +kernel
theorem leg11 : simW W11 C11 8605 1 U11 (isAtV C12 3743 1 U12) = true := by decide +kernel
theorem leg12 : simW W12 C12 3743 1 U12 (isAtV C13 3267 3 U13) = true := by decide +kernel
theorem leg13 : simW W13 C13 3267 3 U13 (isAtV C14 3557 3 U14) = true := by decide +kernel
theorem leg14 : simW W14 C14 3557 3 U14 (isAtV E1 8165 1 Vis) = true := by decide +kernel

/-- double lap 0 follows the predicted word -/
theorem lap0 : Leg LW B8 8161 1 0 E1 8165 1 Vis :=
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
  have h0 : Rel B0 8892 2 start :=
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
  have hS : Rel B8 8161 1 (Z 0) := h8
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
  have h1 := turn_lap (N + P) (32 * (5 + N) + 15) (by omega)
  have h2 := turn_lap (N + P) (32 * (5 + (N + P)) + 15) (by omega)
  have e1 : some (lapW (N + P))[32 * (5 + N) + 15]? = some V[15]? := by
    rw [hw, reps_get _ _ _ _ (by omega) (by decide)]
  have e2 : (lapW (N + P))[32 * (5 + (N + P)) + 15]? = w0[15]? := by
    rw [hw, List.getElem?_append_right (by rw [reps_length]; omega), reps_length,
      show 32 * (5 + (N + P)) + 15 - 32 * (5 + (N + P)) = 15 by omega,
      List.getElem?_append_left (by decide +kernel)]
  have h3 := h32 32 (tm (N + P) + (32 * (5 + N) + 15)) (by omega)
  rw [show tm (N + P) + (32 * (5 + N) + 15) + 32 * P = tm (N + P) + (32 * (5 + (N + P)) + 15) by omega,
    h1, h2] at h3
  have e1 := Option.some.inj e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e2
  rw [h3] at e2
  have : V[15]? = w0[15]? := e1.symm.trans e2
  exact absurd this (by decide +kernel)

/-- The highway is the case `P = 104`: the ant never settles into it. -/
theorem no_highway : ¬ ∃ N, ∀ t, N ≤ t → turn (t + 104) = turn t := never_periodic 104 (by decide)

theorem cells_count : cells.length = 28 ∧ cells.Nodup := by decide +kernel


/-! ## The growth constant -/

/-- the seed in its own coordinates: the ant at the origin facing north -/
def board : List (Int × Int) :=
  [(3, 0), (0, 2), (-1, 8), (-1, 0), (-1, -2), (-1, -3), (-2, 9), (-3, 10), (-3, 6), (-4, 11),
   (-4, 3), (-4, -4), (-5, 11), (-5, 7), (-5, 0), (-5, -2), (-6, 9), (-6, 8), (-6, -1), (-7, 3),
   (-7, 0), (-7, -1), (-7, -2), (-8, 4), (-8, 1), (-9, 8), (-9, 6), (-12, 5)]

theorem start_eq : start = moveS (-4) (5) (rotS (rotS (startOf board))) := by
  apply State.ext'
  · intro a c
    have h1 : cells = board.map fun p => (-p.1 + (-4), -p.2 + (5)) := by decide +kernel
    have h2 := contains_map (f := fun p => (-p.1 + (-4), -p.2 + (5)))
      (by intro p q h; simp only [Prod.mk.injEq] at h; ext <;> omega) (-(a - (-4)), -(c - (5))) board
    simp only [Int.neg_neg, Int.sub_add_cancel] at h2
    show cells.contains (a, c) = board.contains (-(a - (-4)), -(c - (5)))
    rw [h1]; exact h2
  all_goals decide

theorem board_black : HasBlack 28 (startOf board) := hasBlack_startOf (l := board) (by decide +kernel)

def S : List (Nat × List Bool) := segs.map fun g => (g.a, g.w)

theorem reps_rep : ∀ n, reps n = rep n
  | 0 => rfl
  | n + 1 => by rw [reps, rep, reps_rep n]; rfl

theorem lapW_lapS (m : Nat) : lapW m = lapS S m := by
  unfold lapW lapS S
  rw [List.flatMap_map]
  congr 1; funext g
  rw [segW, reps_rep]

/-- `lim B(t)/√t = 200/16` -/
theorem growth : GrowsLike 200 (startOf board) := by
  apply GrowsLike.rot; apply GrowsLike.rot
  apply GrowsLike.move (-4) (5)
  rw [← start_eq]
  refine growsLike_of_segs (k0 := 28) (by rw [start_eq]; exact hasBlack_moveS' _ _ (hasBlack_rotS (hasBlack_rotS board_black))) S rfl tm
    (fun m => by rw [← lapW_lapS]; rfl) (fun m i h => ?_) 200 (by decide +kernel)
  have h' : i < (lapW m).length := by rw [lapW_lapS]; exact h
  have := turn_lap m i h'
  simp only [lapW_lapS] at this
  exact this

end Langton.S28
