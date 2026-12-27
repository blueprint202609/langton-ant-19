/- Extracted generic folding lemmas from Henrique Balieiro's MIT-licensed FoldCore, as used at blueprint202609/langton-ant-19/seven-disturbances/FoldCore.lean (commit d31ee9e5364eb56b4ea5dcd0f3f9329ffcf911a9). Preserve LICENSE-FoldCore.txt. Concrete original 9-cell certificate not included. -/
/-
Langton's ant never builds a highway from the start with 9 black squares that
Bartosz Naskręcki published on 26 December 2026 (https://nasqret.github.io/langton/#9).

White square: turn right. Black square: turn left. Flip the square, move one step.
The ant starts at (0,0) facing north; x grows to the east, y to the north.

To trust the result you only need to read `Pose`, `Grid`, `mv`, `flip`, `State`, `sees`, `step`, `run`, `start` and `turn`
at the top, and the theorems `never_periodic_turns` and `no_highway` at the bottom.

Lean 4.20.0, core library only. Run `lean Naskrecki9.lean` (about one minute, 4 GB of memory).
The folding argument is due to Benjamin Gundersen; the form with double laps to offroad-ant. This proof was written from scratch.
-/
namespace LangtonAnt

/-!
Part 1: the rule, and what "the ant reads the word w" means.
-/

structure Pose where
  x : Int
  y : Int
  dx : Int
  dy : Int
deriving DecidableEq, Repr

/-- colour of every square of the infinite grid: `true` = black -/
abbrev Grid := Int → Int → Bool

/-- turn and move one square. Black (`true`): turn left. White (`false`): turn right. -/
def mv (p : Pose) (b : Bool) : Pose :=
  if b then ⟨p.x - p.dy, p.y + p.dx, -p.dy, p.dx⟩ else ⟨p.x + p.dy, p.y - p.dx, p.dy, -p.dx⟩

/-- flip the square (a,b) -/
def flip (B : Grid) (a b : Int) : Grid := fun x y => if x = a ∧ y = b then !(B x y) else B x y

structure State where
  grid : Grid
  pose : Pose

/-- the colour under the ant -/
def sees (s : State) : Bool := s.grid s.pose.x s.pose.y

/-- one step of the ant: look, flip, turn, move -/
def step (s : State) : State := ⟨flip s.grid s.pose.x s.pose.y, mv s.pose (sees s)⟩

def run : Nat → State → State
  | 0, s => s
  | n+1, s => run n (step s)

/-- white grid with the listed squares black; ant at (0,0) facing north -/
def start (L : List (Int × Int)) : State := ⟨fun x y => L.contains (x, y), ⟨0, 0, 0, 1⟩⟩

/-- the turn at step t (`true` = left) -/
def turn (s : State) (t : Nat) : Bool := sees (run t s)

theorem run_add (a b : Nat) (s : State) : run (a + b) s = run b (run a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add]; simp only [run]; exact ih _

/-! ## words -/

/-- from pose p on grid B the ant reads exactly the word w -/
def Reads : List Bool → Grid → Pose → Prop
  | [], _, _ => True
  | h :: t, B, p => B p.x p.y = h ∧ Reads t (flip B p.x p.y) (mv p h)

def endPose : List Bool → Pose → Pose
  | [], p => p
  | h :: t, p => endPose t (mv p h)

def cells : List Bool → Pose → List (Int × Int)
  | [], _ => []
  | h :: t, p => (p.x, p.y) :: cells t (mv p h)

/-- parity of the number of times z occurs in the list -/
def parity (z : Int × Int) : List (Int × Int) → Bool
  | [] => false
  | c :: cs => (decide (c = z)) ^^ parity z cs

def flips (B : Grid) (cs : List (Int × Int)) : Grid := fun x y => B x y ^^ parity (x, y) cs

theorem cells_length (w : List Bool) (p : Pose) : (cells w p).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons h t ih => simp [cells, ih]

theorem endPose_append (a b : List Bool) (p : Pose) : endPose (a ++ b) p = endPose b (endPose a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons h t ih => simp [endPose, ih]

theorem cells_append (a b : List Bool) (p : Pose) : cells (a ++ b) p = cells a p ++ cells b (endPose a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons h t ih => simp [endPose, cells, ih]

theorem parity_append (z : Int × Int) (a b : List (Int × Int)) : parity z (a ++ b) = (parity z a ^^ parity z b) := by
  induction a with
  | nil => simp [parity]
  | cons h t ih => simp [parity, ih, Bool.xor_assoc]

theorem flips_append (B : Grid) (a b : List (Int × Int)) : flips (flips B a) b = flips B (a ++ b) := by
  funext x y; simp [flips, parity_append, Bool.xor_assoc]

theorem flips_nil (B : Grid) : flips B [] = B := by
  funext x y; simp [flips, parity]

theorem flip_eq_flips (B : Grid) (a b : Int) : flip B a b = flips B [(a, b)] := by
  funext x y
  simp only [flip, flips, parity, Prod.mk.injEq]
  by_cases h : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬ (a = x ∧ b = y) := fun ⟨u, v⟩ => h ⟨u.symm, v.symm⟩
    simp [h, h']

theorem flips_cons (B : Grid) (c : Int × Int) (cs : List (Int × Int)) :
    flips (flip B c.1 c.2) cs = flips B (c :: cs) := by
  rw [flip_eq_flips, flips_append]; rfl

/-- if the ant reads w, we know its final pose, the final grid and all the turns -/
theorem run_of_reads (w : List Bool) (B : Grid) (p : Pose) (h : Reads w B p) :
    run w.length ⟨B, p⟩ = ⟨flips B (cells w p), endPose w p⟩ ∧
    ∀ i (hi : i < w.length), turn ⟨B, p⟩ i = w[i] := by
  induction w generalizing B p with
  | nil => simp [run, cells, endPose, flips_nil]
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := h
    have hp : step ⟨B, p⟩ = ⟨flip B p.x p.y, mv p a⟩ := by simp [step, sees, h1]
    obtain ⟨i1, i2⟩ := ih _ _ h2
    constructor
    · simp only [List.length_cons, run, hp, i1, cells, endPose]
      have := flips_cons B (p.x, p.y) (cells t (mv p a))
      simp only at this
      rw [this]
    · intro i hi
      cases i with
      | zero => simp [turn, run, sees, h1]
      | succ i =>
        have := i2 i (by simpa using hi)
        simp only [turn, run, hp] at this ⊢
        simpa using this

theorem reads_append (a b : List Bool) (B : Grid) (p : Pose) :
    Reads (a ++ b) B p ↔ Reads a B p ∧ Reads b (flips B (cells a p)) (endPose a p) := by
  induction a generalizing B p with
  | nil => simp [Reads, cells, endPose, flips_nil]
  | cons h t ih =>
    have := flips_cons B (p.x, p.y) (cells t (mv p h))
    simp only at this
    simp only [List.cons_append, Reads, cells, endPose, ih, this, and_assoc]

theorem flips_one (B : Grid) (a b : Int) (z : Int × Int) (cs : List (Int × Int)) :
    (flips B [(a, b)] z.1 z.2 ^^ parity z cs) = (B z.1 z.2 ^^ parity z ((a, b) :: cs)) := by
  show ((B z.1 z.2 ^^ (decide ((a, b) = z) ^^ false)) ^^ parity z cs) = (B z.1 z.2 ^^ (decide ((a, b) = z) ^^ parity z cs))
  rw [Bool.xor_false, Bool.xor_assoc]

/-- reading a word, letter by letter -/
theorem reads_iff (w : List Bool) (B : Grid) (p : Pose) :
    Reads w B p ↔ ∀ i (hi : i < w.length) (hi' : i < (cells w p).length),
      (B ((cells w p)[i]).1 ((cells w p)[i]).2 ^^ parity ((cells w p)[i]) ((cells w p).take i)) = w[i] := by
  induction w generalizing B p with
  | nil => simp [Reads]
  | cons h t ih =>
    simp only [Reads, ih, cells]
    constructor
    · rintro ⟨h1, h2⟩ i hi hi'
      cases i with
      | zero => simpa [parity] using h1
      | succ i =>
        have := h2 i (by simpa using hi) (by simpa using hi')
        rw [flip_eq_flips, flips_one] at this
        exact this
    · intro H
      refine ⟨?_, ?_⟩
      · have hh := H 0 (by simp) (by simp)
        change (B p.x p.y ^^ false) = h at hh
        simpa using hh
      · intro i hi hi'
        have := H (i+1) (by simpa using hi) (by simpa using hi')
        rw [flip_eq_flips, flips_one]
        exact this

/-! ## copies and translations -/

def rep : Nat → List Bool → List Bool
  | 0, _ => []
  | n+1, w => rep n w ++ w

def Pose.shift (p : Pose) (a b : Int) : Pose := ⟨p.x + a, p.y + b, p.dx, p.dy⟩

def translate (a b : Int) (c : Int × Int) : Int × Int := (c.1 + a, c.2 + b)

theorem mv_shift (p : Pose) (a b : Int) (h : Bool) : mv (p.shift a b) h = (mv p h).shift a b := by
  cases h <;> simp [mv, Pose.shift] <;> omega

theorem endPose_shift (w : List Bool) (p : Pose) (a b : Int) : endPose w (p.shift a b) = (endPose w p).shift a b := by
  induction w generalizing p with
  | nil => rfl
  | cons h t ih => simp [endPose, mv_shift, ih]

theorem cells_shift (w : List Bool) (p : Pose) (a b : Int) : cells w (p.shift a b) = (cells w p).map (translate a b) := by
  induction w generalizing p with
  | nil => rfl
  | cons h t ih => simp only [cells, mv_shift, ih, List.map]; rfl

theorem shift_shift (p : Pose) (a b c d : Int) : (p.shift a b).shift c d = p.shift (a + c) (b + d) := by
  simp [Pose.shift]; omega

theorem shift_zero (p : Pose) : p.shift 0 0 = p := by simp [Pose.shift]

theorem rep_len (n : Nat) (w : List Bool) : (rep n w).length = n * w.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep, ih, Nat.succ_mul]

theorem endPose_rep (n : Nat) (w : List Bool) (p : Pose) (ux uy : Int) (h : endPose w p = p.shift ux uy) :
    endPose (rep n w) p = p.shift (n * ux) (n * uy) := by
  induction n with
  | zero => simp [rep, endPose, shift_zero]
  | succ n ih =>
    rw [rep, endPose_append, ih, endPose_shift, h, shift_shift]
    congr 1 <;> rw [Int.natCast_succ, Int.add_mul] <;> omega

theorem reads_rep (n : Nat) (w : List Bool) (B : Grid) (p : Pose) :
    Reads (rep n w) B p ↔ ∀ c < n, Reads w (flips B (cells (rep c w) p)) (endPose (rep c w) p) := by
  induction n with
  | zero => simp [rep, Reads]
  | succ n ih =>
    rw [rep, reads_append, ih]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | rfl
      · exact h1 c h
      · exact h2
    · intro H
      exact ⟨fun c hc => H c (Nat.lt_succ_of_lt hc), H n (Nat.lt_succ_self n)⟩


/-!
Part 2: the fold. Each letter of the lap visits a row of squares 4 apart; the row of lap m is the
preimage, under m folds, of the row of lap 0.
-/

/-- parity of the number of copies c' < c that carry the square l to z -/
def P (ux uy : Int) (z l : Int × Int) : Nat → Bool
  | 0 => false
  | c+1 => P ux uy z l c ^^ decide ((l.1 + c*ux, l.2 + c*uy) = z)

def S (ux uy : Int) (z : Int × Int) (c : Nat) : List (Int × Int) → Bool
  | [] => false
  | l :: ls => P ux uy z l c ^^ S ux uy z c ls

theorem S_zero (ux uy : Int) (z : Int × Int) (ls : List (Int × Int)) : S ux uy z 0 ls = false := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [S, P, ih]

theorem xor4 (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem S_succ (ux uy : Int) (z : Int × Int) (c : Nat) (ls : List (Int × Int)) :
    S ux uy z (c+1) ls = (S ux uy z c ls ^^ parity z (ls.map (translate (c*ux) (c*uy)))) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [S, ih, P, List.map, parity, translate]
    exact xor4 _ _ _ _

/-- the four directions of a wall -/
def Straight (ux uy : Int) : Prop := (ux = 4 ∧ uy = 0) ∨ (ux = -4 ∧ uy = 0) ∨ (ux = 0 ∧ uy = 4) ∨ (ux = 0 ∧ uy = -4)

theorem P_iff (ux uy : Int) (z l : Int × Int) (c : Nat) (hu : Straight ux uy ∨ c ≤ 1) :
    P ux uy z l c = true ↔ ∃ c' : Nat, c' < c ∧ l.1 + c'*ux = z.1 ∧ l.2 + c'*uy = z.2 := by
  induction c with
  | zero => simp [P]
  | succ c ih =>
    have ih := ih (by rcases hu with h | h; exact Or.inl h; exact Or.inr (by omega))
    simp only [P]
    by_cases hz : (l.1 + c*ux, l.2 + c*uy) = z
    · have hP : P ux uy z l c = false := by
        rw [← Bool.not_eq_true, ih]
        rintro ⟨c', hc', h1, h2⟩
        rw [← hz] at h1 h2
        simp only at h1 h2
        rcases hu with hu | hu
        · rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · omega
      simp only [hz, hP, decide_true, Bool.false_xor, true_iff]
      exact ⟨c, Nat.lt_succ_self c, by rw [← hz], by rw [← hz]⟩
    · simp only [hz, decide_false, Bool.xor_false, ih]
      constructor
      · rintro ⟨c', h, h'⟩; exact ⟨c', by omega, h'⟩
      · rintro ⟨c', h, h1, h2⟩
        refine ⟨c', ?_, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
        · exact h
        · exact absurd (Prod.ext h1 h2) hz

/-! ## a block of the lap -/

/-- a block: the word w repeated a + k·m times in lap m; each copy moves by (ux,uy) -/
structure Block where
  w : List Bool
  a : Nat
  k : Nat
  ux : Int
  uy : Int
deriving Repr

def Block.n (b : Block) (m : Nat) : Nat := b.a + b.k * m

/-- either a wall (each copy moves 4 squares in a straight line) or a joint (one copy only) -/
def KindOK (b : Block) (p : Pose) : Prop :=
  1 ≤ b.a ∧ ((endPose b.w p = p.shift b.ux b.uy ∧ Straight b.ux b.uy) ∨ (b.a = 1 ∧ b.k = 0 ∧ b.ux = 0 ∧ b.uy = 0))

theorem endPose_copy {b : Block} {p : Pose} (h : KindOK b p) (m c : Nat) (hc : c < b.n m) (s t : Int) :
    endPose (rep c b.w) (p.shift s t) = p.shift (s + c*b.ux) (t + c*b.uy) := by
  rcases h.2 with ⟨h1, _⟩ | ⟨h1, h2, h3, h4⟩
  · have : endPose b.w (p.shift s t) = (p.shift s t).shift b.ux b.uy := by
      rw [endPose_shift, h1, shift_shift, shift_shift, Int.add_comm s, Int.add_comm t]
    rw [endPose_rep c b.w _ _ _ this, shift_shift]
  · have : c = 0 := by simp only [Block.n, h1, h2] at hc; omega
    subst this
    simp [rep, endPose]

theorem map_translate (ls : List (Int × Int)) (s t a b : Int) :
    ls.map (translate (s + a) (t + b)) = (ls.map (translate s t)).map (translate a b) := by
  rw [List.map_map]; congr 1; funext c; simp [translate]; omega

theorem parity_rep {b : Block} {p : Pose} (h : KindOK b p) (m : Nat) (z : Int × Int) (s t : Int) :
    ∀ c, c ≤ b.n m → parity z (cells (rep c b.w) (p.shift s t)) = S b.ux b.uy z c ((cells b.w p).map (translate s t)) := by
  intro c
  induction c with
  | zero => intro _; simp [rep, cells, parity, S_zero]
  | succ c ih =>
    intro hc
    rw [rep, cells_append, parity_append, ih (by omega), endPose_copy h m c (by omega), cells_shift, map_translate, S_succ]

/-! ## the fold -/

def fold1 (lo hi v : Int) : Int := if v < lo then v + 4 else if hi ≤ v then v - 4 else v

structure Band where
  lx : Int
  hx : Int
  ly : Int
  hy : Int
deriving Repr

def fold (f : Band) (z : Int × Int) : Int × Int := (fold1 f.lx f.hx z.1, fold1 f.ly f.hy z.2)

def F (f : Band) : Nat → Int × Int → Int × Int
  | 0, z => z
  | m+1, z => F f m (fold f z)

/-- lower end of a row: moves by `d` per lap -/
def LowOK (lo hi u d : Int) : Prop := (d = -4 ∧ u < lo + 4) ∨ (d = 0 ∧ lo + 4 ≤ u ∧ u < hi) ∨ (d = 4 ∧ hi ≤ u)
/-- upper end of a row -/
def HighOK (lo hi v d : Int) : Prop := (d = 4 ∧ hi - 4 ≤ v) ∨ (d = 0 ∧ lo ≤ v ∧ v < hi - 4) ∨ (d = -4 ∧ v < lo)

/-- finite condition, on one axis, for the row that starts at l, moves by g per lap, with stride u -/
def AxisOK (lo hi l g u : Int) (a k : Nat) : Prop :=
  (u = 0 ∧ LowOK lo hi l g ∧ HighOK lo hi l g) ∨
  (u = 4 ∧ LowOK lo hi l g ∧ HighOK lo hi (l + 4*((a:Int)-1)) (g + 4*k)) ∨
  (u = -4 ∧ LowOK lo hi (l - 4*((a:Int)-1)) (g - 4*k) ∧ HighOK lo hi l g)

def Row (l g u : Int) (a k m : Nat) (v : Int) : Prop := ∃ c : Nat, c < a + k*m ∧ l + m*g + c*u = v

theorem row_zero (l g : Int) (a k m : Nat) (v : Int) (ha : 1 ≤ a) : Row l g 0 a k m v ↔ l + m*g = v := by
  constructor
  · rintro ⟨c, _, h⟩; simpa using h
  · intro h; exact ⟨0, by omega, by simpa using h⟩

theorem fold1_cases (lo hi v : Int) (hf : lo + 4 ≤ hi) :
    (v < lo ∧ fold1 lo hi v = v + 4) ∨ (lo ≤ v ∧ v < hi ∧ fold1 lo hi v = v) ∨ (hi ≤ v ∧ fold1 lo hi v = v - 4) := by
  unfold fold1
  by_cases h1 : v < lo
  · simp [h1]
  · by_cases h2 : hi ≤ v
    · right; right; simp [h1, h2]
    · right; left; simp [h1, h2]; omega

macro "testemunha" c:ident : tactic => `(tactic| first
  | (exfalso; omega)
  | exact ⟨$c, by omega, by omega⟩
  | exact ⟨$c + 1, by omega, by omega⟩
  | exact ⟨$c - 1, by omega, by omega⟩
  | exact ⟨$c + 2, by omega, by omega⟩
  | exact ⟨$c - 2, by omega, by omega⟩)

theorem row_step (lo hi l g u : Int) (a k : Nat) (hf : lo + 4 ≤ hi) (ha : 1 ≤ a) (h : AxisOK lo hi l g u a k)
    (m : Nat) (v : Int) : Row l g u a k (m+1) v ↔ Row l g u a k m (fold1 lo hi v) := by
  have hw := fold1_cases lo hi v hf
  generalize fold1 lo hi v = w at hw ⊢
  rcases h with ⟨rfl, hb, hc⟩ | ⟨rfl, hb, hc⟩ | ⟨rfl, hb, hc⟩
  · rw [row_zero _ _ _ _ _ _ ha, row_zero _ _ _ _ _ _ ha]
    rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> rcases hc with ⟨h1, hc⟩ | ⟨h1, hc⟩ | ⟨h1, hc⟩ <;> omega
  · unfold Row
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
      rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> rcases hc with ⟨h1, hc⟩ | ⟨h1, hc⟩ | ⟨h1, hc⟩ <;> omega
    rcases hk with rfl | rfl | rfl <;>
    rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> rcases hc with ⟨h1, hc⟩ | ⟨h1, hc⟩ | ⟨h1, hc⟩ <;>
    first
    | (exfalso; omega)
    | (constructor <;> rintro ⟨c, h2, h3⟩ <;> rcases hw with hw | hw | hw <;> testemunha c)
  · unfold Row
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
      rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> rcases hb with ⟨h1, hb⟩ | ⟨h1, hb⟩ | ⟨h1, hb⟩ <;> omega
    rcases hk with rfl | rfl | rfl <;>
    rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> rcases hb with ⟨h1, hb⟩ | ⟨h1, hb⟩ | ⟨h1, hb⟩ <;>
    first
    | (exfalso; omega)
    | (constructor <;> rintro ⟨c, h2, h3⟩ <;> rcases hw with hw | hw | hw <;> testemunha c)

/-! ## rows in two dimensions -/

/-- the square z is visited, in lap m, by the letter that starts at l in lap 0 -/
def Hits (b : Block) (gx gy : Int) (l : Int × Int) (m : Nat) (z : Int × Int) : Prop :=
  ∃ c : Nat, c < b.n m ∧ l.1 + m*gx + c*b.ux = z.1 ∧ l.2 + m*gy + c*b.uy = z.2

/-- the finite check of one letter -/
def LetterOK (f : Band) (b : Block) (gx gy : Int) (l : Int × Int) : Prop :=
  AxisOK f.lx f.hx l.1 gx b.ux b.a b.k ∧ AxisOK f.ly f.hy l.2 gy b.uy b.a b.k ∧ (b.ux = 0 ∨ b.uy = 0)

def BandOK (f : Band) : Prop := f.lx + 4 ≤ f.hx ∧ f.ly + 4 ≤ f.hy

theorem hits_rows (b : Block) (gx gy : Int) (l : Int × Int) (m : Nat) (z : Int × Int) (ha : 1 ≤ b.a)
    (hu : b.ux = 0 ∨ b.uy = 0) :
    Hits b gx gy l m z ↔ Row l.1 gx b.ux b.a b.k m z.1 ∧ Row l.2 gy b.uy b.a b.k m z.2 := by
  constructor
  · rintro ⟨c, h, h1, h2⟩; exact ⟨⟨c, h, h1⟩, ⟨c, h, h2⟩⟩
  · rintro ⟨⟨c, h, h1⟩, ⟨d, h', h2⟩⟩
    rcases hu with hu | hu
    · exact ⟨d, h', by rw [hu] at h1 ⊢; simpa using h1, h2⟩
    · exact ⟨c, h, h1, by rw [hu] at h2 ⊢; simpa using h2⟩

theorem hits_step {f : Band} {b : Block} {gx gy : Int} {l : Int × Int} (hf : BandOK f) (ha : 1 ≤ b.a)
    (h : LetterOK f b gx gy l) (m : Nat) (z : Int × Int) : Hits b gx gy l (m+1) z ↔ Hits b gx gy l m (fold f z) := by
  rw [hits_rows _ _ _ _ _ _ ha h.2.2, hits_rows _ _ _ _ _ _ ha h.2.2,
    row_step _ _ _ _ _ _ _ hf.1 ha h.1, row_step _ _ _ _ _ _ _ hf.2 ha h.2.1]
  rfl

/-- the row of lap m is the preimage, under m folds, of the row of lap 0 -/
theorem hits_F {f : Band} {b : Block} {gx gy : Int} {l : Int × Int} (hf : BandOK f) (ha : 1 ≤ b.a)
    (h : LetterOK f b gx gy l) (m : Nat) (z : Int × Int) : Hits b gx gy l m z ↔ Hits b gx gy l 0 (F f m z) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => rw [hits_step hf ha h, ih]; rfl


/-!
Part 3: if lap 0 is read correctly and the finite check passes, every lap is read correctly.
-/

theorem P_hits {b : Block} {p : Pose} (h : KindOK b p) (gx gy : Int) (l : Int × Int) (m c : Nat) (hc : c ≤ b.n m)
    (z : Int × Int) : P b.ux b.uy z (translate (m*gx) (m*gy) l) c = true ↔
      ∃ c' : Nat, c' < c ∧ l.1 + m*gx + c'*b.ux = z.1 ∧ l.2 + m*gy + c'*b.uy = z.2 := by
  apply P_iff
  rcases h.2 with ⟨_, h1⟩ | ⟨h1, h2, _⟩
  · exact Or.inl h1
  · right; simp only [Block.n, h1, h2] at hc; omega

theorem S_congr (ux uy : Int) (z z0 : Int × Int) (c c0 : Nat) (s t s0 t0 : Int) (ls : List (Int × Int))
    (h : ∀ l ∈ ls, P ux uy z (translate s t l) c = P ux uy z0 (translate s0 t0 l) c0) :
    S ux uy z c (ls.map (translate s t)) = S ux uy z0 c0 (ls.map (translate s0 t0)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map, S]
    rw [h l (by simp), ih (fun l hl => h l (by simp [hl]))]

theorem parity_block {f : Band} {b : Block} {p : Pose} {gx gy : Int} (hf : BandOK f) (ht : KindOK b p)
    (hl : ∀ l ∈ cells b.w p, LetterOK f b gx gy l) (m : Nat) (z : Int × Int) :
    parity z (cells (rep (b.n m) b.w) (p.shift (m*gx) (m*gy))) = parity (F f m z) (cells (rep (b.n 0) b.w) p) := by
  have e0 : p = p.shift ((0:Nat)*gx) ((0:Nat)*gy) := by simp [shift_zero]
  rw [parity_rep ht m z _ _ _ (Nat.le_refl _)]
  conv => rhs; rw [e0]
  rw [parity_rep ht 0 _ _ _ _ (Nat.le_refl _)]
  apply S_congr
  intro l hl'
  rw [Bool.eq_iff_iff, P_hits ht _ _ _ _ _ (Nat.le_refl _), P_hits ht _ _ _ _ _ (Nat.le_refl _)]
  exact hits_F hf ht.1 (hl l hl') m z

theorem parity_translate (a b : Int) (l : Int × Int) (ls : List (Int × Int)) :
    parity (translate a b l) (ls.map (translate a b)) = parity l ls := by
  induction ls with
  | nil => rfl
  | cons c ls ih =>
    simp only [List.map, parity, ih]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [translate, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext (by omega) (by omega)
    · rintro rfl; exact ⟨rfl, rfl⟩

theorem mem_rep (w : List Bool) (p : Pose) (x : Int × Int) (c : Nat) :
    ∀ n, c < n → x ∈ cells w (endPose (rep c w) p) → x ∈ cells (rep n w) p := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h hx
    rw [rep, cells_append, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inl (ih h hx)
    · exact Or.inr hx

/-- a block that is read correctly in lap 0 is read correctly in lap m -/
theorem reads_block {f : Band} {b : Block} {p : Pose} {gx gy : Int} (hf : BandOK f) (ht : KindOK b p)
    (hl : ∀ l ∈ cells b.w p, LetterOK f b gx gy l) (Vis : Int × Int → Prop) (A0 Am : Grid) (m : Nat)
    (hV : ∀ z ∈ cells (rep (b.n 0) b.w) p, Vis z)
    (hA : ∀ z : Int × Int, Vis (F f m z) → Am z.1 z.2 = A0 (F f m z).1 (F f m z).2)
    (h0 : Reads (rep (b.n 0) b.w) A0 p) : Reads (rep (b.n m) b.w) Am (p.shift (m*gx) (m*gy)) := by
  have e0 : p.shift ((0:Nat)*gx) ((0:Nat)*gy) = p := by simp [shift_zero]
  rw [reads_rep] at h0 ⊢
  intro c hc
  rw [reads_iff]
  intro j hj hj'
  have hjl : j < (cells b.w p).length := by rw [cells_length]; exact hj
  have hmem : (cells b.w p)[j] ∈ cells b.w p := List.getElem_mem hjl
  generalize hldef : (cells b.w p)[j] = l at hmem
  -- the square of copy c, letter j
  have cel : ∀ (m' c' : Nat), c' < b.n m' →
      cells b.w (endPose (rep c' b.w) (p.shift (m'*gx) (m'*gy))) = (cells b.w p).map (translate (m'*gx + c'*b.ux) (m'*gy + c'*b.uy)) := by
    intro m' c' h'; rw [endPose_copy ht m' c' h', cells_shift]
  have hz : (cells b.w (endPose (rep c b.w) (p.shift (m*gx) (m*gy))))[j] = translate (m*gx + c*b.ux) (m*gy + c*b.uy) l := by
    simp only [cel m c hc, List.getElem_map, hldef]
  rw [hz]
  generalize hzdef : translate (m*gx + c*b.ux) (m*gy + c*b.uy) l = z
  have z1 : l.1 + m*gx + c*b.ux = z.1 := by rw [← hzdef]; simp only [translate]; omega
  have z2 : l.2 + m*gy + c*b.uy = z.2 := by rw [← hzdef]; simp only [translate]; omega
  obtain ⟨c0, hc0, w1, w2⟩ := (hits_F hf ht.1 (hl l hmem) m z).mp ⟨c, hc, z1, z2⟩
  have hz0 : translate ((0:Nat)*gx + c0*b.ux) ((0:Nat)*gy + c0*b.uy) l = F f m z := by
    apply Prod.ext
    · rw [← w1]; simp only [translate]; omega
    · rw [← w2]; simp only [translate]; omega
  have H := h0 c0 hc0
  rw [reads_iff] at H
  have cel0 := cel 0 c0 hc0
  rw [e0] at cel0
  have hj0 : j < (cells b.w (endPose (rep c0 b.w) p)).length := by rw [cells_length]; exact hj
  have H := H j hj hj0
  have hz0' : (cells b.w (endPose (rep c0 b.w) p))[j] = F f m z := by
    simp only [cel0, List.getElem_map, hldef, hz0]
  rw [hz0'] at H
  rw [← H]
  -- (c) the earlier letters of the same copy
  have t3 : parity z (List.take j (cells b.w (endPose (rep c b.w) (p.shift (m*gx) (m*gy))))) =
      parity (F f m z) (List.take j (cells b.w (endPose (rep c0 b.w) p))) := by
    rw [cel m c hc, cel0, ← List.map_take, ← List.map_take, ← hzdef, parity_translate, hzdef, ← hz0, parity_translate]
  -- (a) the colour at the start
  have t1 : Am z.1 z.2 = A0 (F f m z).1 (F f m z).2 := by
    apply hA
    apply hV
    apply mem_rep _ _ _ c0 _ hc0
    rw [← hz0']
    exact List.getElem_mem hj0
  -- (b) the earlier copies
  have t2 : parity z (cells (rep c b.w) (p.shift (m*gx) (m*gy))) = parity (F f m z) (cells (rep c0 b.w) p) := by
    rw [parity_rep ht m z _ _ c (by omega)]
    have := parity_rep ht 0 (F f m z) ((0:Nat)*gx) ((0:Nat)*gy) c0 (by omega)
    rw [e0] at this
    rw [this]
    apply S_congr
    intro l' hl'
    rw [Bool.eq_iff_iff, P_hits ht _ _ _ _ _ (by omega), P_hits ht _ _ _ _ _ (by omega)]
    have Sim := hits_F hf ht.1 (hl l' hl') m z
    rcases ht.2 with ⟨_, hr⟩ | ⟨ha, hk, _⟩
    · constructor
      · rintro ⟨c', h', y1, y2⟩
        obtain ⟨d, hd, x1, x2⟩ := Sim.mp ⟨c', by omega, y1, y2⟩
        refine ⟨d, ?_, x1, x2⟩
        rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at z1 w1 y1 x1 <;> rw [r2] at z2 w2 y2 x2 <;> omega
      · rintro ⟨d, h', x1, x2⟩
        obtain ⟨c', hd, y1, y2⟩ := Sim.mpr ⟨d, by omega, x1, x2⟩
        refine ⟨c', ?_, y1, y2⟩
        rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at z1 w1 y1 x1 <;> rw [r2] at z2 w2 y2 x2 <;> omega
    · have c1 : c = 0 := by simp only [Block.n, ha, hk] at hc; omega
      have c2 : c0 = 0 := by simp only [Block.n, ha, hk] at hc0; omega
      subst c1; subst c2
      constructor <;> (rintro ⟨c', h', _⟩; omega)
  show ((Am z.1 z.2 ^^ parity (z.1, z.2) _) ^^ _) = ((A0 _ _ ^^ parity ((F f m z).1, (F f m z).2) _) ^^ _)
  rw [t1]
  show ((_ ^^ parity z _) ^^ _) = ((_ ^^ parity (F f m z) _) ^^ _)
  rw [t2, t3]

/-! ## the whole lap -/

def word : List Block → Nat → List Bool
  | [], _ => []
  | b :: bs, m => rep (b.n m) b.w ++ word bs m

/-- the finite check of a whole lap. (gx,gy) = how far the start of the block moves per lap -/
def Good (f : Band) : List Block → Pose → Int → Int → Prop
  | [], _, _, _ => True
  | b :: bs, p, gx, gy => KindOK b p ∧ (∀ l ∈ cells b.w p, LetterOK f b gx gy l) ∧
      Good f bs (endPose (rep (b.n 0) b.w) p) (gx + b.k*b.ux) (gy + b.k*b.uy)

def drift : List Block → Int → Int → Int × Int
  | [], gx, gy => (gx, gy)
  | b :: bs, gx, gy => drift bs (gx + b.k*b.ux) (gy + b.k*b.uy)

theorem arith (m a k : Nat) (g u : Int) : (m:Int)*g + ((a + k*m : Nat):Int)*u = (a:Int)*u + m*(g + k*u) := by
  rw [Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (m:Int) (k:Int)]
  omega

theorem endPose_block {b : Block} {p : Pose} (ht : KindOK b p) (m : Nat) (gx gy : Int) :
    endPose (rep (b.n m) b.w) (p.shift (m*gx) (m*gy)) =
      (endPose (rep (b.n 0) b.w) p).shift (m*(gx + b.k*b.ux)) (m*(gy + b.k*b.uy)) := by
  rcases ht.2 with ⟨h1, _⟩ | ⟨h1, h2, h3, h4⟩
  · rw [endPose_shift, endPose_rep _ _ _ _ _ h1, endPose_rep _ _ _ _ _ h1, shift_shift, shift_shift]
    simp only [Block.n]
    have hx := arith m b.a b.k gx b.ux
    have hy := arith m b.a b.k gy b.uy
    simp only [Nat.mul_zero, Nat.add_zero]
    congr 1 <;> omega
  · rw [endPose_shift]; simp [Block.n, h2]

theorem parity_lap {f : Band} (hf : BandOK f) (bs : List Block) (p : Pose) (gx gy : Int) (h : Good f bs p gx gy)
    (m : Nat) (z : Int × Int) :
    parity z (cells (word bs m) (p.shift (m*gx) (m*gy))) = parity (F f m z) (cells (word bs 0) p) := by
  induction bs generalizing p gx gy with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [word, cells_append, parity_append]
    rw [parity_block hf h1 h2, endPose_block h1, ih _ _ _ h3]

theorem endPose_lap {f : Band} (bs : List Block) (p : Pose) (gx gy : Int) (h : Good f bs p gx gy) (m : Nat) :
    endPose (word bs m) (p.shift (m*gx) (m*gy)) =
      (endPose (word bs 0) p).shift (m*(drift bs gx gy).1) (m*(drift bs gx gy).2) := by
  induction bs generalizing p gx gy with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h1, _, h3⟩ := h
    simp only [word, endPose_append, drift]
    rw [endPose_block h1, ih _ _ _ h3]

theorem reads_lap {f : Band} (hf : BandOK f) (Vis : Int × Int → Prop) (m : Nat) (bs : List Block) (p : Pose)
    (gx gy : Int) (h : Good f bs p gx gy) (A0 Am : Grid)
    (hV : ∀ z ∈ cells (word bs 0) p, Vis z)
    (hA : ∀ z : Int × Int, Vis (F f m z) → Am z.1 z.2 = A0 (F f m z).1 (F f m z).2)
    (h0 : Reads (word bs 0) A0 p) : Reads (word bs m) Am (p.shift (m*gx) (m*gy)) := by
  induction bs generalizing p gx gy A0 Am with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [word, reads_append] at h0 ⊢
    simp only [word, cells_append, List.mem_append] at hV
    refine ⟨reads_block hf h1 h2 Vis A0 Am m (fun z hz => hV z (Or.inl hz)) hA h0.1, ?_⟩
    rw [endPose_block h1]
    apply ih _ _ _ h3 _ _ (fun z hz => hV z (Or.inr hz)) _ h0.2
    intro z hz
    show (Am z.1 z.2 ^^ parity z _) = (A0 _ _ ^^ parity (F f m z) _)
    rw [hA z hz, parity_block hf h1 h2]


/-!
Part 4: forever. Every lap is read correctly, so the turns never become periodic.
-/

structure Valid (f : Band) (bs : List Block) (p0 : Pose) (gx gy : Int) (B0 : Grid) (Vis : Int × Int → Prop) : Prop where
  band : BandOK f
  good : Good f bs p0 gx gy
  drift_eq : drift bs gx gy = (gx, gy)
  closes : endPose (word bs 0) p0 = p0.shift gx gy
  reads0 : Reads (word bs 0) B0 p0
  visited : ∀ z ∈ cells (word bs 0) p0, Vis z
  leftover : ∀ z k, Vis (F f (k+1) z) →
    flips B0 (cells (word bs 0) p0) z.1 z.2 = B0 (fold f z).1 (fold f z).2

/-- the grid at the start of lap m -/
def gridAt (bs : List Block) (p0 : Pose) (gx gy : Int) (B0 : Grid) : Nat → Grid
  | 0 => B0
  | m+1 => flips (gridAt bs p0 gx gy B0 m) (cells (word bs m) (p0.shift (m*gx) (m*gy)))

variable {f : Band} {bs : List Block} {p0 : Pose} {gx gy : Int} {B0 : Grid} {Vis : Int × Int → Prop}

theorem parity_one (h : Valid f bs p0 gx gy B0 Vis) (m : Nat) (z : Int × Int) :
    parity z (cells (word bs (m+1)) (p0.shift ((m+1:Nat)*gx) ((m+1:Nat)*gy))) =
      parity (fold f z) (cells (word bs m) (p0.shift (m*gx) (m*gy))) := by
  rw [parity_lap h.band bs p0 gx gy h.good, parity_lap h.band bs p0 gx gy h.good]; rfl

theorem gridAt_succ (m : Nat) (z : Int × Int) : gridAt bs p0 gx gy B0 (m+1) z.1 z.2 =
    (gridAt bs p0 gx gy B0 m z.1 z.2 ^^ parity z (cells (word bs m) (p0.shift (m*gx) (m*gy)))) := rfl

/-- the leftover squares are the same in every lap -/
theorem leftover_same (h : Valid f bs p0 gx gy B0 Vis) (m : Nat) (z : Int × Int) :
    (gridAt bs p0 gx gy B0 (m+1) z.1 z.2 ^^ gridAt bs p0 gx gy B0 m (fold f z).1 (fold f z).2) =
      (gridAt bs p0 gx gy B0 1 z.1 z.2 ^^ B0 (fold f z).1 (fold f z).2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gridAt_succ (m+1), gridAt_succ m (fold f z), parity_one h, xor4, Bool.xor_self, Bool.xor_false, ih]

/-- the colour of a square visited in lap m is the colour of its m-fold image at the start of lap 0 -/
theorem color_folded (h : Valid f bs p0 gx gy B0 Vis) (m : Nat) : ∀ z : Int × Int, Vis (F f m z) →
    gridAt bs p0 gx gy B0 m z.1 z.2 = B0 (F f m z).1 (F f m z).2 := by
  induction m with
  | zero => intro z _; rfl
  | succ m ih =>
    intro z hz
    have h1 : gridAt bs p0 gx gy B0 1 z.1 z.2 = B0 (fold f z).1 (fold f z).2 := by
      have := h.leftover z m hz
      rw [← this]
      show (B0 z.1 z.2 ^^ parity z (cells (word bs 0) (p0.shift ((0:Nat)*gx) ((0:Nat)*gy)))) = _
      have e0 : p0.shift ((0:Nat)*gx) ((0:Nat)*gy) = p0 := by simp [shift_zero]
      rw [e0]; rfl
    have h2 := leftover_same h m z
    rw [h1, Bool.xor_self] at h2
    have h3 : gridAt bs p0 gx gy B0 (m+1) z.1 z.2 = gridAt bs p0 gx gy B0 m (fold f z).1 (fold f z).2 := by
      generalize gridAt bs p0 gx gy B0 (m+1) z.1 z.2 = a at h2 ⊢
      generalize gridAt bs p0 gx gy B0 m (fold f z).1 (fold f z).2 = b at h2 ⊢
      cases a <;> cases b <;> simp_all
    rw [h3]
    exact ih (fold f z) hz

/-- every lap is read correctly -/
theorem reads_always (h : Valid f bs p0 gx gy B0 Vis) (m : Nat) :
    Reads (word bs m) (gridAt bs p0 gx gy B0 m) (p0.shift (m*gx) (m*gy)) :=
  reads_lap h.band Vis m bs p0 gx gy h.good B0 _ h.visited (color_folded h m) h.reads0

/-- the step at which lap m starts -/
def lapStart (bs : List Block) : Nat → Nat
  | 0 => 0
  | m+1 => lapStart bs m + (word bs m).length

theorem run_laps (h : Valid f bs p0 gx gy B0 Vis) (m : Nat) :
    run (lapStart bs m) ⟨B0, p0⟩ = ⟨gridAt bs p0 gx gy B0 m, p0.shift (m*gx) (m*gy)⟩ := by
  induction m with
  | zero => simp [lapStart, run, gridAt, shift_zero]
  | succ m ih =>
    rw [lapStart, run_add, ih, (run_of_reads _ _ _ (reads_always h m)).1]
    congr 1
    rw [endPose_lap bs p0 gx gy h.good, h.drift_eq, h.closes, shift_shift]
    congr 1 <;> dsimp only <;> rw [Int.natCast_succ, Int.add_mul] <;> omega

theorem turn_lap (h : Valid f bs p0 gx gy B0 Vis) (m i : Nat) (hi : i < (word bs m).length) :
    some (turn ⟨B0, p0⟩ (lapStart bs m + i)) = (word bs m)[i]? := by
  have := (run_of_reads _ _ _ (reads_always h m)).2 i hi
  rw [List.getElem?_eq_getElem hi, ← this]
  simp only [turn, run_add, run_laps h]

/-! ## the turns are not periodic -/

theorem rep_get (w : List Bool) (n i : Nat) (h : i < n * w.length) : (rep n w)[i]? = w[i % w.length]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rep]
    by_cases h1 : i < n * w.length
    · rw [List.getElem?_append_left (by rw [rep_len]; exact h1), ih h1]
    · rw [List.getElem?_append_right (by rw [rep_len]; omega), rep_len]
      have h2 : i - n * w.length < w.length := by rw [Nat.succ_mul] at h; omega
      congr 1
      have : i = (i - n * w.length) + n * w.length := by omega
      conv => rhs; rw [this]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

/-- the first block grows with every lap, and the second one does not continue it -/
def Breaks (bs : List Block) : Prop :=
  ∃ (b c : Block) (r : List Block) (i : Nat), bs = b :: c :: r ∧ 1 ≤ b.k ∧ 1 ≤ c.a ∧
    i < b.w.length ∧ i < c.w.length ∧ b.w[i]? ≠ c.w[i]? ∧ ∀ j, j < i → b.w[j]? = c.w[j]?

theorem lapStart_grows (hq : Breaks bs) (m : Nat) : m ≤ lapStart bs m := by
  obtain ⟨b, c, r, i, rfl, hk, ha, h1, h2, _⟩ := hq
  induction m with
  | zero => simp
  | succ m ih =>
    rw [lapStart]
    have : 1 ≤ (word (b :: c :: r) m).length := by
      simp only [word, List.length_append, rep_len, Block.n]
      have : 1 * 1 ≤ (c.a + c.k * m) * c.w.length := Nat.mul_le_mul (by omega) (by omega)
      omega
    omega

theorem nunca_periodica' (h : Valid f bs p0 gx gy B0 Vis) (hq : Breaks bs) (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn ⟨B0, p0⟩ (t + Q) = turn ⟨B0, p0⟩ t := by
  rintro ⟨T, hT⟩
  have hc := lapStart_grows hq
  obtain ⟨b, c, r, i, rfl, hk, ha, h1, h2, h3, h4⟩ := hq
  let m := T + Q + 2
  have hm : T + Q + 2 ≤ lapStart (b :: c :: r) m := hc m
  generalize hw : b.w.length = v at h1
  generalize hn : b.n m = n
  have hnm : Q + 2 ≤ n := by
    rw [← hn]; simp only [Block.n]
    have : 1 * m ≤ b.k * m := Nat.mul_le_mul_right m hk
    show Q + 2 ≤ b.a + b.k * m
    have : m = T + Q + 2 := rfl
    omega
  -- n·v large
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hbig : Q + 1 ≤ n' * v := by
    have : (Q + 1) * 1 ≤ n' * v := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hs : (n' + 1) * v = n' * v + v := Nat.succ_mul _ _
  have hlen : (n' + 1) * v + c.w.length ≤ (word (b :: c :: r) m).length := by
    simp only [word, List.length_append, rep_len, hn, hw]
    have : 1 * c.w.length ≤ (c.n m) * c.w.length := Nat.mul_le_mul_right _ (by simp only [Block.n]; omega)
    omega
  -- the letters of the first block
  have L1 : ∀ j, j < (n' + 1) * v → (word (b :: c :: r) m)[j]? = b.w[j % v]? := by
    intro j hj
    simp only [word]
    rw [List.getElem?_append_left (by rw [rep_len, hn, hw]; exact hj), hn, rep_get _ _ _ (by rw [hw]; exact hj), hw]
  -- the first letters of the second block
  have L2 : ∀ j, j < c.w.length → (word (b :: c :: r) m)[(n' + 1) * v + j]? = c.w[j]? := by
    intro j hj
    simp only [word]
    have e : (rep (b.n m) b.w).length = (n' + 1) * v := by rw [rep_len, hn, hw]
    rw [List.getElem?_append_right (by rw [e]; omega), e, Nat.add_sub_cancel_left]
    have hj' : j < (rep (c.n m) c.w).length := by
      rw [rep_len]
      have : 1 * c.w.length ≤ (c.n m) * c.w.length := Nat.mul_le_mul_right _ (by simp only [Block.n]; omega)
      omega
    rw [List.getElem?_append_left hj', rep_get _ _ _ (by rw [← rep_len]; exact hj'), Nat.mod_eq_of_lt hj]
  have Reader := turn_lap h m
  have g1 := Reader ((n' + 1) * v + i) (by omega)
  have g2 := Reader (n' * v + i) (by omega)
  have g3 := Reader ((n' + 1) * v + i - Q) (by omega)
  have g4 := Reader (n' * v + i - Q) (by omega)
  rw [L2 i h2] at g1
  rw [L1 _ (by omega), Nat.mul_comm n' v, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mul_comm v n'] at g2
  have p1 := hT (lapStart (b :: c :: r) m + ((n' + 1) * v + i - Q)) (by omega)
  have p2 := hT (lapStart (b :: c :: r) m + (n' * v + i - Q)) (by omega)
  have e1 : lapStart (b :: c :: r) m + ((n' + 1) * v + i - Q) + Q = lapStart (b :: c :: r) m + ((n' + 1) * v + i) := by omega
  have e2 : lapStart (b :: c :: r) m + (n' * v + i - Q) + Q = lapStart (b :: c :: r) m + (n' * v + i) := by omega
  rw [e1] at p1
  rw [e2] at p2
  have key : (word (b :: c :: r) m)[(n' + 1) * v + i - Q]? = (word (b :: c :: r) m)[n' * v + i - Q]? := by
    by_cases hq : Q ≤ i
    · have x1 : (n' + 1) * v + i - Q = (n' + 1) * v + (i - Q) := by omega
      have x2 : n' * v + i - Q = v * n' + (i - Q) := by rw [Nat.mul_comm v n']; omega
      rw [x1, L2 _ (by omega), L1 _ (by omega), x2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), h4 _ (by omega)]
    · rw [L1 _ (by omega), L1 _ (by omega)]
      have x : (n' + 1) * v + i - Q = (n' * v + i - Q) + v := by omega
      rw [x, Nat.add_mod_right]
  apply h3
  rw [← g1, ← g2, p1, p2, g3, g4, key]

theorem never_periodic (h : Valid f bs p0 gx gy B0 Vis) (hq : Breaks bs) (s : State) (T0 : Nat)
    (hs : run T0 s = ⟨B0, p0⟩) (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn s (t + Q) = turn s t := by
  rintro ⟨T, hT⟩
  apply nunca_periodica' h hq Q hQ
  refine ⟨T, fun t ht => ?_⟩
  have := hT (T0 + t) (by omega)
  simpa only [turn, Nat.add_assoc, run_add T0, hs] using this


instance (lo hi u d : Int) : Decidable (LowOK lo hi u d) := by unfold LowOK; infer_instance
instance (lo hi u d : Int) : Decidable (HighOK lo hi u d) := by unfold HighOK; infer_instance
instance (lo hi l g u : Int) (a k : Nat) : Decidable (AxisOK lo hi l g u a k) := by unfold AxisOK; infer_instance
instance (f : Band) (b : Block) (gx gy : Int) (l : Int × Int) : Decidable (LetterOK f b gx gy l) := by
  unfold LetterOK; infer_instance
instance (ux uy : Int) : Decidable (Straight ux uy) := by unfold Straight; infer_instance
instance (b : Block) (p : Pose) : Decidable (KindOK b p) := by unfold KindOK; infer_instance

def goodB (f : Band) : List Block → Pose → Int → Int → Bool
  | [], _, _, _ => true
  | b :: bs, p, gx, gy => decide (KindOK b p) && ((cells b.w p).all (fun l => decide (LetterOK f b gx gy l)) &&
      goodB f bs (endPose (rep (b.n 0) b.w) p) (gx + b.k*b.ux) (gy + b.k*b.uy))

theorem goodB_ok (f : Band) (bs : List Block) : ∀ p gx gy, goodB f bs p gx gy = true → Good f bs p gx gy := by
  induction bs with
  | nil => intro p gx gy _; trivial
  | cons b bs ih =>
    intro p gx gy h
    simp only [goodB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1, h.2.1, ih _ _ _ h.2.2⟩

/-- the two words differ somewhere -/
def differ : List Bool → List Bool → Bool
  | x :: xs, y :: ys => bif x == y then differ xs ys else true
  | _, _ => false

theorem differ_ok : ∀ (a b : List Bool), differ a b = true →
    ∃ i, i < a.length ∧ i < b.length ∧ a[i]? ≠ b[i]? ∧ ∀ j, j < i → a[j]? = b[j]? := by
  intro a
  induction a with
  | nil => intro b h; simp [differ] at h
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp [differ] at h
    | cons y ys =>
      by_cases e : x = y
      · subst e
        simp only [differ, beq_self_eq_true, cond_true] at h
        obtain ⟨i, h1, h2, h3, h4⟩ := ih ys h
        refine ⟨i+1, by simp; omega, by simp; omega, by simpa using h3, ?_⟩
        intro j hj
        cases j with
        | zero => simp
        | succ j => simpa using h4 j (by omega)
      · exact ⟨0, by simp, by simp, by simpa using e, fun j hj => by omega⟩

def breaksB : List Block → Bool
  | b :: c :: _ => decide (1 ≤ b.k) && (decide (1 ≤ c.a) && differ b.w c.w)
  | _ => false

theorem breaksB_ok (bs : List Block) (h : breaksB bs = true) : Breaks bs := by
  match bs, h with
  | b :: c :: r, h =>
    simp only [breaksB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨i, h1, h2, h3, h4⟩ := differ_ok _ _ h.2.2
    exact ⟨b, c, r, i, rfl, h.1, h.2.1, h1, h2, h3, h4⟩


end LangtonAnt

