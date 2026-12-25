import LangtonAnt.Design.Geo
/-! # The board seen from a frame -/
set_option maxRecDepth 100000
namespace Langton.Design

def bl (s : State) (p : Pt) : Bool := s.black p.x p.y

/-- the state in the frame with origin `o` and first axis `g` -/
def view (o g : Pt) (s : State) : State :=
  { black := fun a c => bl s (o.add (g.mul ⟨a, c⟩)), x := (g.conj.mul ((pos s).sub o)).x, y := (g.conj.mul ((pos s).sub o)).y,
    dx := (g.conj.mul (hdg s)).x, dy := (g.conj.mul (hdg s)).y }

theorem view_step (o : Pt) {g : Pt} (hg : Unit4 g) (s : State) :
    step (view o g s) = view o g (step s) ∧ (view o g s).black (view o g s).x (view o g s).y = s.black s.x s.y := by
  have hb : (view o g s).black (view o g s).x (view o g s).y = s.black s.x s.y := by
    show bl s _ = _
    unfold bl
    congr 1 <;> rcases hg with rfl | rfl | rfl | rfl <;> simp only [view, Pt.add, Pt.mul, Pt.conj, Pt.sub, pos] <;> omega
  refine ⟨?_, hb⟩
  apply State.ext'
  · intro a c
    rw [step_black]
    show _ = (step s).black (o.add (g.mul ⟨a, c⟩)).x (o.add (g.mul ⟨a, c⟩)).y
    rw [step_black]
    have hiff : (a = (view o g s).x ∧ c = (view o g s).y) ↔ ((o.add (g.mul ⟨a, c⟩)).x = s.x ∧ (o.add (g.mul ⟨a, c⟩)).y = s.y) := by
      rcases hg with rfl | rfl | rfl | rfl <;> simp only [view, Pt.add, Pt.mul, Pt.conj, Pt.sub, pos] <;> omega
    simp only [hiff]; rfl
  all_goals
    simp only [step, hb]
    cases s.black s.x s.y <;> rcases hg with rfl | rfl | rfl | rfl <;>
      simp only [view, Pt.mul, Pt.conj, Pt.sub, pos, hdg, Bool.false_eq_true, if_false, if_true] <;> omega

theorem view_run (o : Pt) {g : Pt} (hg : Unit4 g) : ∀ n s, run n (view o g s) = view o g (run n s)
  | 0, _ => rfl
  | n + 1, s => by rw [run, run, (view_step o hg s).1, view_run o hg n]

theorem view_turns (o : Pt) {g : Pt} (hg : Unit4 g) (s : State) (t n : Nat) : turns (view o g s) t n = turns s t n := by
  apply List.map_congr_left; intro i _
  show (run (t + i) (view o g s)).black _ _ = _
  rw [view_run o hg, (view_step o hg _).2]; rfl

theorem view_at {o g : Pt} (hg : Unit4 g) {s : State} {x y dx dy : Int} :
    At (view o g s) x y dx dy ↔ pos s = o.add (g.mul ⟨x, y⟩) ∧ hdg s = g.mul ⟨dx, dy⟩ := by
  unfold At
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases hg with rfl | rfl | rfl | rfl <;> simp only [view, Pt.mul, Pt.conj, Pt.sub, pos, hdg] at h1 h2 h3 h4 <;>
      constructor <;> apply Pt.ext' <;> simp only [pos, hdg, Pt.add, Pt.mul] <;> omega
  · rintro ⟨h1, h2⟩
    have a1 := congrArg Pt.x h1
    have a2 := congrArg Pt.y h1
    have a3 := congrArg Pt.x h2
    have a4 := congrArg Pt.y h2
    rcases hg with rfl | rfl | rfl | rfl <;> simp only [pos, hdg, Pt.add, Pt.mul] at a1 a2 a3 a4 <;>
      simp only [view, Pt.mul, Pt.conj, Pt.sub, pos, hdg] <;> omega

variable {R : Rg}

theorem sq_add (n : Nat) (y0 x y : Int) : (R.sq n 0 y0).add ((R.g n).mul ⟨x, y⟩) = R.sq n x (y0 + y) := by
  apply Pt.ext' <;> simp only [Rg.sq, Pt.add, Pt.mul] <;> grind

theorem Rg.Ok.sq_surj (h : R.Ok) (n : Nat) (P : Pt) : ∃ x y, P = R.sq n x y := by
  have hg := h.gu n
  refine ⟨((R.g n).conj.mul P).x - R.W n, ((R.g n).conj.mul P).y - R.U n, ?_⟩
  unfold Rg.sq
  generalize R.g n = g at *
  rcases hg with rfl | rfl | rfl | rfl <;> apply Pt.ext' <;> simp only [Pt.mul, Pt.conj] <;> omega

theorem Rg.Ok.sq_inj (h : R.Ok) {n : Nat} {x y x' y' : Int} (e : R.sq n x y = R.sq n x' y') : x = x' ∧ y = y' := by
  have := h.sq0 (n := n) (r := n) ⟨Nat.le_refl _, fun i h1 h2 => by omega⟩ e
  omega

/-- squares that are not touched keep their colours -/
theorem Rg.Ok.untouched (h : R.Ok) {n k : Nat} {y0 : Int} {Y : State} {q : Int → Int → Bool}
    (hq : ∀ a c, q a c = false → (run k (view (R.sq n 0 y0) (R.g n) Y)).black a c = (view (R.sq n 0 y0) (R.g n) Y).black a c) {P : Pt}
    (hP : ∀ a c, q a c = true → P ≠ R.sq n a (y0 + c)) : bl (run k Y) P = bl Y P := by
  obtain ⟨x, y, rfl⟩ := h.sq_surj n P
  have e : R.sq n x y = (R.sq n 0 y0).add ((R.g n).mul ⟨x, y - y0⟩) := by rw [sq_add]; congr 1; omega
  have hf : q x (y - y0) = false := by
    cases hc : q x (y - y0)
    · rfl
    · exact (hP _ _ hc (by congr 1; omega)).elim
  have := hq _ _ hf
  rw [view_run _ (h.gu n)] at this
  rw [e]; exact this

/-- the shift of the wall behind part `n` along itself, from lap to lap -/
def Rg.sa (R : Rg) (n : Nat) : Int := if R.co n then -2 else R.sg n

theorem Rg.Ok.sa_num (h : R.Ok) (n : Nat) : -2 ≤ R.sa n ∧ R.sa n ≤ 2 ∧ R.sa n % 4 = 2 := by
  have := h.sg_num n
  unfold Rg.sa
  cases hc : R.co n
  · simp only [Bool.false_eq_true, if_false]; omega
  · simp only [if_true]; omega

def Rg.along (R : Rg) (n : Nat) (x y : Int) : Int := (R.d n).along (R.f n) x y
def Rg.across (R : Rg) (n : Nat) (x y : Int) : Int := (R.d n).across (R.f n) x y

theorem Rg.along_eq (n : Nat) (x y : Int) : R.along n x y = if R.co n then (R.d n).dx - x else y - R.dy n := rfl
theorem Rg.across_eq (n : Nat) (x y : Int) : R.across n x y = if R.co n then y - R.dy n else x - (R.d n).dx := rfl

/-- a square seen from the next part -/
theorem Rg.Ok.sq_next (h : R.Ok) (n : Nat) (x y : Int) : R.sq n x y = R.sq (n + 1) (R.across n x y) (R.along n x y - 4 * R.b n) := by
  rw [Rg.along_eq, Rg.across_eq]
  cases hc : R.co n
  · simp only [Bool.false_eq_true, if_false]; exact h.sq_exit0 hc x y
  · simp only [if_true]; exact h.sq_exit hc x y

theorem Rg.sq_shift (n : Nat) (A L : Int) : ∃ x y, R.across n x y = A ∧ R.along n x y = L := by
  cases hc : R.co n
  · refine ⟨A + (R.d n).dx, L + R.dy n, ?_, ?_⟩
    · rw [Rg.across_eq, hc]; simp only [Bool.false_eq_true, if_false]; omega
    · rw [Rg.along_eq, hc]; simp only [Bool.false_eq_true, if_false]; omega
  · refine ⟨(R.d n).dx - L, A + R.dy n, ?_, ?_⟩
    · rw [Rg.across_eq, hc]; simp only [if_true]; omega
    · rw [Rg.along_eq, hc]; simp only [if_true]; omega

theorem Rg.Ok.co_lap (h : R.Ok) (n : Nat) : R.co (n + R.N) = R.co n := by unfold Rg.co; rw [h.per]

theorem Rg.Ok.b_lap (h : R.Ok) (n : Nat) : 4 * R.b (n + R.N) = 4 * R.b n + R.sh (n + 1) - R.sa n := by
  have l0 := h.lap n
  have l1 := h.lap (n + 1)
  rw [show n + 1 + R.N = n + R.N + 1 by omega] at l1
  have hd : (R.d (n + R.N)).dx = (R.d n).dx := by rw [h.per]
  have hs := h.sg_num n
  have hsg : R.sg n = R.sh n + R.dy (n + R.N) - R.dy n := rfl
  unfold Rg.sa
  cases hc : R.co n
  · have h1 := h.s0 n hc
    have h2 := h.s0 (n + R.N) (by rw [h.co_lap]; exact hc)
    simp only [Bool.false_eq_true, if_false]; omega
  · have h1 := h.s1 n hc
    have h2 := h.s1 (n + R.N) (by rw [h.co_lap]; exact hc)
    simp only [if_true]; omega

/-- a square near the previous part of the next lap, seen from the part in front of the ant -/
theorem Rg.Ok.sq_back (h : R.Ok) (n : Nat) (x y : Int) :
    R.sq (n + R.N) x y = R.sq (n + 1) (R.across (n + R.N) x y + 2) (R.along (n + R.N) x y - 4 * R.b n + R.sa n) := by
  rw [h.sq_next, h.sq_lap (n + 1), show n + 1 + R.N = n + R.N + 1 by omega, h.b_lap]
  congr 1 <;> omega

end Langton.Design
