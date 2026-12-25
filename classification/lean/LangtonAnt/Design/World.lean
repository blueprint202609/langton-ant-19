import LangtonAnt.Design.Data
/-!
# One part between infinitely long walls

`PD.A d f` is the board that the ant meets when it comes to the part with its word `f`, in the frame of the part: the ant
starts at `(0, 0)` with heading `(1, 0)`, the first coordinate points outwards, the second one along the wall.  Only the
squares of `Reg` (at most 12 squares behind the line of the wall) are described; further inside nothing matters any more.
The kernel runs `V V V V w V V V` on this board and compares the result with the board `PD.A d (!f)` of the next lap, moved
by `(2, sh f)`: every part of the table can be repeated for ever between infinitely long walls.
-/
set_option maxRecDepth 100000
namespace Langton.Design

def PW (w u : Int) : Bool := decide (-12 ≤ w ∧ w ≤ 0) && pwN.testBit ((w + 12).toNat * 4 + (u % 4).toNat)
def Mid (w e : Int) : Bool := decide (-12 ≤ w ∧ w ≤ 0 ∧ -1 ≤ e ∧ e ≤ 0) && midN.testBit ((w + 12).toNat * 2 + (e + 1).toNat)
def cellW (N : Nat) (w u : Int) : Bool := cell 128 N (w + 64) (u + 56)

def PD.A (d : PD) (f : Bool) (w u : Int) : Bool :=
  if u < -12 then PW w u
  else if d.p.corner then (if w < d.dx - 8 then PW (u - d.dy f) (d.dx - w) else cellW (d.N f) w u)
  else if d.dy f + 8 < u then PW (w - d.dx) (u - d.dy f) else cellW (d.N f) w u

/-- the squares that are described -/
def PD.Reg (d : PD) (f : Bool) (w u : Int) : Prop :=
  -12 ≤ w ∨ (d.p.corner = true ∧ d.dy f - 12 ≤ u) ∨ (d.p.corner = false ∧ -12 ≤ w - d.dx ∧ -12 ≤ (w - d.dx) + (u - d.dy f))
instance (d f w u) : Decidable (PD.Reg d f w u) := inferInstanceAs (Decidable (_ ∨ _))

/-- distance along the wall behind the part -/
def PD.along (d : PD) (f : Bool) (w u : Int) : Int := if d.p.corner then d.dx - w else u - d.dy f
/-- distance from the line of the wall behind the part -/
def PD.across (d : PD) (f : Bool) (w u : Int) : Int := if d.p.corner then u - d.dy f else w - d.dx

/-! ### Following a word -/

theorem turns_run (s : State) (m t n : Nat) : turns (run m s) t n = turns s (m + t) n := by
  apply List.map_congr_left; intro i _
  rw [turnAt_run, Nat.add_assoc]

/-- follow the word `l`; `q` is asked at every square -/
noncomputable def folK (W : Nat) (o r : Int) (q : Int → Int → Bool) (l : List Bool) (k : K) : K :=
  List.rec (motive := fun _ => K) k (fun b _ ih => guard W (fun d1 d0 N p =>
    cond (Nat.beq (Nat.land 1 (Nat.shiftRight N p)) b.toNat && q (dec W o r p).1 (dec W o r p).2) (sim W 1 ih d1 d0 N p) false)) l

theorem folK_spec {W : Nat} {o r : Int} {q k} (l : List Bool) : ∀ {d1 d0 N p s}, Rel W o r 0 d1 d0 N p s → folK W o r q l k d1 d0 N p = true →
    turns s 0 l.length = l ∧ (∀ i, i < l.length → q (run i s).x (run i s).y = true) ∧
    ∃ e1 e0 N' p', Rel W o r 0 e1 e0 N' p' (run l.length s) ∧ k e1 e0 N' p' = true := by
  induction l with
  | nil => intro d1 d0 N p s h hk; exact ⟨rfl, (fun i (hi : i < 0) => absurd hi (Nat.not_lt_zero i)), _, _, _, _, h, hk⟩
  | cons b l ih =>
    intro d1 d0 N p s h hk
    obtain ⟨h1, h2⟩ := guard_spec h (k := fun d1 d0 N p =>
      cond (Nat.beq (Nat.land 1 (Nat.shiftRight N p)) b.toNat && q (dec W o r p).1 (dec W o r p).2) (sim W 1 (folK W o r q l k) d1 d0 N p) false) hk
    have h2 : cond _ (sim W 1 (folK W o r q l k) d1 d0 N p) false = true := h2
    cases hb : (Nat.beq (Nat.land 1 (Nat.shiftRight N p)) b.toNat && q (dec W o r p).1 (dec W o r p).2)
    · rw [hb] at h2; cases h2
    rw [hb] at h2
    rw [Bool.and_eq_true] at hb
    obtain ⟨hb1, hb2⟩ := hb
    have hb1 := Nat.eq_of_beq_eq_true hb1
    rw [land_one, ← h.read] at hb1
    obtain ⟨_, _, _, _, h3, h4⟩ := sim_spec 1 (m := 0) (h1.mono (by omega)) h2
    obtain ⟨i1, i2, i3⟩ := ih h3 h4
    have e : l.length + 1 = 1 + l.length := by omega
    refine ⟨?_, ?_, i3⟩
    · rw [List.length_cons, e, turns_add]
      have t1 : turns s 0 1 = [b] := by
        show [turnAt s (0 + 0)] = [b]
        have : turnAt s (0 + 0) = s.black s.x s.y := rfl
        rw [this]; revert hb1; cases s.black s.x s.y <;> cases b <;> simp
      have t2 : turns s (0 + 1) l.length = l := by
        exact (turns_run s 1 0 l.length).symm.trans i1
      rw [t1, t2]; rfl
    · intro i hi
      cases i with
      | zero => rw [h.decode] at hb2; exact hb2
      | succ i => exact i2 i (by simpa using hi)

/-! ### The finite checks -/

/-- squares met during `V V V V w V V V` -/
def PD.touch (d : PD) (f : Bool) (w u : Int) : Bool :=
  decide (-17 ≤ u ∧ w ≤ 4 ∧ d.along f w u ≤ 12 ∧ d.Reg f w u ∧ (d.p.corner = true → u ≤ d.dy f + 4) ∧ (d.p.corner = false → -12 ≤ w))

/-- squares near the part -/
def PD.Loc (d : PD) (f : Bool) (w u : Int) : Prop :=
  -17 ≤ u ∧ w ≤ 8 ∧ d.along f w u ≤ 16 ∧ d.Reg f w u ∧ (d.p.corner = true → u ≤ d.dy f + 8)
instance (d f w u) : Decidable (PD.Loc d f w u) := inferInstanceAs (Decidable (_ ∧ _))

def boxAll (q : Int → Int → Bool) : Bool :=
  allBelow 37 fun i => allBelow 52 fun j => q ((i : Int) - 28) ((j : Int) - 17)

theorem boxAll_spec {q} (h : boxAll q = true) {w u : Int} (hw : -28 ≤ w ∧ w ≤ 8) (hu : -17 ≤ u ∧ u ≤ 34) : q w u = true := by
  have h1 := allBelow_spec (allBelow_spec h (w + 28).toNat (by omega)) (u + 17).toNat (by omega)
  rwa [show ((w + 28).toNat : Int) - 28 = w by omega, show ((u + 17).toNat : Int) - 17 = u by omega] at h1

/-- word of the pass: four blocks, the part, three blocks -/
def PD.pass (d : PD) (f : Bool) : List Bool := (V ++ V ++ V ++ V) ++ d.p.w f ++ (V ++ V ++ V)

/-- what the board looks like before the pass -/
def PD.pre (d : PD) (f : Bool) (w u : Int) : Bool := if u ≤ -16 then Mid w (u + 16) else d.A f w u

def PD.post (d : PD) (f : Bool) (N : Nat) (w u : Int) : Bool :=
  !decide (d.Loc f w u) || ((!decide (d.along f w u ≤ 10 ∧ d.Reg (!f) (w - 2) (u - d.p.sh f)) || cellW N w u == d.A (!f) (w - 2) (u - d.p.sh f))
    && (!decide (11 ≤ d.along f w u ∧ d.along f w u ≤ 12) || cellW N w u == Mid (d.across f w u) (d.along f w u - 12)))

noncomputable def PD.chk (d : PD) (f : Bool) : Bool :=
  folK 128 64 56 (d.touch f) (d.pass f) (fun d1 d0 N' p' =>
    decide (dec 128 64 56 p' = (if d.p.corner then (d.dx - 12, d.dy f) else (d.dx, d.dy f + 12)))
      && (decide ((hx d1 d0, hy d1 d0) = (if d.p.corner then ((0 : Int), (1 : Int)) else (1, 0))) && boxAll (d.post f N')))
    false true (d.N f) 5184

/-- the data are consistent, and no black square lies beyond the walls -/
def PD.chk2 (d : PD) (f : Bool) : Bool :=
  boxAll (fun w u => !decide (d.Loc f w u) || cellW (d.N f) w u == d.pre f w u)
  && (Nat.beq (Nat.shiftRight (d.N f) 12800) 0 && ((allBelow 100 fun j => Nat.beq (Nat.mod (Nat.shiftRight (d.N f) (128 * j + 69)) (2 ^ 59)) 0)
  && ((!d.p.corner || Nat.beq (Nat.shiftRight (d.N f) (128 * (61 + d.dy f).toNat)) 0)
  && (decide (disp (d.p.w f) = ⟨d.dx, d.dy f⟩ ∧ 0 ≤ d.dy f)
  && ((allBelow 37 fun i => d.A f ((i : Int) - 28) (-12) == PW ((i : Int) - 28) 0 || decide (i < 16))
  && (allBelow 52 fun i => (if d.p.corner then d.A f (d.dx - 8) (d.dy f - 12 + i) == PW ((i : Int) - 12) 0
      else d.A f (d.dx - 12 + i) (d.dy f + 8) == PW ((i : Int) - 12) 0)))))))
end Langton.Design
