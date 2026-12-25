import LangtonAnt.Design.Theorem4
import Thm12.Main
/-
定理12のLean化 10: 仮定が空でないこと。角だけの部品4つでできた渦は、定理12の仮定をすべて満たし、
そのような渦に入る、黒が有限個の盤面が実際にある。
渦の側の定義と定理 (`Langton.Spiral`, `Langton.ring_iff`) は `LangtonAnt/` にある。
-/
set_option maxRecDepth 100000
namespace Thm12
open Langton (Pt turnAt table nth Follows Spiral)

/-- 同じ盤面を、こちらの型に写す -/
def toS (s : Langton.State) : State := ⟨s.black, s.x, s.y, s.dx, s.dy⟩

theorem at_toS (s : Langton.State) (t : Nat) : at_ (toS s) t = toS (Langton.run t s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Langton.run_succ, at_, ih]; rfl

theorem b_toS (s : Langton.State) (t : Nat) : b (toS s) t = turnAt s t := by
  unfold b; rw [at_toS]; rfl
theorem p_toS (s : Langton.State) (t : Nat) : p (toS s) t = ⟨(Langton.run t s).x, (Langton.run t s).y⟩ := by
  unfold p; rw [at_toS]; rfl
theorem d_toS (s : Langton.State) (t : Nat) : d (toS s) t = ⟨(Langton.run t s).dx, (Langton.run t s).dy⟩ := by
  unfold d; rw [at_toS]; rfl

theorem turns_toS (s : Langton.State) (t n : Nat) : turns (toS s) t n = Langton.turns s t n := by
  unfold turns Langton.turns; apply List.map_congr_left; intro j _; exact b_toS s _

/-! ## 壁の語 -/

theorem V_keeps : Keeps Langton.V := by
  intro v; simp [Langton.V, turnW, tv]

theorem wall_tail : ∀ e, e < 32 → Langton.wall e (32 - e) = Langton.V.drop e := by decide +kernel

theorem wall_rep (k : Nat) : Langton.wall 0 (32*k) = rep k Langton.V := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 32*(k+1) = 32 + 32*k by omega, Langton.wall_add, Langton.wall_mod, ih, Langton.wall_take 32 (by decide)]; rfl

theorem wall_mods (e n k : Nat) : Langton.wall (e + 32*k) n = Langton.wall e n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show e + 32*(k+1) = e + 32*k + 32 by omega, Langton.wall_mod, ih]

/-- 表の角は、どちらの語でも本物 -/
theorem corner_break : ∀ p ∈ table, p.corner = true → ∀ f, ∃ z, z < 400 ∧
    biinf Langton.V (p.w f) Langton.V ((z:Nat):Int) ≠ biinf Langton.V (p.w f) Langton.V (((z:Nat):Int) - 32) := by
  have : ∀ p ∈ table, p.corner = true → ∀ f, (List.range 400).any (fun z =>
      biinf Langton.V (p.w f) Langton.V ((z:Nat):Int) != biinf Langton.V (p.w f) Langton.V (((z:Nat):Int) - 32)) = true := by
    decide +kernel
  intro p hp hc f
  have h := this p hp hc f
  rw [List.any_eq_true] at h
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, List.mem_range.1 h1, by simpa using h2⟩

theorem corner_genuine {p : Langton.Part} (hp : p ∈ table) (hc : p.corner = true) (f : Bool) :
    Genuine Langton.V (p.w f) Langton.V := by
  obtain ⟨z, _, hz⟩ := corner_break p hp hc f
  intro ⟨P, hP, h⟩
  have back : ∀ (k : Nat) (x : Int), biinf Langton.V (p.w f) Langton.V x = biinf Langton.V (p.w f) Langton.V (x - k*P) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [ih x, ← h (x - (k+1 : Nat)*P)]
      congr 1; rw [Int.natCast_succ, Int.add_mul]; omega
  have hzP : ((z:Int)) - ((z+1 : Nat):Int)*P < 0 := by
    have : (z+1)*1 ≤ (z+1)*P := Nat.mul_le_mul_left _ hP
    rw [← Int.natCast_mul]; omega
  apply hz
  rw [back (z+1) z, back (z+1) (z - 32), show (z:Int) - 32 - (z+1 : Nat)*P = (z:Int) - (z+1 : Nat)*P - 32 by omega]
  generalize (z:Int) - (z+1 : Nat)*P = x at hzP
  unfold biinf
  rw [if_pos hzP, if_pos (by omega), show (Langton.V.length : Int) = 32 by decide]
  congr 2; omega


/-! ## 渦の1つの部分を、時刻と位置で書き直す -/

section
variable {s : Langton.State} {P : List Langton.Part} {t len : Nat → Nat} {f : Nat → Bool}

/-- 第 `n` 部分の語 -/
def wd (P : List Langton.Part) (f : Nat → Bool) (n : Nat) : List Bool := (nth P n).w (f n)
/-- 語の始まる時刻 -/
def Sg (P : List Langton.Part) (t : Nat → Nat) (f : Nat → Bool) (n : Nat) : Nat := t n - (nth P n).ent (f n)
/-- 壁のくり返しの数 -/
def rp (P : List Langton.Part) (len : Nat → Nat) (f : Nat → Bool) (n : Nat) : Nat :=
  ((nth P n).ext (f n) + len n) / 32 - 1

theorem seg (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (n : Nat)
    (h0 : 2 ≤ ((nth P n).ext (f n) + len n) / 32) (h1 : 2 ≤ ((nth P (n+1)).ext (f (n+1)) + len (n+1)) / 32) :
    Langton.turns s (Sg P t f (n+1)) (wd P f (n+1)).length = wd P f (n+1) ∧
    Langton.turns s (Sg P t f (n+1) + (wd P f (n+1)).length) (32 * rp P len f (n+1)) = rep (rp P len f (n+1)) Langton.V ∧
    Sg P t f (n+2) = Sg P t f (n+1) + (wd P f (n+1)).length + 32 * rp P len f (n+1) ∧
    Langton.pos (Langton.run (Sg P t f (n+1)) s) = Langton.org s P t f (n+1) ∧
    Langton.hdg (Langton.run (Sg P t f (n+1)) s) = Langton.dir s P t f (n+1) := by
  have T0 := Langton.table_facts _ (Langton.nth_mem hP n) (f n)
  have T1 := Langton.table_facts _ (Langton.nth_mem hP (n+1)) (f (n+1))
  have T2 := Langton.table_facts _ (Langton.nth_mem hP (n+1+1)) (f (n+1+1))
  have n0 := h.next n; have n1 := h.next (n+1)
  have w0 := h.word n; have w1 := h.word (n+1)
  have p0 := h.phase n; have p1 := h.phase (n+1)
  obtain ⟨c1, c2, c3, _⟩ := T1
  have c2' := T2.2.1
  have x0 := T0.2.2.1
  -- 入口の側: 前の壁の終わりの ent 歩
  have hin : Langton.turns s (Sg P t f (n+1)) ((nth P (n+1)).ent (f (n+1))) = Langton.V.take ((nth P (n+1)).ent (f (n+1))) := by
    unfold Sg
    generalize hE : (nth P (n+1)).ent (f (n+1)) = E at *
    generalize hX : (nth P n).ext (f n) = X at *
    generalize ((nth P n).core (f n)) = C at *
    obtain ⟨y, hy⟩ : ∃ y, len n = y + E := ⟨len n - E, by omega⟩
    rw [hy, show C.length + (y + E) = C.length + y + E by omega, Langton.turns_add, Langton.wall_add,
      ← List.append_assoc] at w0
    have := (List.append_inj' w0 (by rw [Langton.turns_length, Langton.wall_length])).2
    rw [show t (n+1) - E = t n + (C.length + y) by omega, this]
    have k : X + y = 0 + 32 * ((X + len n)/32) := by omega
    rw [k, wall_mods, Langton.wall_take _ (by omega)]
  have hle : (nth P (n+1)).ent (f (n+1)) ≤ t (n+1) := by omega
  have hSt : Sg P t f (n+1) + (nth P (n+1)).ent (f (n+1)) = t (n+1) := by unfold Sg; omega
  -- 芯と、その後の壁
  have hlen : len (n+1) = (32 - (nth P (n+1)).ext (f (n+1))) + 32 * rp P len f (n+1) + (nth P (n+1+1)).ent (f (n+1+1)) := by
    unfold rp; omega
  have hw : (wd P f (n+1)).length = (nth P (n+1)).ent (f (n+1)) + ((nth P (n+1)).core (f (n+1))).length
      + (32 - (nth P (n+1)).ext (f (n+1))) := by
    unfold wd; rw [c1, List.length_append, List.length_append, List.length_take, List.length_drop, show Langton.V.length = 32 by decide]
    omega
  have hSt' : Sg P t f (n+1+1) + (nth P (n+1+1)).ent (f (n+1+1)) = t (n+1+1) := by unfold Sg; omega
  rw [hlen, Langton.wall_add, Langton.wall_add, wall_tail _ c3,
    show (nth P (n+1)).ext (f (n+1)) + (32 - (nth P (n+1)).ext (f (n+1))) = 32 by omega,
    show Langton.wall 32 (32 * rp P len f (n+1)) = Langton.wall 0 (32 * rp P len f (n+1)) from Langton.wall_mod 0 _, wall_rep] at w1
  have hS2 : Sg P t f (n+2) = Sg P t f (n+1) + (wd P f (n+1)).length + 32 * rp P len f (n+1) := by
    show Sg P t f (n+1+1) = _; rw [hw]; omega
  generalize hC : (nth P (n+1)).core (f (n+1)) = C at *
  generalize hE : (nth P (n+1)).ent (f (n+1)) = E at *
  generalize hX : (nth P (n+1)).ext (f (n+1)) = X at *
  generalize rp P len f (n+1) = a at *
  generalize (nth P (n+1+1)).ent (f (n+1+1)) = E' at *
  rw [show C.length + (32 - X + 32*a + E') = C.length + ((32 - X) + (32*a + E')) by omega,
    Langton.turns_add, Langton.turns_add, Langton.turns_add, List.append_assoc] at w1
  have hrl : (rep a Langton.V).length = 32 * a := by rw [rep_length, show Langton.V.length = 32 by decide]; omega
  have i1 := List.append_inj w1 (by rw [Langton.turns_length])
  have i2 := List.append_inj i1.2 (by rw [Langton.turns_length, List.length_drop, show Langton.V.length = 32 by decide])
  have i3 := List.append_inj i2.2 (by rw [Langton.turns_length, hrl])
  have hwd : wd P f (n+1) = Langton.V.take E ++ C ++ Langton.V.drop X := c1
  have r1 : Langton.turns s (Sg P t f (n+1)) (wd P f (n+1)).length = wd P f (n+1) := by
    rw [hw, Langton.turns_add, Langton.turns_add, hin, hSt, i1.1,
      show Sg P t f (n+1) + (E + C.length) = t (n+1) + C.length by omega, i2.1, hwd]
  refine ⟨r1, ?_, hS2, ?_⟩
  · rw [show Sg P t f (n+1) + (wd P f (n+1)).length = t (n+1) + C.length + (32 - X) by omega]; exact i3.1
  · have a1 := Langton.pose_run s (Sg P t f (n+1)) E
    rw [hin, hSt] at a1
    have a2 := Langton.walk_before (Langton.V.take E) (Langton.pos (Langton.run (t (n+1)) s)) (Langton.hdg (Langton.run (t (n+1)) s))
    rw [a1] at a2
    have := Langton.walk_inj a2
    unfold Langton.org Langton.dir Langton.origin Langton.dirAt
    rw [hE]; exact ⟨this.1.symm, this.2.symm⟩


/-! ## 角だけの部品4つの渦 -/

/-- 縦横のずれが `c` 以下 -/
def Cl (u v : Pt) (c : Int) : Prop := -c ≤ u.x - v.x ∧ u.x - v.x ≤ c ∧ -c ≤ u.y - v.y ∧ u.y - v.y ≤ c

/-- 外向きの座標 -/
def dt (h z : Pt) : Int := h.x * z.x + h.y * z.y

theorem all_corner (hl : P.length = 4) (h4 : Langton.nCorners P = 4) (n : Nat) : (nth P n).corner = true := by
  have h := List.length_filter_eq_length_iff.1 (show (P.filter (·.corner)).length = P.length by rw [hl]; exact h4)
  apply h
  unfold nth
  have : n % P.length < P.length := Nat.mod_lt _ (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; exact List.getElem_mem this

theorem speed_corner : ∀ p ∈ table, p.corner = true → p.speed = 1 := by decide +kernel
theorem sh_small : ∀ p ∈ table, ∀ f, -6 ≤ p.sh f ∧ p.sh f ≤ 6 := by decide +kernel
theorem wd_len : ∀ p ∈ table, ∀ f, (p.w f).length ≤ 464 := by decide +kernel

theorem blocks_grow (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (hl : P.length = 4) (h4 : Langton.nCorners P = 4)
    (hu : Langton.Unit4 (Langton.hdg s)) (n : Nat) :
    2 * (n / 8) ≤ ((nth P n).ext (f n) + len n) / 32 := by
  have st : ∀ k, Langton.blocks P len f (k+8) = Langton.blocks P len f k + 2 := fun k => by
    have := h.blocks_lap2 hP h4 hu k
    rw [hl, if_pos (all_corner hl h4 k), speed_corner _ (Langton.nth_mem hP _) (all_corner hl h4 _)] at this
    rw [show k+4+4 = k+8 by omega] at this; omega
  have it : ∀ j k, Langton.blocks P len f (k+8*j) = Langton.blocks P len f k + 2*j := fun j => by
    induction j with
    | zero => intro k; simp
    | succ j ih => intro k; rw [show k+8*(j+1) = k+8*j+8 by omega, st, ih]; omega
  have a1 := it (n/8) (n%8)
  rw [show n%8+8*(n/8) = n by omega] at a1
  have a2 := Langton.blocks_ge (P := P) (len := len) (f := f) (n%8)
  unfold Langton.blocks at a1 a2; omega

theorem seg17 (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (hl : P.length = 4) (h4 : Langton.nCorners P = 4)
    (hu : Langton.Unit4 (Langton.hdg s)) (k : Nat) :
    Langton.turns s (Sg P t f (k+17)) (wd P f (k+17)).length = wd P f (k+17) ∧
    Langton.turns s (Sg P t f (k+17) + (wd P f (k+17)).length) (32 * rp P len f (k+17)) = rep (rp P len f (k+17)) Langton.V ∧
    Sg P t f (k+18) = Sg P t f (k+17) + (wd P f (k+17)).length + 32 * rp P len f (k+17) ∧
    Langton.pos (Langton.run (Sg P t f (k+17)) s) = Langton.org s P t f (k+17) ∧
    Langton.hdg (Langton.run (Sg P t f (k+17)) s) = Langton.dir s P t f (k+17) :=
  seg h hP (k+16) (by have := blocks_grow h hP hl h4 hu (k+16); omega)
    (by have := blocks_grow h hP hl h4 hu (k+16+1); omega)

/-- 渦の、壁が十分長くなった所 (第17部分) から先の分け方 -/
def spiralLaps (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (hl : P.length = 4) (h4 : Langton.nCorners P = 4)
    (hu : Langton.Unit4 (Langton.hdg s)) : Laps (toS s) 4 where
  u k := wd P f (k+17)
  W _ := Langton.V
  a k := rp P len f (k+17)
  S k := Sg P t f (k+17)
  W_ne _ _ := by decide
  W_keeps _ _ := V_keeps
  succ k := by
    have := (seg17 h hP hl h4 hu k).2.2.1
    rw [List.length_append, rep_length, show Langton.V.length = 32 by decide,
      show k+1+17 = k+18 by omega, this]; omega
  word k := by
    obtain ⟨a1, a2, a3, _⟩ := seg17 h hP hl h4 hu k
    rw [show k+1+17 = k+18 by omega, a3, turns_toS]
    rw [show Sg P t f (k+17) + (wd P f (k+17)).length + 32 * rp P len f (k+17) - Sg P t f (k+17)
      = (wd P f (k+17)).length + 32 * rp P len f (k+17) by omega, Langton.turns_add, a1, a2]

/-- 部分の中のマスの位置 -/
theorem cell (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (hl : P.length = 4) (h4 : Langton.nCorners P = 4)
    (hu : Langton.Unit4 (Langton.hdg s)) (hs : Unit4 (toS s)) (k τ : Nat)
    (h1 : Sg P t f (k+17) ≤ τ) (h2 : τ ≤ Sg P t f (k+18)) :
    ∃ j, j ≤ rp P len f (k+17) ∧ Cl (Langton.pos (Langton.run τ s)) ((Langton.org s P t f (k+17)).add
      ((Langton.dir s P t f (k+18)).mul ⟨0, 4*(j:Nat)⟩)) 500 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := seg17 h hP hl h4 hu k
  have hd := (h.org_next hP (k+17)).1
  have hw := wd_len _ (Langton.nth_mem hP (k+17)) (f (k+17))
  change (wd P f (k+17)).length ≤ 464 at hw
  -- 2つの時刻の位置の差
  have near : ∀ x y : Nat, x ≤ y → ∀ c : Nat, y ≤ x + c → Cl (Langton.pos (Langton.run y s)) (Langton.pos (Langton.run x s)) c := by
    intro x y g1 c g2
    have := p_near' hs (t := y) (u := x) (n := c) g2 (by omega)
    rw [p_toS, p_toS, V.nrm_le] at this
    simp only [V.sub_x, V.sub_y] at this
    simp only [Cl, Langton.pos]; omega
  by_cases hτ : τ < Sg P t f (k+17) + (wd P f (k+17)).length
  · refine ⟨0, by omega, ?_⟩
    have := near _ _ h1 464 (by omega)
    rw [a4] at this
    simp only [Cl, Langton.Pt.add, Langton.Pt.mul] at *; simp; omega
  · -- 壁の中
    obtain ⟨j, i, hji, hi⟩ : ∃ j i, τ = Sg P t f (k+17) + (wd P f (k+17)).length + 32*j + i ∧ i < 32 :=
      ⟨(τ - (Sg P t f (k+17) + (wd P f (k+17)).length))/32, (τ - (Sg P t f (k+17) + (wd P f (k+17)).length))%32,
        by omega, by omega⟩
    have hj : j ≤ rp P len f (k+17) := by omega
    refine ⟨j, hj, ?_⟩
    have b1 := Langton.pose_run s (Sg P t f (k+17)) (wd P f (k+17)).length
    rw [a1, a4, a5] at b1
    have b2 := Langton.pose_run s (Sg P t f (k+17) + (wd P f (k+17)).length) (32*j)
    have b3 : Langton.turns s (Sg P t f (k+17) + (wd P f (k+17)).length) (32*j) = Langton.wall 0 (32*j) := by
      rw [← wall_rep, show 32 * rp P len f (k+17) = 32*j + 32*(rp P len f (k+17) - j) by omega, Langton.turns_add,
        Langton.wall_add] at a2
      exact (List.append_inj a2 (by rw [Langton.turns_length, Langton.wall_length])).1
    have b4 := congrArg Prod.snd b1
    rw [Langton.walk_eq] at b4
    dsimp only at b4
    rw [show wd P f (k+17) = (nth P (k+17)).w (f (k+17)) from rfl, ← hd] at b4
    have b5 := Langton.walk_wall j (Langton.pos (Langton.run (Sg P t f (k+17) + (wd P f (k+17)).length) s))
      (Langton.hdg (Langton.run (Sg P t f (k+17) + (wd P f (k+17)).length) s)) []
    rw [List.append_nil] at b5
    rw [b3, b5] at b2
    have b6 := congrArg Prod.fst b2
    dsimp only [Langton.walk] at b6
    rw [show Langton.hdg (Langton.run (Sg P t f (k+17) + (wd P f (k+17)).length) s) = Langton.dir s P t f (k+18) from b4] at b6
    have n1 := near _ τ (show Sg P t f (k+17) + (wd P f (k+17)).length + 32*j ≤ τ by omega) 32 (by omega)
    have n2 := near _ _ (show Sg P t f (k+17) ≤ Sg P t f (k+17) + (wd P f (k+17)).length by omega) 464 (by omega)
    rw [b6] at n1; rw [a4] at n2
    simp only [Cl, Langton.Pt.add] at *
    omega

/-! ## 仮定を1つずつ確かめる -/

theorem dt_mul {h : Pt} (hh : Langton.Unit4 h) (v : Pt) : dt h (h.mul v) = v.x := by
  rcases hh with e | e | e | e <;> rw [e] <;> simp [dt, Pt.mul]

/-- **角だけの部品4つの渦は、定理12の仮定をすべて満たす。** -/
theorem spiral_hyp (h : Follows s P t len f) (hP : ∀ p ∈ P, p ∈ table) (hl : P.length = 4) (h4 : Langton.nCorners P = 4)
    (hu : Langton.Unit4 (Langton.hdg s)) (hs : Unit4 (toS s)) (hfin : ∃ k, Langton.HasBlack k s) :
    Hyp (spiralLaps h hP hl h4 hu) (fun _ => true) := by
  obtain ⟨L, hL⟩ : ∃ L, L = spiralLaps h hP hl h4 hu := ⟨_, rfl⟩
  have LS : ∀ k, L.S k = Sg P t f (k+17) := fun k => by rw [hL]; rfl
  have Lu : ∀ k, L.u k = wd P f (k+17) := fun k => by rw [hL]; rfl
  have LW : ∀ k, L.W k = Langton.V := fun k => by rw [hL]; rfl
  have La : ∀ k, L.a k = rp P len f (k+17) := fun k => by rw [hL]; rfl
  rw [← hL]
  -- 向きと始点
  obtain ⟨D, hD⟩ : ∃ D : Nat → Pt, ∀ k, D k = Langton.dir s P t f (k+17) := ⟨_, fun _ => rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : Nat → Pt, ∀ k, o k = Langton.org s P t f (k+17) := ⟨_, fun _ => rfl⟩
  have pS : ∀ k, p (toS s) (L.S k) = ⟨(o k).x, (o k).y⟩ := fun k => by
    have := (seg17 h hP hl h4 hu k).2.2.2.1
    rw [LS, p_toS, ho, ← this]; rfl
  have DU : ∀ k, Langton.Unit4 (D k) := fun k => by
    rw [hD, ← (seg17 h hP hl h4 hu k).2.2.2.2]
    have := U_d hs (Sg P t f (k+17))
    rw [d_toS] at this
    simp only [U, V.eq_iff] at this
    simp only [Langton.Unit4, Langton.hdg, Pt.mk.injEq]; omega
  have D1 : ∀ k, D (k+1) = (D k).mul ⟨0, 1⟩ := fun k => by
    have := (h.org_next hP (k+17)).1
    rw [Langton.rotn_table (Langton.nth_mem hP _), if_pos (all_corner hl h4 _)] at this
    rw [hD, hD, ← this, show k+1+17 = k+17+1 by omega]
  have D4 : ∀ k, D (k+4) = D k := fun k => by
    have := h.dir_lap hP h4 (k+17); rw [hl] at this
    rw [hD, hD, ← this, show k+4+17 = k+17+4 by omega]
  have Dm : ∀ r k, D (k+4*r) = D k := fun r => by
    induction r with
    | zero => intro k; rfl
    | succ r ih => intro k; rw [show k+4*(r+1) = k+4*r+4 by omega, D4, ih]
  have Dmod : ∀ k k', k % 4 = k' % 4 → D k = D k' := fun k k' e => by
    have a1 := Dm (k/4) (k%4); have a2 := Dm (k'/4) (k'%4)
    rw [show k%4 + 4*(k/4) = k by omega] at a1
    rw [show k'%4 + 4*(k'/4) = k' by omega] at a2
    rw [a1, a2, e]
  have o4 : ∀ k, ∃ z, -6 ≤ z ∧ z ≤ 6 ∧ o (k+4) = (o k).add ((D k).mul ⟨2, z⟩) := fun k => by
    have := h.org_lap (k+17); rw [hl] at this
    have hsh := sh_small _ (Langton.nth_mem hP (k+17)) (f (k+17))
    exact ⟨_, hsh.1, hsh.2, by rw [ho, ho, hD, ← this, show k+4+17 = k+17+4 by omega]⟩
  have cl : ∀ k τ, L.S k ≤ τ → τ ≤ L.S (k+1) → ∃ j, j ≤ L.a k ∧
      Cl (Langton.pos (Langton.run τ s)) ((o k).add ((D (k+1)).mul ⟨0, 4*(j:Nat)⟩)) 500 := fun k τ g1 g2 => by
    rw [LS] at g1 g2
    obtain ⟨j, a1, a2⟩ := cell h hP hl h4 hu hs k τ g1 (by rwa [show k+1+17 = k+18 by omega] at g2)
    exact ⟨j, by rw [La]; exact a1, by rw [ho, hD, show k+1+17 = k+18 by omega]; exact a2⟩
  -- 次の始点
  have o1 : ∀ k, Cl (o (k+1)) ((o k).add ((D (k+1)).mul ⟨0, 4*(L.a k : Nat)⟩)) 1000 := fun k => by
    have a1 := (h.org_next hP (k+17)).2
    have a3 := (seg17 h hP hl h4 hu k)
    have b1 := Langton.pose_run s (Sg P t f (k+17)) (wd P f (k+17)).length
    rw [a3.1, a3.2.2.2.1, a3.2.2.2.2, Langton.walk_eq] at b1
    have b2 := congrArg Prod.fst b1
    dsimp only at b2
    have hw := wd_len _ (Langton.nth_mem hP (k+17)) (f (k+17))
    have n1 := p_near hs (Sg P t f (k+17)) (wd P f (k+17)).length
    rw [p_toS, p_toS, V.nrm_le] at n1
    have b3 := a3.2.2.2.1
    have e1 : Langton.blocks P len f (k+17) = (L.a k : Nat) := by
      have := blocks_grow h hP hl h4 hu (k+17)
      rw [La]; unfold Langton.blocks rp; omega
    rw [e1, show (nth P (k+17)).w (f (k+17)) = wd P f (k+17) from rfl, ← b2] at a1
    rw [ho, ho, hD, show k+1+17 = k+17+1 by omega, a1, ← b3]
    change (wd P f (k+17)).length ≤ 464 at hw
    simp only [V.sub_x, V.sub_y] at n1
    simp only [Cl, Pt.add, Langton.pos]
    omega
  -- 外向きの座標は、1周で2ずつ増える
  obtain ⟨oo, hoo⟩ : ∃ oo : Nat → Int, ∀ k, oo k = dt (D k) (o k) := ⟨_, fun _ => rfl⟩
  have oo4 : ∀ k, oo (k+4) = oo k + 2 := fun k => by
    obtain ⟨z, _, _, e⟩ := o4 k
    have := dt_mul (DU k) ⟨2, z⟩
    rw [hoo, hoo, D4, e]
    simp only [dt, Pt.add] at *
    rw [Int.mul_add, Int.mul_add]; omega
  have oor : ∀ r k, oo (k+4*r) = oo k + 2*r := fun r => by
    induction r with
    | zero => intro k; simp
    | succ r ih => intro k; rw [show k+4*(r+1) = k+4*r+4 by omega, oo4, ih]; omega
  obtain ⟨c3, hc3⟩ := bound_index (fun k => (oo k).natAbs) 4
  have oolow : ∀ k, 2*((k/4 : Nat):Int) - c3 ≤ oo k := fun k => by
    have a1 := hc3 (k%4) (Nat.mod_lt _ (by omega))
    have a2 := oor (k/4) (k%4)
    rw [show k%4 + 4*(k/4) = k by omega] at a2
    omega
  have Sge : ∀ n, n ≤ L.S n := fun n => by
    induction n with
    | zero => omega
    | succ n ih =>
      have := (seg17 h hP hl h4 hu n).2.2.1
      have hb := blocks_grow h hP hl h4 hu (n+17)
      have : 1 ≤ rp P len f (n+17) := by unfold rp; omega
      rw [LS] at ih ⊢; rw [show n+1+17 = n+18 by omega]; omega
  have cover : ∀ τ, ∃ n, τ < L.S n := fun τ => ⟨τ+1, by have := Sge (τ+1); omega⟩
  -- 壁の1回分のずれ
  have ldir : ∀ k, L.dir k = ⟨((D (k+1)).mul ⟨0,4⟩).x, ((D (k+1)).mul ⟨0,4⟩).y⟩ := fun k => by
    unfold Laps.dir Laps.e
    rw [LW, LS, Lu]
    obtain ⟨a1, a2, a3, a4, a5⟩ := seg17 h hP hl h4 hu k
    have hb := blocks_grow h hP hl h4 hu (k+17)
    have hr : 1 ≤ rp P len f (k+17) := by unfold rp; omega
    have b1 := Langton.pose_run s (Sg P t f (k+17)) (wd P f (k+17)).length
    rw [a1, a4, a5, Langton.walk_eq] at b1
    have b4 := congrArg Prod.snd b1
    dsimp only at b4
    have hdn := (h.org_next hP (k+17)).1
    rw [show (nth P (k+17)).w (f (k+17)) = wd P f (k+17) from rfl] at hdn
    rw [← hdn] at b4
    have b2 := Langton.pose_run s (Sg P t f (k+17) + (wd P f (k+17)).length) 32
    have b3 : Langton.turns s (Sg P t f (k+17) + (wd P f (k+17)).length) 32 = Langton.V := by
      rw [← wall_rep, show 32 * rp P len f (k+17) = 32 + 32*(rp P len f (k+17) - 1) by omega, Langton.turns_add,
        Langton.wall_add, Langton.wall_take 32 (by decide)] at a2
      exact (List.append_inj a2 (by rw [Langton.turns_length]; decide)).1
    rw [b3, Langton.walk_eq, Langton.V_disp.1, b4] at b2
    have b5 := congrArg Prod.fst b2
    dsimp only at b5
    rw [show Langton.V.length = 32 by decide, p_toS, p_toS, hD, show k+1+17 = k+17+1 by omega]
    have c1 := congrArg Pt.x b5; have c2 := congrArg Pt.y b5
    simp only [Langton.pos, Pt.add] at c1 c2
    rw [V.eq_iff]; simp only [V.sub_x, V.sub_y]; omega
  refine Hyp.of_all L cover ?_ ?_ ?_ ?_ ?_ ?_
  · -- 仮定1
    refine ⟨table.flatMap fun p => [p.w false, p.w true], fun n => ?_⟩
    rw [Lu, List.mem_flatMap]
    refine ⟨_, Langton.nth_mem hP (n+17), ?_⟩
    unfold wd; cases f (n+17) <;> simp
  · -- 仮定2
    intro B
    refine ⟨8*(B+1), fun n hn => ?_⟩
    have := blocks_grow h hP hl h4 hu (n+17)
    rw [La]; unfold rp; omega
  · -- 仮定3
    refine ⟨6, fun n => ?_⟩
    obtain ⟨z, a1, a2, a3⟩ := o4 n
    rw [pS, pS, a3, V.nrm_le]
    rcases DU n with e | e | e | e <;> rw [e] <;> simp [Pt.add, Pt.mul] <;> omega
  · -- 仮定4
    obtain ⟨kb, lb, _, _, hblack⟩ := hfin
    obtain ⟨Kb, hKb⟩ := list_bound (fun (z : Int × Int) K => z.1.natAbs ≤ K ∧ z.2.natAbs ≤ K) lb
      (fun z _ => ⟨max z.1.natAbs z.2.natAbs, by omega, by omega⟩)
    obtain ⟨K0, hK0⟩ : ∃ K0, K0 = (p (toS s) 0).nrm + L.S 0 := ⟨_, rfl⟩
    refine ⟨2601, 8*(c3 + Kb + K0 + 5000), fun n hn τ hτ => ?_⟩
    obtain ⟨j, _, cz⟩ := cl n τ hτ.1 (Nat.le_of_lt hτ.2)
    have co := o1 n
    have low := oolow (n+1)
    obtain ⟨z, hz⟩ : ∃ z, z = Langton.pos (Langton.run τ s) := ⟨_, rfl⟩
    have hpz : p (toS s) τ = ⟨z.x, z.y⟩ := by rw [p_toS, hz]; rfl
    rw [← hz] at cz
    have zout : oo (n+1) - 2000 ≤ dt (D (n+1)) z := by
      rw [hoo]
      rcases DU (n+1) with e | e | e | e <;> rw [e] at cz co ⊢ <;> simp [Cl, dt, Pt.add, Pt.mul] at cz co ⊢ <;> omega
    have zbig : ∀ K : Nat, z.x.natAbs ≤ K → z.y.natAbs ≤ K → dt (D (n+1)) z ≤ K := fun K g1 g2 => by
      rcases DU (n+1) with e | e | e | e <;> rw [e] <;> simp [dt] <;> omega
    refine ⟨?_, fun v hv e => ?_⟩
    · cases hbz : (toS s).black (p (toS s) τ).x (p (toS s) τ).y
      · rfl
      · exfalso
        rw [hpz] at hbz
        obtain ⟨K, k1, k2, k3⟩ := hKb _ ((hblack _ _).1 hbz)
        have := zbig Kb (Nat.le_trans k2 k1) (Nat.le_trans k3 k1); omega
    · have hvS : L.S 0 ≤ v := by
        rcases Nat.lt_or_ge v (L.S 0) with g | g
        · exfalso
          have := p_near hs 0 v
          rw [Nat.zero_add, e, hpz, V.nrm_le] at this
          simp only [V.sub_x, V.sub_y] at this
          have k0 := V.nrm_le.1 (Nat.le_refl (p (toS s) 0).nrm)
          have := zbig K0 (by omega) (by omega); omega
        · exact g
      obtain ⟨n', hn'⟩ := L.find hvS (cover v)
      have hnn : n' ≤ n := by
        rcases Nat.lt_or_ge n n' with g | g
        · have := L.S_mono (i := n+1) (j := n') g; have := hn'.1; have := hτ.2; omega
        · exact g
      obtain ⟨j', hj', cz'⟩ := cl n' v hn'.1 (Nat.le_of_lt hn'.2)
      have hzz : Langton.pos (Langton.run v s) = z := by
        rw [hpz, p_toS, V.eq_iff] at e; exact Langton.Pt.ext' e.1 e.2
      rw [hzz] at cz'
      have co' := o1 n'; have co'' := o1 (n'+1)
      have low' := oolow (n'+1)
      have back : ∀ κ, κ ≤ n+1 → κ % 4 = (n+1) % 4 → oo (n+1) ≤ oo κ + 5000 → n + 1 ≤ κ + 10000 := by
        intro κ g1 g2 g3
        have := oor ((n+1-κ)/4) κ
        rw [show κ + 4*((n+1-κ)/4) = n+1 by omega] at this; omega
      have hx := D1 (n'+1)
      have hx0 := D1 n'
      have cases4 : (n' % 4 = n % 4 ∨ n' % 4 = (n+1) % 4 ∨ (n'+1) % 4 = n % 4) ∧ n ≤ n' + 2601 * 4 := by
        rcases (show n' % 4 = n % 4 ∨ n' % 4 = (n+1) % 4 ∨ n' % 4 = (n+2) % 4 ∨ n' % 4 = (n+3) % 4 by omega) with g | g | g | g
        · have hd := Dmod (n'+1) (n+1) (by omega)
          have := back (n'+1) (by omega) (by omega) (by
            rw [hoo (n'+1)]; rw [← hd] at zout
            rcases DU (n'+1) with e | e | e | e <;> rw [e] at cz' co' zout ⊢ <;>
              simp [Cl, dt, Pt.add, Pt.mul] at cz' co' zout ⊢ <;> omega)
          exact ⟨Or.inl g, by omega⟩
        · have hd := Dmod n' (n+1) (by omega)
          have := back n' (by omega) (by omega) (by
            rw [hoo n']; rw [← hd] at zout; rw [hx0] at cz'
            rcases DU n' with e | e | e | e <;> rw [e] at cz' zout ⊢ <;>
              simp [Cl, dt, Pt.add, Pt.mul] at cz' zout ⊢ <;> omega)
          exact ⟨Or.inr (Or.inl g), by omega⟩
        · exfalso
          have hd := Dmod (n'+2) n (by omega)
          have hn1 := D1 n
          rw [← hd, hx] at hn1
          rw [hn1] at zout
          rw [hoo (n'+1)] at low'
          rcases DU (n'+1) with e | e | e | e <;> rw [e] at cz' co' zout low' <;>
            simp [Cl, dt, Pt.add, Pt.mul] at cz' co' zout low' <;> omega
        · have hd := Dmod (n'+2) (n+1) (by omega)
          have := back (n'+2) (by omega) (by omega) (by
            have ho2 := hoo (n'+2)
            rw [show n'+2 = n'+1+1 from rfl, hx] at ho2
            rw [show n'+2 = n'+1+1 from rfl, ho2]
            rw [← hd, show n'+2 = n'+1+1 from rfl, hx] at zout
            rw [hx] at co''
            have hj4 : (j':Int) ≤ (L.a n' : Int) := by omega
            rcases DU (n'+1) with e | e | e | e <;> rw [e] at cz' co' co'' zout ⊢ <;>
              simp [Cl, dt, Pt.add, Pt.mul] at cz' co' co'' zout ⊢ <;> omega)
          exact ⟨Or.inr (Or.inr (by omega)), by omega⟩
      exact ⟨n', hn', cases4.2, cases4.1⟩
  · -- 仮定5
    refine ⟨0, fun n _ => ?_⟩
    rw [ldir, ldir, D1 (n+1)]
    intro ⟨_, h2⟩
    rcases DU (n+1) with e | e | e | e <;> rw [e] at h2 <;> simp [Pt.mul] at h2
  · -- 仮定6
    refine ⟨0, fun n _ => ?_⟩
    rw [LW, LW, Lu]
    exact corner_genuine (Langton.nth_mem hP _) (all_corner hl h4 _) _

end

/-- **定理12の仮定は空ではない。** 黒が有限個の盤面で、6つの仮定をすべて満たし、壁が4本とも残るものがある。 -/
theorem hyp_satisfiable : ∃ s : Langton.State, (∃ k, Langton.HasBlack k s) ∧ Unit4 (toS s) ∧
    ∃ L : Laps (toS s) 4, Hyp L (fun _ => true) := by
  have hc : Langton.Closes [Langton.alpha, Langton.alpha, Langton.gamma, Langton.gamma] := by
    unfold Langton.Closes; decide +kernel
  have h4 : Langton.nCorners [Langton.alpha, Langton.alpha, Langton.gamma, Langton.gamma] = 4 := by decide +kernel
  have hP : ∀ p ∈ [Langton.alpha, Langton.alpha, Langton.gamma, Langton.gamma], p ∈ table := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [table]
  have ho : Langton.Ordered [Langton.alpha, Langton.alpha, Langton.gamma, Langton.gamma] := by
    intro i hi
    have := all_corner (P := [Langton.alpha, Langton.alpha, Langton.gamma, Langton.gamma]) rfl h4 i
    rw [hi] at this; cases this
  obtain ⟨s, hu, hk, _, _, t, len, f, h⟩ := (Langton.ring_iff hP h4).2 ⟨hc, ho⟩
  have hs : Unit4 (toS s) := by
    simp only [Langton.Unit4, Langton.hdg, Pt.mk.injEq] at hu
    simp only [Unit4, toS]; omega
  exact ⟨s, hk, hs, _, spiral_hyp h hP rfl h4 hu hs hk⟩

/-- 角だけの部品4つの渦では、`R(t)/√t` は正の数に収束する (定理12の適用例) -/
theorem spiral_sqrt {s : Langton.State} {P : List Langton.Part} (hS : Spiral s P) (hl : P.length = 4)
    (hs : Unit4 (toS s)) (hk : ∃ k, Langton.HasBlack k s) : SqrtLimit (toS s) := by
  obtain ⟨hP, h4, t, len, f, h⟩ := hS
  have hu : Langton.Unit4 (Langton.hdg s) := by
    simp only [Langton.Unit4, Langton.hdg, Pt.mk.injEq]
    simp only [Unit4, toS] at hs; omega
  exact (theorem12 hs (by omega) _ _ (spiral_hyp h hP hl h4 hu hs hk)).2 ⟨0, by omega, rfl⟩

end Thm12
#print axioms Thm12.hyp_satisfiable
#print axioms Thm12.spiral_sqrt
