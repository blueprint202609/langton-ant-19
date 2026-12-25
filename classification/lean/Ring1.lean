/-
環が1重であること (notes/ASSUMPTIONS.ja.md の R2c) に使う、壁 V の有限の事実。Lean 4 core のみ。
V を北向きから歩かせる。V は向きを変えずに西へ4マス進み、踏む行は y = -4..0 (外側は北、+y)。
-/
set_option maxRecDepth 100000
namespace Ring1

/-- 壁の語 V。true が左 (L) -/
def V : List Bool :=
  [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false]

theorem V_length : V.length = 32 := by decide

/-- V を `n` 回くり返して歩いた位置の列 (はじめの位置を含む)。向きは (dx, dy)。左は (dx,dy) ↦ (-dy,dx) -/
def walkAux : List Bool → Int → Int → Int → Int → List (Int × Int)
  | [], x, y, _, _ => [(x, y)]
  | c :: w, x, y, dx, dy =>
    let dx' := if c then -dy else dy
    let dy' := if c then dx else -dx
    (x, y) :: walkAux w (x + dx') (y + dy') dx' dy'

def rep : Nat → List Bool
  | 0 => []
  | n + 1 => V ++ rep n

/-- 7回くり返した道 (225 個の位置) -/
def W7 : List (Int × Int) := walkAux (rep 7) 0 0 0 1

def letter (t : Nat) : Bool := V.getD (t % 32) false

/-- 時刻 `t` の位置 -/
def pos (t : Nat) : Int × Int := W7.getD t (0, 0)

/-- 1回のずれは (-4, 0)、7回とも同じ -/
theorem shift : ∀ t, t < 192 → pos (t + 32) = ((pos t).1 - 4, (pos t).2) := by decide

/-- 時刻 `t` より前に、その位置を踏んだことがない -/
def Fresh (t : Nat) : Prop := ∀ u, u < t → pos u ≠ pos t
instance (t : Nat) : Decidable (Fresh t) := by unfold Fresh; exact Nat.decidableBallLT t _

/-- **事実1** 4回目の V の 17 歩目 (t = 96 + 16) で、アリは初めて踏むマスで左に曲がる。そのマスは、壁の踏む5行のうち
いちばん内側 (y = -4) の行にある。初めて踏むのに左へ曲がるので、そのマスは前に別の壁に塗られている。 -/
theorem fact1 : Fresh 112 ∧ letter 112 = true ∧ (pos 112).2 = -4 := by decide

/-- **事実2** 4回目の V の 6 歩目 (t = 96 + 5) で、アリは初めて踏むマスで左に曲がる。そのマスは y = -2 の行にある。 -/
theorem fact2 : Fresh 101 ∧ letter 101 = true ∧ (pos 101).2 = -2 := by decide

/-- 壁の踏む行は y = -4 から 0 まで -/
theorem rows : ∀ t, t < 225 → -4 ≤ (pos t).2 ∧ (pos t).2 ≤ 0 := by decide

/-- 1回のずれ (-4, 0) の分だけ x が離れた位置は、32 歩ごとにしか現れないので、さかのぼる範囲は2周で足りる:
1周 (32歩) に x は 4 減り、1周の中の x の幅は 5 (x の範囲 -4..1 を周ごとにずらしたもの)。 -/
theorem xrange : ∀ t, t < 32 → -4 ≤ (pos t).1 ∧ (pos t).1 ≤ 1 := by decide

/-- **事実3** 壁の真ん中の3行 (y = -3, -2, -1) では、x を4で割った余りのすべてを踏む。 -/
theorem fact3 : ∀ r : Fin 3, ∀ a : Fin 4, ∃ t, t < 32 ∧ (pos t).2 = -1 - (r : Int) ∧ ((pos t).1 - a) % 4 = 0 := by decide

/-! ## 単調に重なる場合: 前の壁はどれも内側 -/

/-- 前の壁 (V の道を (da, db) ずらしたもの、両側無限) が、マス c を踏む回数 -/
def visW (d : Int × Int) (c : Int × Int) : Nat :=
  ((List.range 32).filter fun s => (pos s).2 + d.2 = c.2 ∧ ((pos s).1 + d.1 - c.1) % 4 = 0).length

/-- 時刻 `t` (3周目より後) より前に、自分がそのマスを踏んだ回数。2周より前の訪問はない (xrange) -/
def own (t : Nat) : Nat := ((List.range t).filter fun u => pos u = pos t).length

/-- 前の壁の並び `X` の上で、壁 (ずらし 0) が4回目の V を正しく歩ける -/
def Cons (X : List (Int × Int)) : Prop :=
  ∀ t, t < 32 → (own (96 + t) + (X.map fun d => visW d (pos (96 + t))).sum) % 2 = (if letter (96 + t) then 1 else 0)
instance (X : List (Int × Int)) : Decidable (Cons X) := by unfold Cons; exact Nat.decidableBallLT 32 _

/-- 内側 j+1 行目 (j = 0..3) の壁の、壁にそうずれ。`a < 4` ならずれ a の壁が1枚、`a = 4` なら壁なし -/
def lev (a : Fin 5) (j : Int) : List (Int × Int) := if (a : Nat) < 4 then [((a : Int), -1 - j)] else []

def stateW (a0 a1 a2 a3 : Fin 5) : List (Int × Int) := lev a0 0 ++ lev a1 1 ++ lev a2 2 ++ lev a3 3

/-- **事実4** 前の壁が内側の4行の中に、行ごとに高々1枚あるとき、正しく歩けるのは次の2通りだけ:
2行内側に、ずれ2の壁が1枚。4行内側には、ずれ0の壁があってもなくてもよい。ほかの行には壁がない。 -/
theorem fact4 : ∀ a0 a1 a2 a3 : Fin 5, Cons (stateW a0 a1 a2 a3) ↔
    ((a0 : Nat) = 4 ∧ (a1 : Nat) = 2 ∧ (a2 : Nat) = 4 ∧ ((a3 : Nat) = 4 ∨ (a3 : Nat) = 0)) := by decide

/-- 次の壁を (da, db) (db ≥ 1) だけ外に置いたとき、次の壁から見た前の壁の並び -/
def next (X : List (Int × Int)) (da db : Int) : List (Int × Int) :=
  ((X ++ [(0, 0)]).map fun (d : Int × Int) => ((d.1 - da) % 4, d.2 - db)).filter fun (d : Int × Int) => decide (-4 ≤ d.2)

/-- **事実5** 正しい2つの並びのどちらからでも、次の壁も正しく歩けるのは、(da, db) = (2, 2) のときだけ。
db は 1 から 5 まで調べる。db ≥ 5 では、次の壁から見て前の壁がなくなる (no_alone)。 -/
theorem fact5a : ∀ da : Fin 4, ∀ db : Fin 5, Cons (next [(2, -2)] (da : Int) ((db : Int) + 1)) →
    (da : Nat) = 2 ∧ (db : Nat) = 1 := by decide
theorem fact5b : ∀ da : Fin 4, ∀ db : Fin 5, Cons (next [(2, -2), (0, -4)] (da : Int) ((db : Int) + 1)) →
    (da : Nat) = 2 ∧ (db : Nat) = 1 := by decide
theorem next22a : next [(2, -2)] 2 2 = [(0, -4), (2, -2)] := by decide
theorem next22b : next [(2, -2), (0, -4)] 2 2 = [(0, -4), (2, -2)] := by decide

/-- 前の壁がないとき、壁は V を歩けない -/
theorem no_alone : ¬ Cons [] := by decide

/-! ## 一般の並び: 内側の行と真ん中の行 -/

/-- 3周より前 (32 歩より前) の自分の訪問は、4回目の V のマスに届かない。だから `own` は両側無限の道の訪問数と同じ -/
theorem far : ∀ u, u < 32 → ∀ t, t < 32 → pos u ≠ pos (96 + t) := by decide

theorem own112 : own 112 = 0 := by decide
theorem own101 : own 101 = 0 := by decide

/-- 行が `c.2` から外れたずれの壁は、マス `c` を踏まない -/
theorem visW_zero (d c : Int × Int) (h : ∀ s, s < 32 → (pos s).2 + d.2 ≠ c.2) : visW d c = 0 := by
  unfold visW
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro s hs
  have := h s (List.mem_range.mp hs)
  simp [this]

theorem sum_zero (X : List (Int × Int)) (f : Int × Int → Nat) (h : ∀ d ∈ X, f d = 0) : (X.map f).sum = 0 := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun d hd => h d (by simp [hd]))]

theorem rows32 : ∀ s, s < 32 → -4 ≤ (pos s).2 ∧ (pos s).2 ≤ 0 := fun s hs => rows s (by omega)

/-- **補題A (外へしか進まない)** 前の壁がどれも外側 (db ≥ 1) にあるなら、壁は V を歩けない。
いちばん内側の行 (y = -4) で、初めて踏むマスで左へ曲がる歩 (事実1) を、外側の壁は塗れないから。 -/
theorem no_all_outward (X : List (Int × Int)) (hX : ∀ d ∈ X, 1 ≤ d.2) : ¬ Cons X := by
  intro hc
  have h := hc 16 (by decide)
  have e : (96 + 16 : Nat) = 112 := rfl
  rw [e, own112] at h
  have hl : letter 112 = true := by decide
  have hp : (pos 112).2 = -4 := by decide
  rw [sum_zero X _ (fun d hd => visW_zero d _ (fun s hs => by
    have := rows32 s hs; have := hX d hd; omega)), hl] at h
  simp at h

/-- **補題B (2行より多くは飛ばさない)** 前の壁がどれも3行以上内側 (db ≤ -3) にあるなら、壁は V を歩けない。
y = -2 の行で、初めて踏むマスで左へ曲がる歩 (事実2) を、そこまで届く壁がないから。 -/
theorem no_all_far_inward (X : List (Int × Int)) (hX : ∀ d ∈ X, d.2 ≤ -3) : ¬ Cons X := by
  intro hc
  have h := hc 5 (by decide)
  have e : (96 + 5 : Nat) = 101 := rfl
  rw [e, own101] at h
  have hl : letter 101 = true := by decide
  have hp : (pos 101).2 = -2 := by decide
  rw [sum_zero X _ (fun d hd => visW_zero d _ (fun s hs => by
    have := rows32 s hs; have := hX d hd; omega)), hl] at h
  simp at h

end Ring1
