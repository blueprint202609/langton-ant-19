import Ring1
/-
壁1枚は、黒8マスの帯を (沿って2, 外へ2) だけ動かす操作であること、と、帯への分解の有限の事実。
notes/ASSUMPTIONS.ja.md 4.4節。Lean 4 core のみ。座標は (沿った位置 mod 4, 外向きの行)。
-/
set_option maxRecDepth 100000
namespace Band
open Ring1

abbrev Cell := Int × Int

/-- マスの種類 (沿った位置を 4 で割った余り, 行) -/
def key (c : Cell) : Cell := (c.1 % 4, c.2)

/-- 帯 B: 壁が通る前に黒であるべき8つの種類 -/
def Bl : List Cell := [(0,-3),(1,-3),(2,-4),(2,-3),(2,-2),(3,-4),(3,-3),(3,-2)]

def sh (S : List Cell) (d : Cell) : List Cell := S.map fun c => ((c.1 + d.1) % 4, c.2 + d.2)

/-- 白であるべき8つの種類は、帯を (2, 2) ずらしたもの -/
def Wl : List Cell := sh Bl (2, 2)

theorem Wl_eq : Wl = [(2,-1),(3,-1),(0,-2),(0,-1),(0,0),(1,-2),(1,-1),(1,0)] := by decide

/-- 4回目の V の各歩で、そのマスの、壁が通る前の色 (黒 = true) は、曲がり方と自分の前の訪問の偶奇で決まる -/
def before (t : Nat) : Bool := ((if letter (96 + t) then 1 else 0) + own (96 + t)) % 2 == 1

/-- **事実6** 4回目の V の 32 歩のどの歩でも、通る前に黒なのは、そのマスの種類が帯 B にあるときで、
白なのは W にあるとき。 -/
theorem before_band : ∀ t, t < 32 →
    (before t = true → key (pos (96 + t)) ∈ Bl) ∧ (before t = false → key (pos (96 + t)) ∈ Wl) := by decide

/-- **事実7** B と W の16の種類は、どれも、両側無限の V の道に奇数回踏まれる。だから壁1枚は、16の種類の色をちょうど反転する。
つまり、帯 B を白に、W を黒にする: 帯を (2, 2) だけ動かす。 -/
theorem odd_visits : ∀ c ∈ Bl ++ Wl, visW (0, 0) c % 2 = 1 := by decide

/-- 踏む種類は、この16だけ -/
theorem only16 : ∀ t, t < 32 → key (pos t) ∈ Bl ++ Wl := by decide

def inter (S T : List Cell) : List Cell := S.filter fun c => decide (c ∈ T)
def diff (S T : List Cell) : List Cell := S.filter fun c => decide (c ∉ T)

/-- B に触れ、W を避ける帯のずらし (行のずらしは -8..8 で調べた。3 以上ずらすと行が重ならない) -/
def cand : List Cell := [(0,-2),(0,-1),(0,0),(1,-2),(1,-1),(2,-1),(3,-2),(3,-1)]

theorem cand_complete : ∀ a : Fin 4, ∀ b : Fin 17,
    (inter (sh Bl ((a : Int), (b : Int) - 8)) Bl ≠ [] ∧ inter (sh Bl ((a : Int), (b : Int) - 8)) Wl = []) →
    ((a : Int), (b : Int) - 8) ∈ cand := by decide

def maxRow : List Cell → Int
  | [] => -100
  | c :: l => max c.2 (maxRow l)

def disjAll : List Cell → Bool
  | [] => true
  | d :: l => (l.all fun e => (inter (sh Bl d) (sh Bl e)).isEmpty) && disjAll l

def union (s : List Cell) : List Cell := s.flatMap fun d => sh Bl d

/-- 帯の並び `s` (互いに交わらない) で、壁の B を、帯 `s` と余りのマスで埋めるとき:
`s` が B 自身なら、それだけ。そうでなければ、余りを1つ以上使い、新しくできる余りは数が増えず、最高の行が下がる。 -/
def good (s : List Cell) : Bool :=
  if !disjAll s then true
  else if (0, 0) ∈ s then s == [(0, 0)]
  else
    let used := diff Bl (union s)
    let made := diff (union s) Bl
    !used.isEmpty && decide (made.length ≤ used.length) && (made.isEmpty || decide (maxRow made < maxRow used))

/-- 部分列すべて -/
def subs : List Cell → List (List Cell)
  | [] => [[]]
  | c :: l => (subs l).map (c :: ·) ++ subs l

theorem subs_len : (subs cand).length = 256 := by decide

/-- **事実8** 帯への分解の有限の事実 (帯の数に上限なし: cand の部分集合すべて) -/
theorem band_moves : ∀ s ∈ subs cand, good s = true := by decide

end Band
