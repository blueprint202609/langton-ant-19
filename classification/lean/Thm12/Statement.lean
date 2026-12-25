import Thm12.Basic
/-
定理12のLean化 2: 主張に使う定義。対応は CLASSIFICATION.ja.md の5.2節と付録D.1。
-/
namespace Thm12

/-- 時刻 `t` から `n` 歩の曲がり方の列 (`true` が左 L、`false` が右 R) -/
def turns (s : State) (t n : Nat) : List Bool := (List.range n).map fun j => b s (t + j)

/-- 語 `w` の `k` 回のくり返し `w^k` -/
def rep : Nat → List Bool → List Bool
  | 0, _ => []
  | k + 1, w => w ++ rep k w

/-- 向き `v` から語 `w` のとおりに曲がった後の向き -/
def turnW : List Bool → V → V
  | [], v => v
  | c :: w, v => turnW w (tv c v)

/-- 向きを変えない語 -/
def Keeps (w : List Bool) : Prop := ∀ v, turnW w v = v

/-- 両側無限の列 `… l l l u r r r …`。`u` の先頭が 0 番 -/
def biinf (l u r : List Bool) (z : Int) : Bool :=
  if z < 0 then l.getD (z % l.length).toNat false
  else if z < u.length then u.getD z.toNat false
  else r.getD ((z - u.length) % r.length).toNat false

/-- 角 `u` が本物: 左に `l`、右に `r` を無限につないだ列が周期的でない -/
def Genuine (l u r : List Bool) : Prop :=
  ¬ ∃ P : Nat, 0 < P ∧ ∀ z : Int, biinf l u r (z + P) = biinf l u r z

/-- `v` と `w` が正反対の向き (平行で、内積が負) -/
def Opposite (v w : V) : Prop := v.x * w.y = v.y * w.x ∧ v.x * w.x + v.y * w.y < 0

/-- 壁が `m` 本ある周への分け方。部分の通し番号は `n = k m + (i - 1)` (`k` は周、`1 ≤ i ≤ m`) で、
`n % m` が種類。第 `n` 部分は時刻 `S n` に始まり、曲がり方は `u n (W (n % m))^(a n)`。 -/
structure Laps (s : State) (m : Nat) where
  u : Nat → List Bool
  W : Nat → List Bool
  a : Nat → Nat
  S : Nat → Nat
  W_ne : ∀ i, i < m → W i ≠ []
  W_keeps : ∀ i, i < m → Keeps (W i)
  succ : ∀ n, S (n+1) = S n + (u n ++ rep (a n) (W (n % m))).length
  word : ∀ n, turns s (S n) (S (n+1) - S n) = u n ++ rep (a n) (W (n % m))

namespace Laps
variable {s : State} {m : Nat} (L : Laps s m)

/-- 時刻 `t` が第 `n` 部分に入る -/
def In (n t : Nat) : Prop := L.S n ≤ t ∧ t < L.S (n+1)

/-- 第 `n` 部分の壁の始まる時刻 -/
def e (n : Nat) : Nat := L.S n + (L.u n).length

/-- 第 `n` 部分の壁の、1回分のずれ -/
def dir (n : Nat) : V := p s (L.e n + (L.W (n % m)).length) - p s (L.e n)

/-- 仮定1: 角の語は有限個の語から選ばれる -/
def H1 : Prop := ∃ l : List (List Bool), ∀ n, L.u n ∈ l

/-- 仮定2 (有界な壁を角に含めた後の形): どの壁も限りなく長くなる -/
def H2 : Prop := ∀ B, ∃ N, ∀ n, N ≤ n → B ≤ L.a n

/-- 仮定3: 同じ角の始点は、1周で一定の距離以内しか動かない -/
def H3 : Prop := ∃ C, ∀ n, (p s (L.S (n+m)) - p s (L.S n)).nrm ≤ C

/-- 種類が同じか隣 (`m` 番の隣は1番) -/
def Near (m n n' : Nat) : Prop := n' % m = n % m ∨ n' % m = (n+1) % m ∨ (n'+1) % m = n % m

/-- 仮定4: 十分先で読むマスは、はじめ白で、それまでの訪問はすべて、読む時点から `q` 周前までの、
同じ種類か隣の種類の部分によるもの -/
def H4 : Prop := ∃ q N, ∀ n, N ≤ n → ∀ t, L.In n t →
  s.black (p s t).x (p s t).y = false ∧
  ∀ v, v < t → p s v = p s t → ∃ n', L.In n' v ∧ n ≤ n' + q * m ∧ Near m n n'

/-- 仮定5: 続く2本の壁は、正反対の向きには進まない (十分先でだけ仮定する) -/
def H5 : Prop := ∃ N, ∀ n, N ≤ n → ¬ Opposite (L.dir n) (L.dir (n+1))

/-- 仮定6: 角は本物 (十分先でだけ仮定する) -/
def H6 : Prop := ∃ N, ∀ n, N ≤ n → Genuine (L.W (n % m)) (L.u (n+1)) (L.W ((n+1) % m))
end Laps

/-- 壁が1本も残らない場合の、周への分け方。第 `k` 周の曲がり方は `u k` -/
structure Laps0 (s : State) where
  u : Nat → List Bool
  S : Nat → Nat
  succ : ∀ k, S (k+1) = S k + (u k).length
  word : ∀ k, turns s (S k) (S (k+1) - S k) = u k
  /-- 周は、ある歩から先の時刻をすべて覆う -/
  cover : ∀ t, ∃ k, t < S k

namespace Laps0
variable {s : State} (L : Laps0 s)
def In (k t : Nat) : Prop := L.S k ≤ t ∧ t < L.S (k+1)
def H1 : Prop := ∃ l : List (List Bool), ∀ k, L.u k ∈ l
def H4 : Prop := ∃ q N, ∀ k, N ≤ k → ∀ t, L.In k t →
  s.black (p s t).x (p s t).y = false ∧
  ∀ v, v < t → p s v = p s t → ∃ k', L.In k' v ∧ k ≤ k' + q
end Laps0

/-! ## 有界な壁を角に含める前の番号で書いた仮定 -/

/-- 第 `n` 部分より前にある、残る壁の数。有界な壁を角に含めた後の番号になる。`blk long M M` は残る壁の数 `m`。
`long i` は、種類 `i` の壁が残る (限りなくのびる) かどうかの表。 -/
def blk (long : Nat → Bool) (M : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => blk long M n + (if long (n % M) = true then 1 else 0)

/-- `n` と `n'` は残る壁で、間に残る壁はない -/
def Consec (long : Nat → Bool) (M n n' : Nat) : Prop :=
  n < n' ∧ long (n % M) = true ∧ long (n' % M) = true ∧ ∀ k, n < k → k < n' → long (k % M) = false

/-- 定理12の仮定。`Laps s M` は、1周が `M` 個の部分からなる、もとの分け方。 -/
structure Hyp {s : State} {M : Nat} (L : Laps s M) (long : Nat → Bool) : Prop where
  /-- 分け方は、ある歩から先のすべての歩を覆う -/
  cover : ∀ t, ∃ n, t < L.S n
  /-- 仮定1: 角の語は有限個の語から選ばれる -/
  h1 : L.H1
  /-- 仮定2: 各 `a_i(k)` は、限りなく大きくなる -/
  h2 : ∀ i, i < M → long i = true → ∀ B, ∃ N, ∀ n, N ≤ n → n % M = i → B ≤ L.a n
  /-- か、有界かのどちらかである -/
  h2' : ∀ i, i < M → long i = false → ∃ B, ∀ n, n % M = i → L.a n ≤ B
  /-- 仮定3: 角の始点 (残る壁の終わり) は、1周で一定の距離以内しか動かない -/
  h3 : ∃ C, ∀ n, long (n % M) = true → (p s (L.S (n+M+1)) - p s (L.S (n+1))).nrm ≤ C
  /-- 仮定4: 十分先で読むマスは、はじめ白で、それまでの訪問はすべて、読む時点から `q` 周前までの、
  有界な壁を角に含めた後の番号で、同じ種類か隣の種類の部分によるもの -/
  h4 : ∃ q N, ∀ n, N ≤ n → ∀ t, L.In n t →
    s.black (p s t).x (p s t).y = false ∧
    ∀ v, v < t → p s v = p s t → ∃ n', L.In n' v ∧ n ≤ n' + q * M ∧
      Laps.Near (blk long M M) (blk long M n) (blk long M n')
  /-- 仮定5: 残る壁のうち、続く2本は正反対の向きには進まない -/
  h5 : ∃ N, ∀ n n', N ≤ n → Consec long M n n' → ¬ Opposite (L.dir n) (L.dir n')
  /-- 仮定6: 有界な壁を含めた後の角の語 (残る壁の終わりから、次に残る壁の始まりまで) は本物 -/
  h6 : ∃ N, ∀ n n', N ≤ n → Consec long M n n' →
    Genuine (L.W (n % M)) (turns s (L.S (n+1)) (L.e n' - L.S (n+1))) (L.W (n' % M))

/-- ハイウェイ型: いつか曲がり方が周期的になり、1周期ごとに0でない一定のずれを進む -/
def HighwayType (s : State) : Prop :=
  ∃ (T P : Nat) (v : V), 0 < P ∧ v ≠ 0 ∧ ∀ t, T ≤ t → b s (t + P) = b s t ∧ p s (t + P) = p s t + v

/-- `R(t)/√t` が正の数に収束する。整数の式では、正の整数 `A`, `B` があって、どの `q` についても、
十分大きい `t` で `|B R(t)² - A t| q ≤ t`。つまり `R(t)²/t → A/B > 0`、`R(t)/√t → √(A/B) > 0`。 -/
def SqrtLimit (s : State) : Prop :=
  ∃ A B : Nat, 0 < A ∧ 0 < B ∧ ∀ q : Nat, ∃ T, ∀ t, T ≤ t →
    ((B : Int) * (R s t : Int) ^ 2 - (A : Int) * t).natAbs * q ≤ t

end Thm12
