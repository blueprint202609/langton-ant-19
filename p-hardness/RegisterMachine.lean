-- Contributed by Kenichi Osaki in issue #2 (Claude Code assisted).
-- https://github.com/blueprint202609/langton-ant-19/issues/2
import Blind
/-! レジスタ言語 `Run` / `LogSpace` の意味の確認。

`Run` は「プログラム全体の結果」を帰納的に述べた定義である。ここでは、同じプログラムを1命令ずつ実行する
ふつうの機械 `step1` を別に書き、次を示す。
1. `Run` の結果は、`step1` を有限回くり返して止まった結果と同じ（`run_iff`）。
2. 途中の「次にどこを実行するか」は、入力によらない有限個の候補 `places p` のどれか（`finite_control`）。
3. 使うレジスタは、プログラムに書かれた有限個 `used p` だけで、どの時点でも `B` 以下（`finite_control`）。
`B = (|w|+2)^c` なので、どの時点のようすも、有限個の状態と、決まった個数の O(log |w|) ビットの数で書ける。 -/
namespace Check18
open LogSpaceModel

/-- 実行中のようす：これから行う命令の列（先頭が次の命令）、レジスタ、これまでに書いた出力 -/
structure Conf where
  todo : List Prog
  regs : Regs
  out : List Bool

/-- 1命令ずつの実行。レジスタを `B` より上へ上げようとしたら行き詰まる。 -/
def step1 (w : List Bool) (B : Nat) : Conf → Option Conf
  | ⟨[],_,_⟩ => none
  | ⟨.skip::k,R,o⟩ => some ⟨k,R,o⟩
  | ⟨.inc r::k,R,o⟩ => if R r < B then some ⟨k,put R r (R r+1),o⟩ else none
  | ⟨.dec r::k,R,o⟩ => some ⟨k,put R r (R r-1),o⟩
  | ⟨.emit b::k,R,o⟩ => some ⟨k,R,o++[b]⟩
  | ⟨.seq p q::k,R,o⟩ => some ⟨p::q::k,R,o⟩
  | ⟨.ifz r p q::k,R,o⟩ => some ⟨(if R r = 0 then p else q)::k,R,o⟩
  | ⟨.ifbit r p q::k,R,o⟩ => some ⟨(if w.getD (R r) false = true then p else q)::k,R,o⟩
  | ⟨.ifend r p q::k,R,o⟩ => some ⟨(if w.length ≤ R r then p else q)::k,R,o⟩
  | ⟨.loop r p::k,R,o⟩ => some ⟨if R r = 0 then k else p::.loop r p::k,R,o⟩

/-- `c` から `step1` を有限回くり返して `d` に着く -/
inductive Reach (w : List Bool) (B : Nat) : Conf → Conf → Prop
  | refl {c} : Reach w B c c
  | head {c c' d} : step1 w B c = some c' → Reach w B c' d → Reach w B c d

theorem Reach.trans {w B c d e} (h : Reach w B c d) (g : Reach w B d e) : Reach w B c e := by
  induction h with
  | refl => exact g
  | head h _ ih => exact .head h (ih g)

/-! ### 1. `Run` は1命令ずつの実行と同じ -/

theorem reach_of_run {w B p R S a} (h : Run w B p R S a) : ∀ k o, Reach w B ⟨p::k,R,o⟩ ⟨k,S,o++a⟩ := by
  induction h with
  | skip => intro k o; rw [List.append_nil]; exact .head rfl .refl
  | inc h => intro k o; rw [List.append_nil]; exact .head (if_pos h) .refl
  | dec => intro k o; rw [List.append_nil]; exact .head rfl .refl
  | emit => intro k o; exact .head rfl .refl
  | seq _ _ i1 i2 =>
    intro k o; rw [← List.append_assoc]
    exact .head rfl ((i1 _ _).trans (i2 _ _))
  | ifz0 h _ i => intro k o; exact .head (by rw [step1, if_pos h]) (i k o)
  | ifz1 h _ i => intro k o; exact .head (by rw [step1, if_neg h]) (i k o)
  | bit1 h _ i => intro k o; exact .head (by rw [step1, if_pos h]) (i k o)
  | bit0 h _ i => intro k o; exact .head (by rw [step1, if_neg (by rw [h]; decide)]) (i k o)
  | end1 h _ i => intro k o; exact .head (by rw [step1, if_pos h]) (i k o)
  | end0 h _ i => intro k o; exact .head (by rw [step1, if_neg h]) (i k o)
  | stop h => intro k o; rw [List.append_nil]; exact .head (by rw [step1, if_pos h]) .refl
  | again h _ _ i1 i2 =>
    intro k o; rw [← List.append_assoc]
    exact .head (by rw [step1, if_neg h]) ((i1 _ _).trans (i2 _ _))

/-- 命令の列を順に実行した結果 -/
inductive RunL (w : List Bool) (B : Nat) : List Prog → Regs → Regs → List Bool → Prop
  | nil {R} : RunL w B [] R R []
  | cons {p k R S T a b} : Run w B p R S a → RunL w B k S T b → RunL w B (p::k) R T (a++b)

theorem runL_of_reach {w B c d} (h : Reach w B c d) (hd : d.todo = []) :
    ∃ a, d.out = c.out++a ∧ RunL w B c.todo c.regs d.regs a := by
  induction h with
  | @refl c => exact ⟨[],(List.append_nil _).symm,by rw [hd]; exact .nil⟩
  | @head c c' d hs _ ih =>
    obtain ⟨a,ha,hr⟩ := ih hd
    obtain ⟨todo,R,o⟩ := c
    cases todo with
    | nil => cases hs
    | cons p k =>
      cases p with
      | skip => cases hs; exact ⟨a,ha,.cons .skip hr⟩
      | inc r =>
        simp only [step1] at hs
        split at hs
        · rename_i h; cases hs; exact ⟨a,ha,.cons (.inc h) hr⟩
        · cases hs
      | dec r => cases hs; exact ⟨a,ha,.cons .dec hr⟩
      | emit b => cases hs; exact ⟨b::a,by rw [ha]; simp,.cons .emit hr⟩
      | seq p q =>
        cases hs
        cases hr with | cons h1 h2 => cases h2 with | cons h3 h4 =>
          exact ⟨_,ha,by rw [← List.append_assoc]; exact .cons (.seq h1 h3) h4⟩
      | ifz r p q =>
        cases hs
        cases hr with | cons h1 h2 =>
          by_cases h : R r = 0
          · rw [if_pos h] at h1; exact ⟨_,ha,.cons (.ifz0 h h1) h2⟩
          · rw [if_neg h] at h1; exact ⟨_,ha,.cons (.ifz1 h h1) h2⟩
      | ifbit r p q =>
        cases hs
        cases hr with | cons h1 h2 =>
          by_cases h : w.getD (R r) false = true
          · rw [if_pos h] at h1; exact ⟨_,ha,.cons (.bit1 h h1) h2⟩
          · rw [if_neg h] at h1; exact ⟨_,ha,.cons (.bit0 (Bool.eq_false_iff.2 h) h1) h2⟩
      | ifend r p q =>
        cases hs
        cases hr with | cons h1 h2 =>
          by_cases h : w.length ≤ R r
          · rw [if_pos h] at h1; exact ⟨_,ha,.cons (.end1 h h1) h2⟩
          · rw [if_neg h] at h1; exact ⟨_,ha,.cons (.end0 h h1) h2⟩
      | loop r p =>
        cases hs
        by_cases h : R r = 0
        · simp only [if_pos h] at hr; exact ⟨_,ha,.cons (.stop h) hr⟩
        · simp only [if_neg h] at hr
          cases hr with | cons h1 h2 => cases h2 with | cons h3 h4 =>
            exact ⟨_,ha,by rw [← List.append_assoc]; exact .cons (.again h h1 h3) h4⟩

/-- **`Run` は、1命令ずつ実行して止まった結果と同じである。** -/
theorem run_iff {w B p R S a} : Run w B p R S a ↔ Reach w B ⟨[p],R,[]⟩ ⟨[],S,a⟩ := by
  constructor
  · intro h; exact reach_of_run h [] []
  · intro h
    obtain ⟨a',ha,hr⟩ := runL_of_reach h rfl
    rw [List.nil_append] at ha
    cases hr with | cons h1 h2 => cases h2 with | nil =>
      rw [List.append_nil] at ha
      simp only at ha
      rw [ha]; exact h1

/-! ### 2. 制御は有限 -/

/-- `p` の実行中に現れうる「残りの命令の列」のすべて。入力にもレジスタにもよらない。 -/
def places : Prog → List (List Prog)
  | .seq p q => [.seq p q]::((places p).map (·++[q])++places q)
  | .ifz r p q => [.ifz r p q]::(places p++places q)
  | .ifbit r p q => [.ifbit r p q]::(places p++places q)
  | .ifend r p q => [.ifend r p q]::(places p++places q)
  | .loop r p => [.loop r p]::[]::(places p).map (·++[.loop r p])
  | .skip => [[.skip],[]]
  | .inc r => [[.inc r],[]]
  | .dec r => [[.dec r],[]]
  | .emit b => [[.emit b],[]]

/-- `p` に書かれているレジスタ -/
def used : Prog → List Nat
  | .seq p q => used p++used q
  | .ifz r p q => r::(used p++used q)
  | .ifbit r p q => r::(used p++used q)
  | .ifend r p q => r::(used p++used q)
  | .loop r p => r::used p
  | .skip => [] | .inc r => [r] | .dec r => [r] | .emit _ => []

theorem self_places (p : Prog) : [p] ∈ places p := by cases p <;> simp [places]
theorem nil_places (p : Prog) : [] ∈ places p := by
  induction p with
  | seq p q _ ih => simp [places, ih]
  | ifz r p q ih _ => simp [places, ih]
  | ifbit r p q ih _ => simp [places, ih]
  | ifend r p q ih _ => simp [places, ih]
  | _ => simp [places]

/-- 後ろに続く命令は、先頭の実行に影響しない -/
theorem step1_append {w B s R o c'} (k : List Prog) (hs : s ≠ []) (h : step1 w B ⟨s++k,R,o⟩ = some c') :
    ∃ c, step1 w B ⟨s,R,o⟩ = some c ∧ c'.todo = c.todo++k := by
  cases s with
  | nil => exact absurd rfl hs
  | cons p t =>
    cases p <;> simp only [step1, List.cons_append] at h ⊢
    case inc r =>
      split at h
      · rename_i g; cases h; exact ⟨_,if_pos g,rfl⟩
      · cases h
    case loop r p => cases h; refine ⟨_,rfl,?_⟩; dsimp only; split <;> rfl
    all_goals cases h; exact ⟨_,rfl,rfl⟩

theorem step_places {w B} : ∀ (p : Prog) (s : List Prog), s ∈ places p → ∀ R o c',
    step1 w B ⟨s,R,o⟩ = some c' → c'.todo ∈ places p := by
  intro p
  induction p with
  | seq p q ihp ihq =>
    intro s hs R o c' h
    simp only [places, List.mem_cons, List.mem_append, List.mem_map] at hs ⊢
    rcases hs with rfl|⟨t,ht,rfl⟩|hs
    · cases h; exact Or.inr (Or.inl ⟨[p],self_places p,rfl⟩)
    · by_cases h0 : t = []
      · subst h0; exact Or.inr (Or.inr (ihq _ (self_places q) R o c' h))
      · obtain ⟨c,h1,h2⟩ := step1_append [q] h0 h
        exact Or.inr (Or.inl ⟨c.todo,ihp t ht R o c h1,h2.symm⟩)
    · exact Or.inr (Or.inr (ihq s hs R o c' h))
  | loop r p ih =>
    intro s hs R o c' h
    simp only [places, List.mem_cons, List.mem_map] at hs ⊢
    have base : step1 w B ⟨[.loop r p],R,o⟩ = some c' →
        c'.todo = [.loop r p] ∨ c'.todo = [] ∨ ∃ a, a ∈ places p ∧ a++[.loop r p] = c'.todo := by
      intro h; cases h; dsimp only; split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨[p],self_places p,rfl⟩)
    rcases hs with rfl|rfl|⟨t,ht,rfl⟩
    · exact base h
    · cases h
    · by_cases h0 : t = []
      · subst h0; exact base h
      · obtain ⟨c,h1,h2⟩ := step1_append [.loop r p] h0 h
        exact Or.inr (Or.inr ⟨c.todo,ih t ht R o c h1,h2.symm⟩)
  | ifz r p q ihp ihq =>
    intro s hs R o c' h
    simp only [places, List.mem_cons, List.mem_append] at hs ⊢
    rcases hs with rfl|hs|hs
    · cases h; dsimp only; split
      · exact Or.inr (Or.inl (self_places p))
      · exact Or.inr (Or.inr (self_places q))
    · exact Or.inr (Or.inl (ihp s hs R o c' h))
    · exact Or.inr (Or.inr (ihq s hs R o c' h))
  | ifbit r p q ihp ihq =>
    intro s hs R o c' h
    simp only [places, List.mem_cons, List.mem_append] at hs ⊢
    rcases hs with rfl|hs|hs
    · cases h; dsimp only; split
      · exact Or.inr (Or.inl (self_places p))
      · exact Or.inr (Or.inr (self_places q))
    · exact Or.inr (Or.inl (ihp s hs R o c' h))
    · exact Or.inr (Or.inr (ihq s hs R o c' h))
  | ifend r p q ihp ihq =>
    intro s hs R o c' h
    simp only [places, List.mem_cons, List.mem_append] at hs ⊢
    rcases hs with rfl|hs|hs
    · cases h; dsimp only; split
      · exact Or.inr (Or.inl (self_places p))
      · exact Or.inr (Or.inr (self_places q))
    · exact Or.inr (Or.inl (ihp s hs R o c' h))
    · exact Or.inr (Or.inr (ihq s hs R o c' h))
  | inc r =>
    intro s hs R o c' h
    simp only [places, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl|rfl
    · simp only [step1] at h; split at h <;> cases h; exact Or.inr rfl
    · cases h
  | skip =>
    intro s hs R o c' h
    simp only [places, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl|rfl <;> cases h; exact Or.inr rfl
  | dec r =>
    intro s hs R o c' h
    simp only [places, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl|rfl <;> cases h; exact Or.inr rfl
  | emit b =>
    intro s hs R o c' h
    simp only [places, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl|rfl <;> cases h; exact Or.inr rfl

/-! ### 3. 使うレジスタは有限個で、いつも `B` 以下 -/

theorem places_used : ∀ (p : Prog) (s : List Prog), s ∈ places p → ∀ q ∈ s, ∀ r ∈ used q, r ∈ used p := by
  intro p
  induction p with
  | seq p q ihp ihq =>
    intro s hs x hx r hr
    simp only [places, List.mem_cons, List.mem_append, List.mem_map] at hs
    simp only [used, List.mem_append]
    rcases hs with rfl|⟨t,ht,rfl⟩|hs
    · rw [List.mem_singleton] at hx; subst hx; simpa [used] using hr
    · rcases List.mem_append.1 hx with hx|hx
      · exact Or.inl (ihp t ht x hx r hr)
      · rw [List.mem_singleton] at hx; subst hx; exact Or.inr hr
    · exact Or.inr (ihq s hs x hx r hr)
  | loop k p ih =>
    intro s hs x hx r hr
    simp only [places, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl|rfl|⟨t,ht,rfl⟩
    · rw [List.mem_singleton] at hx; subst hx; exact hr
    · cases hx
    · rcases List.mem_append.1 hx with hx|hx
      · exact List.mem_cons_of_mem _ (ih t ht x hx r hr)
      · rw [List.mem_singleton] at hx; subst hx; exact hr
  | ifz k p q ihp ihq =>
    intro s hs x hx r hr
    simp only [places, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl|hs|hs
    · rw [List.mem_singleton] at hx; subst hx; exact hr
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihp s hs x hx r hr))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihq s hs x hx r hr))
  | ifbit k p q ihp ihq =>
    intro s hs x hx r hr
    simp only [places, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl|hs|hs
    · rw [List.mem_singleton] at hx; subst hx; exact hr
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihp s hs x hx r hr))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihq s hs x hx r hr))
  | ifend k p q ihp ihq =>
    intro s hs x hx r hr
    simp only [places, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl|hs|hs
    · rw [List.mem_singleton] at hx; subst hx; exact hr
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihp s hs x hx r hr))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihq s hs x hx r hr))
  | _ =>
    intro s hs x hx r hr
    simp only [places, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl
    · rw [List.mem_singleton] at hx; subst hx; exact hr
    · cases hx

theorem step_regs {w B p s R o c'} (hs : s ∈ places p) (h : step1 w B ⟨s,R,o⟩ = some c') :
    (∀ r, r ∉ used p → c'.regs r = R r) ∧ ((∀ r, R r ≤ B) → ∀ r, c'.regs r ≤ B) := by
  have hu := places_used p s hs
  cases s with
  | nil => cases h
  | cons q k =>
    have hq := hu q (List.mem_cons_self ..)
    cases q <;> simp only [step1] at h
    case inc r =>
      split at h
      · rename_i g
        cases h
        refine ⟨fun i hi => ?_,fun hb i => ?_⟩
        · dsimp only [put]
          rw [if_neg]; intro he; subst he; exact hi (hq _ (by simp [used]))
        · dsimp only [put]; split
          · omega
          · exact hb i
      · cases h
    case dec r =>
      cases h
      refine ⟨fun i hi => ?_,fun hb i => ?_⟩
      · dsimp only [put]
        rw [if_neg]; intro he; subst he; exact hi (hq _ (by simp [used]))
      · dsimp only [put]; split
        · have := hb r; omega
        · exact hb i
    all_goals cases h; exact ⟨fun _ _ => rfl,fun hb => hb⟩

/-- **途中のどの時点でも、次に実行する場所は有限個の候補のどれかで、0 でないレジスタは決まった有限個だけ、
その値は `B` 以下である。** -/
theorem finite_control {w B p d} (h : Reach w B ⟨[p],fun _ => 0,[]⟩ d) :
    d.todo ∈ places p ∧ (∀ r, r ∉ used p → d.regs r = 0) ∧ ∀ r, d.regs r ≤ B := by
  have key : ∀ {c d}, Reach w B c d → c.todo ∈ places p → (∀ r, r ∉ used p → c.regs r = 0) →
      (∀ r, c.regs r ≤ B) → d.todo ∈ places p ∧ (∀ r, r ∉ used p → d.regs r = 0) ∧ ∀ r, d.regs r ≤ B := by
    intro c d h
    induction h with
    | refl => exact fun h1 h2 h3 => ⟨h1,h2,h3⟩
    | @head c c' d hs _ ih =>
      intro h1 h2 h3
      obtain ⟨g1,g2⟩ := step_regs h1 hs
      exact ih (step_places p c.todo h1 c.regs c.out c' hs) (fun r hr => (g1 r hr).trans (h2 r hr)) (g2 h3)
  exact key h (self_places p) (fun _ _ => rfl) fun _ => Nat.zero_le _

/-- **`LogSpace` の言い換え。** -/
theorem logSpace_iff (f : List Bool → List Bool) : LogSpace f ↔
    ∃ (p : Prog) (c : Nat), ∀ w, ∃ S, Reach w ((w.length+2)^c) ⟨[p],fun _ => 0,[]⟩ ⟨[],S,f w⟩ := by
  constructor
  · rintro ⟨p,c,h⟩; exact ⟨p,c,fun w => (h w).imp fun _ => run_iff.1⟩
  · rintro ⟨p,c,h⟩; exact ⟨p,c,fun w => (h w).imp fun _ => run_iff.2⟩

/-! ### 定義が空でないこと -/

open Turing
/-- 答えがいつも「はい」の問題は、この定義の P困難にならない -/
theorem not_hard_true : ¬ PHard fun _ => True := fun h => by
  obtain ⟨f,_,h2⟩ := h _ even_polytime
  exact absurd ((h2 [false]).2 trivial) (by unfold EvenLength; decide)
/-- 答えがいつも「いいえ」の問題も、P困難にならない -/
theorem not_hard_false : ¬ PHard fun _ => False := fun h => by
  obtain ⟨f,_,h2⟩ := h _ even_polytime
  exact (h2 []).1 rfl

#print axioms run_iff
#print axioms finite_control
#print axioms logSpace_iff
#print axioms not_hard_true
#print axioms not_hard_false
end Check18

