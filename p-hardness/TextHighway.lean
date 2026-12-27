-- Contributed by Kenichi Osaki in issue #2 (Claude Code assisted).
-- https://github.com/blueprint202609/langton-ant-19/issues/2
import Hard
import BlankHighway
/-! 主張18を、本文1.1節の意味の「ハイウェイ」で述べ直す。

本文1.1節：「ハイウェイ：曲がり方が決まった104歩の繰り返しになり、1周期ごとに縦横2マスずつ進む動き」
Lean の `Highway`：ある歩から先、曲がり方が104歩ごとに同じになる。

使うのは p-hardness/ にある補題だけで、新しい計算はない。
`roads_exit` と `circuit_exit` は、base/Circuit.lean の `roads_switch` と `circuit_switch` の証明をなぞり、
結論を「どちらの出口に着くか」に替えたもの。 -/
namespace Check18
open Langton Switch12 AntCircuit LogSpaceModel Turing

/-- **本文1.1節のハイウェイ。** ある歩 `N` から先、曲がり方が、白い盤から始めたアリの 10079 歩目から先の
曲がり方と同じになり、104歩ごとに縦にも横にも2マス進む。 -/
def TextHighway (s : State) : Prop :=
  ∃ N : Nat, (∀ t, readTurn s (N+t) = readTurn blank (10079+t)) ∧
    ∃ u v : Int, (u = 2 ∨ u = -2) ∧ (v = 2 ∨ v = -2) ∧ ∀ k : Nat,
      (run (N+104*k) s).x = (run N s).x+u*(k:Int) ∧ (run (N+104*k) s).y = (run N s).y+v*(k:Int)

/-- 白い盤のハイウェイは、実際に104歩の繰り返しである -/
theorem blank_period (t : Nat) : readTurn blank (10079+t+104) = readTurn blank (10079+t) := by
  rw [Nat.add_assoc, ← se_is_blank_highway 0 (fun _ _ => false) (t+104),
    ← se_is_blank_highway 0 (fun _ _ => false) t, show t+104+1 = t+1+104 by omega]
  exact se_highway 0 _ (t+1) (by omega)

/-- 本文の意味のハイウェイなら、Lean の `Highway` である -/
theorem TextHighway.highway {s : State} (h : TextHighway s) : Highway s := by
  obtain ⟨N,hN,_⟩ := h
  refine ⟨N,fun t ht => ?_⟩
  obtain ⟨u,rfl⟩ : ∃ u, t = N+u := ⟨t-N,by omega⟩
  rw [Nat.add_assoc, hN, hN, ← Nat.add_assoc]
  exact blank_period u

/-- 何歩か進めた後で成り立てば、はじめから成り立つ -/
theorem TextHighway.of_run {s : State} {n : Nat} (h : TextHighway (run n s)) : TextHighway s := by
  obtain ⟨N,hN,u,v,hu,hv,hk⟩ := h
  refine ⟨n+N,fun t => ?_,u,v,hu,hv,fun k => ?_⟩
  · rw [Nat.add_assoc, readTurn_add]; exact hN t
  · have := hk k
    rw [← run_add, ← run_add, ← Nat.add_assoc] at this
    exact this

/-- 南東の出口からは、本文の意味のハイウェイになる -/
theorem se_text (j : Nat) (inside : Int → Int → Bool) : TextHighway (seExit j inside) := by
  refine ⟨1,fun t => ?_,2,-2,Or.inl rfl,Or.inr rfl,fun k => ?_⟩
  · rw [Nat.add_comm 1 t]; exact se_is_blank_highway j inside t
  · have h0 := se_block_pose j 0 inside
    have hk := se_block_pose j k inside
    simp only [pose, Prod.mk.injEq, Nat.mul_zero, Nat.add_zero] at h0 hk
    constructor <;> omega

/-- `roads_switch` の仮定から、着く出口を取り出す（斜めの1歩が要らない場合。`compile` の盤はいつもこの場合） -/
theorem roads_exit {j : Nat} {a P Q : Int} (r : Room j a P Q) (h0 : shift a Q = 0) (b : Bool) (s : State)
    (hpose : pose s = (P,Q,-1,0))
    (hext : ∀ x y, Far (radius j) x y → s.black x y = (cutState j).black x y)
    (hroad : ∀ x y, road j a P Q x y → s.black x y = decide (ink j a P Q x y))
    (hreg : s.black a 0 = b ∧ s.black (a+1) 0 = b) :
    ∃ n inside, run n s = if b then swExit j inside else seExit j inside := by
  have f := r.fits
  rw [h0, Int.sub_zero, Int.sub_zero] at f
  obtain ⟨n,hn⟩ := wiring_goes f (b := b) (s := s) ⟨fun x y hw => by
    rw [hroad x y (Or.inl (by rw [h0, Int.sub_zero, Int.sub_zero]; exact hw)), decide_eq_decide]
    unfold ink; rw [h0, Int.sub_zero, Int.sub_zero]
    exact ⟨fun h => h.elim id fun h => Or.inl h,Or.inl⟩,hreg⟩ hpose
  have he : ∀ x y, Far (radius j) x y → (run n s).black x y = (cutState j).black x y :=
    fun x y h => (hn.2 x y (fun h' => h' h)).trans (hext x y h)
  refine ⟨n,(run n s).black,?_⟩
  have := routed_exit j _ (!b) he hn.1
  cases b <;> simpa using this

/-- `circuit_switch` と同じ仮定から、着く出口を取り出す -/
theorem circuit_exit {j : Nat} {a P Q : Int} (r : Room j a P Q) (h0 : shift a Q = 0) (b : Bool) (s : State) (n : Nat)
    (hext : ∀ x y, Far (radius j) x y → s.black x y = (cutState j).black x y)
    (hroad : ∀ x y, road j a P Q x y → s.black x y = decide (ink j a P Q x y))
    (hreads : ∀ i, i < n → ¬ Far (radius j) (run i s).x (run i s).y ∧
      ¬ road j a P Q (run i s).x (run i s).y)
    (hpose : pose (run n s) = (P,Q,-1,0))
    (hreg : (run n s).black a 0 = b ∧ (run n s).black (a+1) 0 = b) :
    ∃ m inside, run m s = if b then swExit j inside else seExit j inside := by
  obtain ⟨m,inside,h⟩ := roads_exit r h0 b (run n s) hpose
    (fun x y h => (unread n s x y fun i hi hh => (hreads i hi).1 (by rw [hh.1, hh.2]; exact h)).trans
      (hext x y h))
    (fun x y h => (unread n s x y fun i hi hh => (hreads i hi).2 (by rw [hh.1, hh.2]; exact h)).trans
      (hroad x y h)) hreg
  exact ⟨n+m,inside,by rw [run_add]; exact h⟩

/-- **回路の値が真なら、本文の意味のハイウェイになる。**  `highway_iff_value` の証明をなぞる -/
theorem text_of_value (C : Circuit) (hC : C.Valid) (x : List Bool) (hv : C.value x = true) :
    TextHighway (compile C x) := by
  have hr := C.room hC
  have h10 := List.length_pos_iff.2 hC.output
  have h11 : C.wires = C.inputs+C.gates.length := rfl
  have h9 : C.out = 18*(C.wires:Int)-9 := rfl
  obtain ⟨n,h1,h2⟩ := circuit_walk C.wires C.gates C.inputs _ (compile C x) rfl hC.ordered
    (compile_ready hC x)
  have hcol : ∀ d : Int, (d = 0 ∨ d = 1) → (run n (compile C x)).black (C.out+d) 0 = !C.value x := by
    intro d hd
    rw [h2 _ ⟨by omega,by omega,by omega⟩]
    unfold Circuit.value
    rw [show col (C.out+d) = C.wires-1 by unfold col; omega]
  obtain ⟨m,inside,hm⟩ := circuit_exit hr (out_shift C) (!C.value x) (compile C x) n
    (fun a b h => by simp only [compile, board, if_pos h])
    (fun a b h => by simp only [compile, board, if_neg (road_inside hr h), Switch12.draw, if_pos h])
    (fun i hi => by
      obtain ⟨r,hr',hz⟩ := h1.2 i hi
      have : (compile C x).black _ _ = _ ∧ _ := compile_black hC x
        (a := (run i (compile C x)).x) (b := (run i (compile C x)).y)
        (by unfold Zone RegCol at hz; omega) (by unfold Zone RegCol at hz; omega)
        (by unfold Zone RegCol at hz; omega) (by unfold Zone RegCol at hz; omega)
        (by unfold Zone RegCol at hz; omega) (by
          intro h0
          rcases hz with hz|hz|hz
          · omega
          · omega
          · exact hz.2)
      exact this.2)
    h1.1 ⟨by simpa using hcol 0 (Or.inl rfl),hcol 1 (Or.inr rfl)⟩
  rw [hv] at hm
  exact TextHighway.of_run (n := m) (by rw [hm]; exact se_text _ _)

/-- `highway_iff_value` の、本文の意味のハイウェイでの版 -/
theorem text_iff_value (C : Circuit) (hC : C.Valid) (x : List Bool) :
    TextHighway (compile C x) ↔ C.value x = true :=
  ⟨fun h => (highway_iff_value C hC x).1.1 h.highway,text_of_value C hC x⟩

/-- **P困難は「ハイウェイ」の定義の細部によらない。**  本文1.1節のハイウェイなら成り立ち、成り立てば曲がり方が
いつか周期的になるような性質 `H` は、どれも判定が P困難である。 -/
theorem hard_between (H : State → Prop) (h1 : ∀ s, TextHighway s → H s)
    (h2 : ∀ s, H s → EventuallyPeriodic s) : PHard fun v => H (boardOf v) := by
  intro A hA
  obtain ⟨M,c,h⟩ := hA.at_time
  obtain ⟨g1,g2,g3,g4⟩ := four M (clock c) (fn_clock c)
  refine ⟨_,compileWord_logspace g1 g2 g3 g4,fun w => ?_⟩
  have hV := tableau_valid M (clock c w)
  have key : ∀ C : Circuit, C.Valid → ∀ x, (H (compile C x) ↔ C.value x = true) := fun C hC x =>
    ⟨fun hh => (highway_iff_value C hC x).2.1 (h2 _ hh),fun hv => h1 _ (text_of_value C hC x hv)⟩
  show A w ↔ H (boardOf _)
  rw [boardOf_compileWord, key _ hV, tableau_value, h]; rfl

/-- **主張18（本文1.1節の意味のハイウェイで）** -/
theorem text_highway_hard : PHard fun v => TextHighway (boardOf v) :=
  hard_between TextHighway (fun _ h => h) fun _ h => by
    obtain ⟨N,hN⟩ := h.highway
    exact ⟨104,by decide,N,hN⟩

#print axioms text_highway_hard
#print axioms hard_between
#print axioms text_iff_value
end Check18

