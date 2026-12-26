import Switch
/-! Simple paths, corridors, shafts, and the mirror image that turns the eastern ones
into the western ones (left and right swapped, so black and white swapped as well). -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- a finite walk without repeated cells follows the colours it finds -/
def simpleB : List Ev → Bool
  | [] => true
  | e :: l => l.all (fun f => !(e.1 == f.1 && e.2.1 == f.2.1)) && simpleB l

theorem foll_simple (w : List Bool) : ∀ s : State, simpleB (evS w s) = true →
    (∀ e ∈ evS w s, s.black e.1 e.2.1 = e.2.2) → foll w s := by
  induction w with
  | nil => intro s _ _; trivial
  | cons b w ih =>
    intro s h hc
    have hb : s.black s.x s.y = b := hc (s.x,s.y,b) (List.mem_cons_self ..)
    rw [evS_cons b w s hb] at h hc
    simp only [simpleB, Bool.and_eq_true] at h
    refine ⟨hb, ih _ h.2 fun e he => ?_⟩
    have hne := List.all_eq_true.1 h.1 e he
    rw [step_black, if_neg, hc e (List.mem_cons_of_mem _ he)]
    intro hh; simp [hh.1, hh.2] at hne

theorem simple_shift (u v : Int) : ∀ l : List Ev, simpleB (l.map (sh u v)) = simpleB l
  | [] => rfl
  | e :: l => by
    simp only [List.map_cons, simpleB, simple_shift u v l, List.all_map]
    congr 2; funext f
    simp only [Function.comp, sh]
    have h1 : (e.1+u == f.1+u) = (e.1 == f.1) := by rw [Bool.eq_iff_iff]; simp
    have h2 : (e.2.1+v == f.2.1+v) = (e.2.1 == f.2.1) := by rw [Bool.eq_iff_iff]; simp
    rw [h1, h2]

/-- colours outside the cells read stay -/
theorem foll_frame (w : List Bool) (s : State) (hf : foll w s) (a c : Int)
    (h : ∀ e ∈ evS w s, ¬(e.1=a ∧ e.2.1=c)) : (run w.length s).black a c = s.black a c := by
  rw [((good_of_foll w s hf).1 a c).2, vl_empty _ _ _ h, par]

theorem path (w : List Bool) (dx dy : Int) (hs : simpleB (ev w 0 0 dx dy) = true)
    (s : State) (x y : Int) (hp : pose s = (x,y,dx,dy))
    (hc : ∀ e ∈ ev w 0 0 dx dy, s.black (x+e.1) (y+e.2.1) = e.2.2) :
    pose (run w.length s) = (x+(fin w 0 0 dx dy).1,y+(fin w 0 0 dx dy).2.1,(fin w 0 0 dx dy).2.2) ∧
    ∀ a c, (∀ e ∈ ev w 0 0 dx dy, ¬(x+e.1=a ∧ y+e.2.1=c)) → (run w.length s).black a c = s.black a c := by
  simp only [Int.add_comm x, Int.add_comm y] at hc ⊢
  simp only [pose, Prod.mk.injEq] at hp
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hp
  have he : evS w s = (ev w 0 0 s.dx s.dy).map (sh s.x s.y) := by
    rw [evS, ← ev_shift, Int.zero_add, Int.zero_add]
  have hf : foll w s := by
    apply foll_simple
    · rw [he, simple_shift]; exact hs
    · rw [he]; intro e hm
      obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hm
      exact hc f hf
  constructor
  · refine (good_of_foll w s hf).2.trans ?_
    rw [finS, ← fin_shift, Int.zero_add, Int.zero_add]
  · intro a c h
    apply foll_frame w s hf
    rw [he]; intro e hm
    obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hm
    exact h f hf

/-- `s` runs in finitely many steps to a state with pose `p`, changing colours only in `P` -/
def Goes (s : State) (p : Int × Int × Int × Int) (P : Int → Int → Prop) (n : Nat) : Prop :=
  pose (run n s) = p ∧ ∀ a c, ¬ P a c → (run n s).black a c = s.black a c

theorem Goes.trans {s p q P Q R n k} (h1 : Goes s p P n) (h2 : Goes (run n s) q Q k)
    (hP : ∀ a c, P a c → R a c) (hQ : ∀ a c, Q a c → R a c) : Goes s q R (n+k) := by
  rw [Goes, run_add]
  exact ⟨h2.1, fun a c h => (h2.2 a c fun h' => h (hQ a c h')).trans (h1.2 a c fun h' => h (hP a c h'))⟩

theorem Goes.mono {s p P Q n} (h : Goes s p P n) (hP : ∀ a c, P a c → Q a c) : Goes s p Q n :=
  ⟨h.1, fun a c hn => h.2 a c fun h' => hn (hP a c h')⟩

theorem add_neg' (a b : Int) : a + -b = a - b := (Int.sub_eq_add_neg).symm
local macro "piece" h:ident : tactic => `(tactic| simp only [List.mem_cons, List.not_mem_nil,
  or_false, forall_eq_or_imp, forall_eq, Int.add_zero, add_neg',
  List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at $h:ident)

/-! ### Pieces of road, heading east -/

/-- two cells east: over a white row, dipping into a black row -/
theorem blockE (s : State) (x y : Int) (hp : pose s=(x,y,1,0)) (h1 : s.black x y=false)
    (h2 : s.black x (y-1)=true) (h3 : s.black (x+1) (y-1)=true) (h4 : s.black (x+1) y=false) :
    Goes s (x+2,y,1,0) (fun a c => x ≤ a ∧ a < x+2 ∧ y-1 ≤ c ∧ c ≤ y) 4 := by
  have h := path [R,L,L,R] 1 0 (by decide) s x y hp
  rw [show ev [R,L,L,R] 0 0 1 0 = [(0,0,R),(0,-1,L),(1,-1,L),(1,0,R)] by decide,
    show fin [R,L,L,R] 0 0 1 0 = (2,0,1,0) by decide] at h
  piece h
  have h := h ⟨h1,h2,h3,h4⟩
  exact ⟨h.1, fun a c hn => h.2 a c ⟨by omega,by omega,by omega,by omega⟩⟩

/-- `2i` cells east -/
theorem corridorE (i : Nat) : ∀ (s : State) (x y : Int), pose s=(x,y,1,0) →
    (∀ a, x ≤ a → a < x+2*(i:Int) → s.black a y=false) →
    (∀ a, x ≤ a → a < x+2*(i:Int) → s.black a (y-1)=true) →
    Goes s (x+2*(i:Int),y,1,0) (fun a c => x ≤ a ∧ a < x+2*(i:Int) ∧ y-1 ≤ c ∧ c ≤ y) (4*i) := by
  induction i with
  | zero => intro s x y hp _ _; exact ⟨by simpa [run] using hp,fun _ _ _ => rfl⟩
  | succ i ih =>
    intro s x y hp h1 h2
    have hb := blockE s x y hp (h1 _ (by omega) (by omega)) (h2 _ (by omega) (by omega))
      (h2 _ (by omega) (by omega)) (h1 _ (by omega) (by omega))
    have hc := ih _ (x+2) y hb.1
      (fun a ha hb' => (hb.2 a y (by omega)).trans (h1 a (by omega) (by omega)))
      (fun a ha hb' => (hb.2 a (y-1) (by omega)).trans (h2 a (by omega) (by omega)))
    have ht := hb.trans (R := fun a c => x ≤ a ∧ a < x+2*((i+1:Nat):Int) ∧ y-1 ≤ c ∧ c ≤ y) hc
      (fun a c h => by omega) (fun a c h => by omega)
    rw [show x+2+2*(i:Int)=x+2*((i+1:Nat):Int) by omega] at ht
    rw [show 4*(i+1)=4+4*i by omega]
    exact ht

/-- two cells down between a black column `x` and a white column `x+1`; `b` is the colour of the
first cell, black when arriving from the east side, white when arriving from the west -/
theorem downBlock (b : Bool) (s : State) (x y : Int)
    (hp : pose s=(x,y,if b then -1 else 1,0)) (h1 : s.black x y=b)
    (h2 : s.black x (y-1)=true) (h3 : s.black (x+1) (y-1)=false) (h4 : s.black (x+1) (y-2)=false) :
    Goes s (x,y-2,-1,0) (fun a c => x ≤ a ∧ a ≤ x+1 ∧ y-2 ≤ c ∧ c ≤ y ∧ ¬(a=x ∧ c=y-2) ∧ ¬(a=x+1 ∧ c=y)) 4 := by
  cases b with
  | true =>
    have h := path [L,L,R,R] (-1) 0 (by decide) s x y hp
    rw [show ev [L,L,R,R] 0 0 (-1) 0 = [(0,0,L),(0,-1,L),(1,-1,R),(1,-2,R)] by decide,
      show fin [L,L,R,R] 0 0 (-1) 0 = (0,-2,-1,0) by decide] at h
    piece h
    have h := h ⟨h1,h2,h3,h4⟩
    exact ⟨h.1, fun a c hn => h.2 a c ⟨by omega,by omega,by omega,by omega⟩⟩
  | false =>
    have h := path [R,L,R,R] 1 0 (by decide) s x y hp
    rw [show ev [R,L,R,R] 0 0 1 0 = [(0,0,R),(0,-1,L),(1,-1,R),(1,-2,R)] by decide,
      show fin [R,L,R,R] 0 0 1 0 = (0,-2,-1,0) by decide] at h
    piece h
    have h := h ⟨h1,h2,h3,h4⟩
    exact ⟨h.1, fun a c hn => h.2 a c ⟨by omega,by omega,by omega,by omega⟩⟩

/-- `2(k+1)` cells down -/
theorem shaftE (k : Nat) : ∀ (b : Bool) (s : State) (x y : Int),
    pose s=(x,y,if b then -1 else 1,0) → s.black x y=b →
    (∀ c, y-2*(k:Int)-2 < c → c < y → s.black x c=true) →
    (∀ c, y-2*(k:Int)-2 ≤ c → c < y → s.black (x+1) c=false) →
    Goes s (x,y-2*(k:Int)-2,-1,0)
      (fun a c => x ≤ a ∧ a ≤ x+1 ∧ y-2*(k:Int)-2 ≤ c ∧ c ≤ y ∧ ¬(a=x ∧ c=y-2*(k:Int)-2) ∧
        ¬(a=x+1 ∧ c=y)) (4*(k+1)) := by
  induction k with
  | zero =>
    intro b s x y hp h0 h1 h2
    have h := downBlock b s x y hp h0 (h1 _ (by omega) (by omega)) (h2 _ (by omega) (by omega))
      (h2 _ (by omega) (by omega))
    simpa using h
  | succ k ih =>
    intro b s x y hp h0 h1 h2
    have h := downBlock b s x y hp h0 (h1 _ (by omega) (by omega)) (h2 _ (by omega) (by omega))
      (h2 _ (by omega) (by omega))
    have hc := ih true _ x (y-2) h.1 ((h.2 _ _ (by omega)).trans (h1 _ (by omega) (by omega)))
      (fun c h3 h4 => (h.2 _ _ (by omega)).trans (h1 c (by omega) (by omega)))
      (fun c h3 h4 => (h.2 _ _ (by omega)).trans (h2 c (by omega) (by omega)))
    have ht := h.trans (R := fun a c => x ≤ a ∧ a ≤ x+1 ∧ y-2*((k+1:Nat):Int)-2 ≤ c ∧ c ≤ y ∧
        ¬(a=x ∧ c=y-2*((k+1:Nat):Int)-2) ∧ ¬(a=x+1 ∧ c=y)) hc (fun a c h => by omega) (fun a c h => by omega)
    rw [show y-2-2*(k:Int)-2=y-2*((k+1:Nat):Int)-2 by omega] at ht
    rw [show 4*(k+1+1)=4+4*(k+1) by omega]
    exact ht

/-- out of the shaft to the east, two cells lower -/
theorem lastE (s : State) (x y : Int) (hp : pose s=(x,y,-1,0)) (h1 : s.black x y=true)
    (h2 : s.black x (y-1)=true) (h3 : s.black (x+1) (y-1)=false) (h4 : s.black (x+1) (y-2)=true) :
    Goes s (x+2,y-2,1,0) (fun a c => x ≤ a ∧ a ≤ x+1 ∧ y-2 ≤ c ∧ c ≤ y) 4 := by
  have h := path [L,L,R,L] (-1) 0 (by decide) s x y hp
  rw [show ev [L,L,R,L] 0 0 (-1) 0 = [(0,0,L),(0,-1,L),(1,-1,R),(1,-2,L)] by decide,
    show fin [L,L,R,L] 0 0 (-1) 0 = (2,-2,1,0) by decide] at h
  piece h
  have h := h ⟨h1,h2,h3,h4⟩
  exact ⟨h.1, fun a c hn => h.2 a c ⟨by omega,by omega,by omega,by omega⟩⟩

/-- From `(x,y)` facing east: `2i` east along the corridor, `2k+4` down the shaft, and out at
`(x+2i+2, y-2k-4)` facing east. -/
theorem armE (i k : Nat) (s : State) (x y : Int) (hp : pose s=(x,y,1,0))
    (h1 : ∀ a, x ≤ a → a ≤ x+2*(i:Int) → s.black a y=false)
    (h2 : ∀ a, x ≤ a → a ≤ x+2*(i:Int) → s.black a (y-1)=true)
    (h3 : ∀ c, y-2*(k:Int)-3 ≤ c → c < y → s.black (x+2*(i:Int)) c=true)
    (h4 : ∀ c, y-2*(k:Int)-3 ≤ c → c < y → s.black (x+2*(i:Int)+1) c=false)
    (h5 : s.black (x+2*(i:Int)+1) (y-2*(k:Int)-4)=true) :
    Goes s (x+2*(i:Int)+2,y-2*(k:Int)-4,1,0)
      (fun a c => (x ≤ a ∧ a ≤ x+2*(i:Int) ∧ y-1 ≤ c ∧ c ≤ y) ∨
        (x+2*(i:Int) ≤ a ∧ a ≤ x+2*(i:Int)+1 ∧ y-2*(k:Int)-4 ≤ c ∧ c < y)) (4*i+(4*(k+1)+4)) := by
  have hA := corridorE i s x y hp (fun a ha hb => h1 a ha (by omega)) (fun a ha hb => h2 a ha (by omega))
  have hB := shaftE k false _ (x+2*(i:Int)) y hA.1
    ((hA.2 _ _ (by omega)).trans (h1 _ (by omega) (by omega)))
    (fun c h h' => (hA.2 _ _ (by omega)).trans (h3 c (by omega) h'))
    (fun c h h' => (hA.2 _ _ (by omega)).trans (h4 c (by omega) h'))
  have hAB := hA.trans hB (R := fun a c => (x ≤ a ∧ a ≤ x+2*(i:Int) ∧ y-1 ≤ c ∧ c ≤ y) ∨
        (x+2*(i:Int) ≤ a ∧ a ≤ x+2*(i:Int)+1 ∧ y-2*(k:Int)-2 ≤ c ∧ c < y ∧
          ¬(a=x+2*(i:Int) ∧ c=y-2*(k:Int)-2))) (fun a c h => by omega) (fun a c h => by omega)
  have hC := lastE _ (x+2*(i:Int)) (y-2*(k:Int)-2) hAB.1
    ((hAB.2 _ _ (by omega)).trans (h3 _ (by omega) (by omega)))
    ((hAB.2 _ _ (by omega)).trans (h3 _ (by omega) (by omega)))
    ((hAB.2 _ _ (by omega)).trans (h4 _ (by omega) (by omega)))
    ((hAB.2 _ _ (by omega)).trans (by rw [show y-2*(k:Int)-2-2=y-2*(k:Int)-4 by omega]; exact h5))
  have h := hAB.trans hC (R := fun a c => (x ≤ a ∧ a ≤ x+2*(i:Int) ∧ y-1 ≤ c ∧ c ≤ y) ∨
        (x+2*(i:Int) ≤ a ∧ a ≤ x+2*(i:Int)+1 ∧ y-2*(k:Int)-4 ≤ c ∧ c < y))
    (fun a c h => by omega) (fun a c h => by omega)
  rw [show y-2*(k:Int)-2-2=y-2*(k:Int)-4 by omega, Nat.add_assoc] at h
  exact h

/-! ### Mirror image -/

/-- reflect in the vertical line `x = 0` and swap the colours -/
def mirror (s : State) : State :=
  {black := fun a c => !s.black (-a) c, x := -s.x, y := s.y, dx := -s.dx, dy := s.dy}

/-- The rule "white right, black left" is unchanged by reflection plus colour swap. -/
theorem mirror_step (s : State) : step (mirror s) = mirror (step s) := by
  have h0 : (mirror s).black (mirror s).x (mirror s).y = !s.black s.x s.y := by
    simp [mirror]
  cases hb : s.black s.x s.y <;> rw [hb] at h0 <;>
    simp only [Bool.not_true, Bool.not_false] at h0 <;>
    simp only [step, h0, hb] <;>
    simp only [mirror, State.mk.injEq, if_true, Bool.false_eq_true, if_false, Bool.not_true, Bool.not_false] <;>
    refine ⟨?_,by first | trivial | omega,by first | trivial | omega,
      by first | trivial | omega,by first | trivial | omega⟩ <;>
    (funext a c
     have he : (a = -s.x ∧ c = s.y) ↔ (-a = s.x ∧ c = s.y) := by omega
     simp only [he]
     split <;> simp)

theorem mirror_run (n : Nat) : ∀ s, run n (mirror s) = mirror (run n s) := by
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; rw [run, mirror_step, ih, run]

theorem mirror_mirror (s : State) : mirror (mirror s) = s := by
  simp [mirror]

theorem Goes.of_mirror {s : State} {x y dx dy : Int} {P : Int → Int → Prop} {n : Nat}
    (h : Goes (mirror s) (x,y,dx,dy) P n) : Goes s (-x,y,-dx,dy) (fun a c => P (-a) c) n := by
  have hr : run n s = mirror (run n (mirror s)) := by rw [mirror_run, mirror_mirror]
  obtain ⟨hp,hf⟩ := h
  simp only [pose, Prod.mk.injEq] at hp
  rw [Goes, hr]
  constructor
  · simp only [pose]
    rw [show (mirror (run n (mirror s))).x = -(run n (mirror s)).x from rfl,
      show (mirror (run n (mirror s))).y = (run n (mirror s)).y from rfl,
      show (mirror (run n (mirror s))).dx = -(run n (mirror s)).dx from rfl,
      show (mirror (run n (mirror s))).dy = (run n (mirror s)).dy from rfl, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  · intro a c hn
    rw [show (mirror (run n (mirror s))).black a c = !(run n (mirror s)).black (-a) c from rfl,
      hf (-a) c hn]
    simp [mirror]

/-- The mirror image of `corridorE`: `2i` cells west, black row on top, white row below. -/
theorem corridorW (i : Nat) (s : State) (x y : Int) (hp : pose s=(x,y,-1,0))
    (h1 : ∀ a, x-2*(i:Int) < a → a ≤ x → s.black a y=true)
    (h2 : ∀ a, x-2*(i:Int) < a → a ≤ x → s.black a (y-1)=false) :
    Goes s (x-2*(i:Int),y,-1,0) (fun a c => x-2*(i:Int) < a ∧ a ≤ x ∧ y-1 ≤ c ∧ c ≤ y) (4*i) := by
  have hp' : pose (mirror s) = (-x,y,1,0) := by
    simp only [pose, mirror, Prod.mk.injEq] at hp ⊢; omega
  have h := (corridorE i (mirror s) (-x) y hp'
    (fun a ha hb => by simp [mirror, h1 (-a) (by omega) (by omega)])
    (fun a ha hb => by simp [mirror, h2 (-a) (by omega) (by omega)])).of_mirror
  rw [show -(-x+2*(i:Int))=x-2*(i:Int) by omega] at h
  exact h.mono fun a c h => by omega

/-- The mirror image of `shaftE` (arriving from the east). -/
theorem shaftW (k : Nat) (s : State) (x y : Int) (hp : pose s=(x,y,-1,0)) (h0 : s.black x y=true)
    (h1 : ∀ c, y-2*(k:Int)-2 < c → c < y → s.black x c=false)
    (h2 : ∀ c, y-2*(k:Int)-2 ≤ c → c < y → s.black (x-1) c=true) :
    Goes s (x,y-2*(k:Int)-2,1,0) (fun a c => x-1 ≤ a ∧ a ≤ x ∧ y-2*(k:Int)-2 ≤ c ∧ c ≤ y ∧
      ¬(a=x ∧ c=y-2*(k:Int)-2)) (4*(k+1)) := by
  have hp' : pose (mirror s) = (-x,y,if false then -1 else 1,0) := by
    simp only [pose, mirror, Prod.mk.injEq] at hp ⊢; simp; omega
  have h := (shaftE k false (mirror s) (-x) y hp' (by simp [mirror, h0])
    (fun c ha hb => by simp [mirror, h1 c ha hb])
    (fun c ha hb => by
      simp only [mirror]; rw [show -(-x+1)=x-1 by omega, h2 c ha hb]; rfl)).of_mirror
  rw [Int.neg_neg] at h
  exact h.mono fun a c h => by omega

/-- The mirror image of `armE`. -/
theorem armW (i k : Nat) (s : State) (x y : Int) (hp : pose s=(x,y,-1,0))
    (h1 : ∀ a, x-2*(i:Int) ≤ a → a ≤ x → s.black a y=true)
    (h2 : ∀ a, x-2*(i:Int) ≤ a → a ≤ x → s.black a (y-1)=false)
    (h3 : ∀ c, y-2*(k:Int)-3 ≤ c → c < y → s.black (x-2*(i:Int)) c=false)
    (h4 : ∀ c, y-2*(k:Int)-3 ≤ c → c < y → s.black (x-2*(i:Int)-1) c=true)
    (h5 : s.black (x-2*(i:Int)-1) (y-2*(k:Int)-4)=false) :
    Goes s (x-2*(i:Int)-2,y-2*(k:Int)-4,-1,0)
      (fun a c => (x-2*(i:Int) ≤ a ∧ a ≤ x ∧ y-1 ≤ c ∧ c ≤ y) ∨
        (x-2*(i:Int)-1 ≤ a ∧ a ≤ x-2*(i:Int) ∧ y-2*(k:Int)-4 ≤ c ∧ c < y)) (4*i+(4*(k+1)+4)) := by
  have hp' : pose (mirror s) = (-x,y,1,0) := by
    simp only [pose, mirror, Prod.mk.injEq] at hp ⊢; omega
  have e1 : -(-x+2*(i:Int)) = x-2*(i:Int) := by omega
  have e2 : -(-x+2*(i:Int)+1) = x-2*(i:Int)-1 := by omega
  have h := (armE i k (mirror s) (-x) y hp'
    (fun a ha hb => by simp [mirror, h1 (-a) (by omega) (by omega)])
    (fun a ha hb => by simp [mirror, h2 (-a) (by omega) (by omega)])
    (fun c ha hb => by simp only [mirror]; rw [e1, h3 c ha hb]; rfl)
    (fun c ha hb => by simp only [mirror]; rw [e2, h4 c ha hb]; rfl)
    (by simp only [mirror]; rw [e2, h5]; rfl)).of_mirror
  rw [show -(-x+2*(i:Int)+2)=x-2*(i:Int)-2 by omega] at h
  exact h.mono fun a c h => by omega

end Switch12
