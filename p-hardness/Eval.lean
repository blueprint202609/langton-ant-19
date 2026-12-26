import Hard
/-! **The circuit value problem is in P**: one Turing machine evaluates every circuit.

The word starts with `m` and `g-1` in unary, two blocks of ones that each end in a zero.  These are exactly
`N = m+g` cells and a last zero, so the machine keeps the values of the `N` wires there and uses the last zero
as a wall.  Behind the wall are the data bits: `m` input bits, then `g` rows of `N` bits.  The machine uses the
data bits one after the other.  It marks the current wire, walks right to the first unused data bit, crosses it
out, and carries it back to the mark. -/
namespace Turing.Eval
open AntCircuit LogSpaceModel Turing

/-- letters: the three of the input; a wire that waits for its input bit, a wire that waits for its gate, a wire
with a value; the same three with a mark; the wall; a used data bit -/
inductive Sym | blank | zero | one | inp | gate | val (b : Bool) | inpM | gateM | valM (b : Bool) | wall | used
  deriving DecidableEq
/-- what the machine is doing with the data bits: loading inputs; reading the row of a gate, with `c` = "all
wires read so far are true"; skipping the rest of the row -/
inductive Mode | load | row (c : Bool) | skip
  deriving DecidableEq
/-- `startA`, `startB`: rewrite the two unary numbers.  `rewind`: go to the left end.  `at_ m`: stand on the
current wire.  `fetch m`: walk to the next data bit.  `back m b`: carry `b` back.  `done c`: a gate just got the
value `c`. -/
inductive St | startA | startB | rewind (k : Bool) | at_ (m : Mode) | fetch (m : Mode) | back (m : Mode) (b : Bool)
  | done (c : Bool)
  deriving DecidableEq

def rule : St → Sym → Option (St × Sym × Dir)
  | .startA,.one => some (.startA,.inp,.right)
  | .startA,.zero => some (.startB,.gate,.right)
  | .startA,.blank => some (.startB,.gate,.right)
  | .startB,.one => some (.startB,.gate,.right)
  | .startB,.zero => some (.rewind false,.wall,.left)
  | .startB,.blank => some (.rewind false,.wall,.left)
  | .rewind false,.blank => some (.at_ .load,.blank,.right)
  | .rewind true,.blank => some (.at_ (.row true),.blank,.right)
  | .rewind k,s => some (.rewind k,s,.left)
  | .at_ .load,.inp => some (.fetch .load,.inpM,.right)
  | .at_ .load,.gate => some (.rewind true,.gate,.left)
  | .at_ (.row c),.val b => some (.fetch (.row c),.valM b,.right)
  | .at_ (.row c),.gate => some (.fetch (.row c),.gateM,.right)
  | .at_ .skip,.gate => some (.fetch .skip,.gateM,.right)
  | .at_ .skip,.wall => some (.rewind true,.wall,.left)
  | .fetch m,.zero => some (.back m false,.used,.left)
  | .fetch m,.blank => some (.back m false,.used,.left)
  | .fetch m,.one => some (.back m true,.used,.left)
  | .fetch m,s => some (.fetch m,s,.right)
  | .back .load b,.inpM => some (.at_ .load,.val b,.right)
  | .back (.row c) b,.valM v => some (.at_ (.row (c && !(b && !v))),.val v,.right)
  | .back (.row c) _,.gateM => some (.done (!c),.val (!c),.right)
  | .back .skip _,.gateM => some (.at_ .skip,.gate,.right)
  | .back m b,s => some (.back m b,s,.left)
  | .done _,.gate => some (.fetch .skip,.gateM,.right)
  | _,_ => none

def modes : List Mode := [.load,.row false,.row true,.skip]
abbrev M : TM where
  Q := St
  S := Sym
  decQ := inferInstance
  decS := inferInstance
  states := [.startA,.startB,.rewind false,.rewind true,.done false,.done true]++
    modes.flatMap fun m => [.at_ m,.fetch m,.back m false,.back m true]
  letters := [.blank,.zero,.one,.inp,.gate,.val false,.val true,.inpM,.gateM,.valM false,.valM true,.wall,.used]
  states_all := by
    intro q
    rcases q with _|_|⟨_|_⟩|⟨_|⟨_|_⟩|_⟩|⟨_|⟨_|_⟩|_⟩|⟨_|⟨_|_⟩|_,_|_⟩|⟨_|_⟩ <;> decide
  letters_all := by intro s; rcases s with _|_|_|_|_|⟨_|_⟩|_|_|⟨_|_⟩|_|_ <;> decide
  start := .startA
  accept := fun q => decide (q = .done true)
  blank := .blank
  bit := fun b => if b then .one else .zero
  distinct := by decide
  rule := rule

/-! ### Walking -/

theorem step_eq {c : Config M} {q : St} {s : Sym} {d : Dir} (h : rule c.state (c.tape c.head) = some (q,s,d)) :
    M.step c = ⟨q,c.head+d.move,fun z => if z = c.head then s else c.tape z⟩ := by
  unfold TM.step
  rw [show M.rule c.state (c.tape c.head) = some (q,s,d) from h]
theorem walk_right {q : St} {τ : Int → Sym} : ∀ (n : Nat) (h : Int),
    (∀ k : Nat, k < n → rule q (τ (h+k)) = some (q,τ (h+k),.right)) →
    M.run n (⟨q,h,τ⟩ : Config M) = ⟨q,h+n,τ⟩
  | 0,h,_ => by rw [show h+((0:Nat):Int) = h by omega]; rfl
  | n+1,h,hs => by
    have h0 := hs 0 (by omega)
    rw [show h+((0:Nat):Int) = h by omega] at h0
    rw [TM.run, step_eq (c := (⟨q,h,τ⟩ : Config M)) h0]
    have e : (fun z => if z = h then τ h else τ z) = τ := by
      funext z; by_cases hz : z = h
      · rw [if_pos hz, hz]
      · rw [if_neg hz]
    show M.run n (⟨q,h+1,fun z => if z = h then τ h else τ z⟩ : Config M) = _
    rw [e, walk_right n (h+1) fun k hk => by
      have := hs (k+1) (by omega)
      rwa [show h+((k+1:Nat):Int) = h+1+(k:Int) by omega] at this]
    rw [show h+1+(n:Int) = h+((n+1:Nat):Int) by omega]
theorem walk_left {q : St} {τ : Int → Sym} : ∀ (n : Nat) (h : Int),
    (∀ k : Nat, k < n → rule q (τ (h-k)) = some (q,τ (h-k),.left)) →
    M.run n (⟨q,h,τ⟩ : Config M) = ⟨q,h-n,τ⟩
  | 0,h,_ => by rw [show h-((0:Nat):Int) = h by omega]; rfl
  | n+1,h,hs => by
    have h0 := hs 0 (by omega)
    rw [show h-((0:Nat):Int) = h by omega] at h0
    rw [TM.run, step_eq (c := (⟨q,h,τ⟩ : Config M)) h0]
    have e : (fun z => if z = h then τ h else τ z) = τ := by
      funext z; by_cases hz : z = h
      · rw [if_pos hz, hz]
      · rw [if_neg hz]
    show M.run n (⟨q,h+-1,fun z => if z = h then τ h else τ z⟩ : Config M) = _
    rw [e, walk_left n (h+-1) fun k hk => by
      have := hs (k+1) (by omega)
      rwa [show h-((k+1:Nat):Int) = h+-1-(k:Int) by omega] at this]
    rw [show h+-1-(n:Int) = h-((n+1:Nat):Int) by omega]

/-! ### The tape during the main part -/

/-- the letter of the input at place `p` -/
def raw (w : List Bool) (p : Nat) : Sym := if p < w.length then (if w.getD p false then .one else .zero) else .blank
def plain : Sym → Bool | .inp => true | .gate => true | .val _ => true | _ => false

/-- state `q`, head at `h`; the wires show `V`; `d` data bits are used -/
structure Is (w : List Bool) (N : Nat) (V : Nat → Sym) (d : Nat) (q : St) (h : Int) (c : Config M) : Prop where
  state : c.state = q
  head : c.head = h
  left : c.tape (-1) = .blank
  wire : ∀ i : Nat, i < N → c.tape i = V i
  wall : c.tape N = .wall
  used : ∀ j : Nat, j < d → c.tape ((N+1+j:Nat):Int) = .used
  rest : ∀ j : Nat, d ≤ j → c.tape ((N+1+j:Nat):Int) = raw w (N+1+j)

variable {w : List Bool} {N d : Nat} {V : Nat → Sym}

theorem Is.pass {q h c} (H : Is w N V d q h c) (hV : ∀ i, i < N → plain (V i) = true) {z : Int} (h0 : 0 ≤ z)
    (h1 : z < N+1+d) : plain (c.tape z) = true ∨ c.tape z = .wall ∨ c.tape z = .used := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, z = k := ⟨z.toNat,by omega⟩
  by_cases h2 : k < N
  · left; rw [H.wire k h2]; exact hV k h2
  · by_cases h3 : k = N
    · right; left; rw [h3]; exact H.wall
    · right; right
      have := H.used (k-(N+1)) (by omega)
      rwa [show N+1+(k-(N+1)) = k by omega] at this

theorem fetch_pass (m : Mode) {s : Sym} (h : plain s = true ∨ s = .wall ∨ s = .used) :
    rule (.fetch m) s = some (.fetch m,s,.right) := by
  cases s <;> simp [plain] at h <;> cases m <;> rfl
theorem back_pass (m : Mode) (b : Bool) {s : Sym} (h : plain s = true ∨ s = .wall ∨ s = .used) :
    rule (.back m b) s = some (.back m b,s,.left) := by
  cases s <;> simp [plain] at h <;> cases m <;> rfl
theorem fetch_raw (m : Mode) (p : Nat) :
    rule (.fetch m) (raw w p) = some (.back m (w.getD p false),.used,.left) := by
  unfold raw
  by_cases h : p < w.length
  · rw [if_pos h]; cases w.getD p false <;> cases m <;> rfl
  · rw [if_neg h, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; cases m <;> rfl

def upd (V : Nat → Sym) (i : Nat) (s : Sym) : Nat → Sym := fun k => if k = i then s else V k

/-- **One data bit**: mark wire `i`, fetch the bit, come back, act on it, go to the next wire. -/
theorem cycle {q q' : St} {m : Mode} {mk s : Sym} {i : Nat} {c : Config M} (H : Is w N V d q i c)
    (hV : ∀ i, i < N → plain (V i) = true) (hi : i < N) (h1 : rule q (V i) = some (.fetch m,mk,.right))
    (h2 : rule (.back m (w.getD (N+1+d) false)) mk = some (q',s,.right)) :
    ∃ t, t ≤ 2*(N+d)+3 ∧ Is w N (upd V i s) (d+1) q' ((i+1:Nat):Int) (M.run t c) := by
  obtain ⟨n,hn⟩ : ∃ n, N+d = i+n := ⟨N+d-i,by omega⟩
  refine ⟨1+(n+(1+(n+1))),by omega,?_⟩
  -- mark
  have a1 : M.run 1 c = ⟨.fetch m,(i:Int)+1,fun z => if z = i then mk else c.tape z⟩ := by
    show M.step c = _
    rw [step_eq (q := .fetch m) (s := mk) (d := .right) (by rw [H.head, H.state, H.wire i hi]; exact h1), H.head]
    rfl
  -- walk right
  have a2 : M.run n (⟨.fetch m,(i:Int)+1,fun z => if z = i then mk else c.tape z⟩ : Config M) =
      ⟨.fetch m,(i:Int)+1+n,fun z => if z = i then mk else c.tape z⟩ := by
    refine walk_right n _ fun k hk => ?_
    simp only [if_neg (show ¬ (i:Int)+1+(k:Int) = i by omega)]
    exact fetch_pass m (H.pass hV (by omega) (by omega))
  -- take the bit
  have e3 : (i:Int)+1+n = ((N+1+d:Nat):Int) := by omega
  have a3 : M.run 1 (⟨.fetch m,(i:Int)+1+n,fun z => if z = i then mk else c.tape z⟩ : Config M) =
      ⟨.back m (w.getD (N+1+d) false),(i:Int)+n,
        fun z => if z = (i:Int)+1+n then .used else if z = i then mk else c.tape z⟩ := by
    show M.step _ = _
    rw [step_eq (q := .back m (w.getD (N+1+d) false)) (s := .used) (d := .left) (by
      show rule (.fetch m) (if (i:Int)+1+n = i then mk else c.tape ((i:Int)+1+n)) = _
      rw [if_neg (by omega), e3, H.rest d (Nat.le_refl d)]; exact fetch_raw m _)]
    show (⟨_,(i:Int)+1+n+-1,_⟩ : Config M) = _
    rw [show (i:Int)+1+n+-1 = (i:Int)+n by omega]
  -- walk back
  have a4 : M.run n (⟨.back m (w.getD (N+1+d) false),(i:Int)+n,
        fun z => if z = (i:Int)+1+n then .used else if z = i then mk else c.tape z⟩ : Config M) =
      ⟨.back m (w.getD (N+1+d) false),(i:Int)+n-n,
        fun z => if z = (i:Int)+1+n then .used else if z = i then mk else c.tape z⟩ := by
    refine walk_left n _ fun k hk => ?_
    simp only [if_neg (show ¬ (i:Int)+n-(k:Int) = (i:Int)+1+n by omega),
      if_neg (show ¬ (i:Int)+n-(k:Int) = i by omega)]
    exact back_pass m _ (H.pass hV (by omega) (by omega))
  -- act
  have a5 : M.run 1 (⟨.back m (w.getD (N+1+d) false),(i:Int)+n-n,
        fun z => if z = (i:Int)+1+n then .used else if z = i then mk else c.tape z⟩ : Config M) =
      ⟨q',(i:Int)+1,fun z => if z = i then s else
        if z = (i:Int)+1+n then .used else if z = i then mk else c.tape z⟩ := by
    show M.step _ = _
    rw [show (i:Int)+n-n = i by omega]
    rw [step_eq (q := q') (s := s) (d := .right) (by
      show rule (.back m _) (if (i:Int) = (i:Int)+1+n then .used else if (i:Int) = i then mk else c.tape i) = _
      rw [if_neg (by omega), if_pos rfl]; exact h2)]
    rfl
  rw [M.run_add, M.run_add, M.run_add, M.run_add, a1, a2, a3, a4, a5]
  refine ⟨rfl,by show (i:Int)+1 = _; omega,?_,fun k hk => ?_,?_,fun j hj => ?_,fun j hj => ?_⟩
  · show (if (-1:Int) = i then s else if (-1:Int) = (i:Int)+1+n then .used else if (-1:Int) = i then mk
      else c.tape (-1)) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact H.left
  · show (if (k:Int) = i then s else if (k:Int) = (i:Int)+1+n then .used else if (k:Int) = i then mk
      else c.tape k) = _
    unfold upd
    by_cases h : k = i
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h]; exact H.wire k hk
  · show (if (N:Int) = i then s else if (N:Int) = (i:Int)+1+n then .used else if (N:Int) = i then mk
      else c.tape N) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact H.wall
  · show (if ((N+1+j:Nat):Int) = i then s else if ((N+1+j:Nat):Int) = (i:Int)+1+n then .used else
      if ((N+1+j:Nat):Int) = i then mk else c.tape ((N+1+j:Nat):Int)) = _
    by_cases h : j = d
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact H.used j (by omega)
  · show (if ((N+1+j:Nat):Int) = i then s else if ((N+1+j:Nat):Int) = (i:Int)+1+n then .used else
      if ((N+1+j:Nat):Int) = i then mk else c.tape ((N+1+j:Nat):Int)) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact H.rest j (by omega)

/-- where the machine continues after going to the left end -/
def again (k : Bool) : St := if k then .at_ (.row true) else .at_ .load
/-- **Back to wire 0.** -/
theorem rewind {k : Bool} {i : Nat} {c : Config M} (H : Is w N V d (.rewind k) ((i:Int)-1) c)
    (hV : ∀ i, i < N → plain (V i) = true) (hi : i ≤ N) :
    Is w N V d (again k) ((0:Nat):Int) (M.run (i+1) c) := by
  obtain ⟨q,h,τ⟩ := c
  obtain rfl : q = _ := H.state
  obtain rfl : h = _ := H.head
  have hl : τ (-1) = .blank := H.left
  have a1 : M.run i (⟨.rewind k,(i:Int)-1,τ⟩ : Config M) = ⟨.rewind k,(i:Int)-1-i,τ⟩ := by
    refine walk_left i _ fun j hj => ?_
    have h1 : plain (τ ((i:Int)-1-j)) = true := by
      have := H.wire (i-1-j) (by omega)
      rw [show ((i-1-j:Nat):Int) = (i:Int)-1-j by omega] at this
      rw [show τ ((i:Int)-1-j) = _ from this]; exact hV _ (by omega)
    generalize τ ((i:Int)-1-j) = s at h1
    cases s <;> simp [plain] at h1 <;> cases k <;> rfl
  have a2 : M.run 1 (⟨.rewind k,(i:Int)-1-i,τ⟩ : Config M) = ⟨again k,0,τ⟩ := by
    show M.step _ = _
    rw [show (i:Int)-1-i = -1 by omega]
    rw [step_eq (q := again k) (s := .blank) (d := .right) (by
      show rule (.rewind k) (τ (-1)) = _
      rw [hl]; cases k <;> rfl)]
    show (⟨again k,-1+1,fun z => if z = -1 then .blank else τ z⟩ : Config M) = _
    congr 1
    funext z; by_cases hz : z = -1
    · rw [if_pos hz, hz, hl]
    · rw [if_neg hz]
  rw [M.run_add, a1, a2]
  exact ⟨rfl,rfl,hl,H.wire,H.wall,H.used,H.rest⟩

/-- a step that only turns round -/
theorem turn {q : St} {i : Nat} {c : Config M} {s : Sym} (H : Is w N V d q i c)
    (hs : c.tape i = s) (h : rule q s = some (.rewind true,s,.left)) :
    Is w N V d (.rewind true) ((i:Int)-1) (M.run 1 c) := by
  have e : M.run 1 c = ⟨.rewind true,(i:Int)-1,c.tape⟩ := by
    show M.step c = _
    rw [step_eq (q := .rewind true) (s := s) (d := .left) (by rw [H.head, H.state, hs]; exact h), H.head]
    show (⟨_,(i:Int)+-1,fun z => if z = i then s else c.tape z⟩ : Config M) = _
    congr 1
    funext z; by_cases hz : z = i
    · rw [if_pos hz, hz, hs]
    · rw [if_neg hz]
  rw [e]
  exact ⟨rfl,rfl,H.left,H.wire,H.wall,H.used,H.rest⟩
end Turing.Eval
