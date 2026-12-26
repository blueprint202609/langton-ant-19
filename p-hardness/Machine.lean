/-! Turing machines and polynomial time.

One tape, infinite in both directions, a finite set of states and a finite tape alphabet.  This is the textbook
definition; nothing here mentions circuits or the ant. -/
namespace Turing

inductive Dir | left | stay | right
def Dir.move : Dir → Int | .left => -1 | .stay => 0 | .right => 1

/-- **A deterministic Turing machine with one tape.**  `Q` is the set of states and `S` the tape alphabet; the
lists `states` and `letters` with `states_all` and `letters_all` say that both are finite.  `rule q s` tells what
to do in state `q` when the head reads `s`: the new state, the letter to write and the move, or `none` to halt. -/
structure TM where
  Q : Type
  S : Type
  decQ : DecidableEq Q
  decS : DecidableEq S
  states : List Q
  letters : List S
  states_all : ∀ q, q ∈ states
  letters_all : ∀ s, s ∈ letters
  start : Q
  accept : Q → Bool
  blank : S
  bit : Bool → S
  distinct : bit false ≠ bit true ∧ bit false ≠ blank ∧ bit true ≠ blank
  rule : Q → S → Option (Q × S × Dir)
attribute [instance] TM.decQ TM.decS

structure Config (M : TM) where
  state : M.Q
  head : Int
  tape : Int → M.S

/-- one step; a halted machine stays as it is -/
def TM.step (M : TM) (c : Config M) : Config M :=
  match M.rule c.state (c.tape c.head) with
  | none => c
  | some (q,s,d) => ⟨q,c.head+d.move,fun z => if z = c.head then s else c.tape z⟩
def TM.run (M : TM) : Nat → Config M → Config M
  | 0,c => c
  | n+1,c => M.run n (M.step c)

/-- the input stands on the cells `0, 1, …`, all other cells are blank, the head is on cell 0 -/
def TM.init (M : TM) (w : List Bool) : Config M :=
  ⟨M.start,0,fun z => if 0 ≤ z ∧ z < (w.length:Int) then M.bit (w.getD z.toNat false) else M.blank⟩

def TM.Halted (M : TM) (c : Config M) : Prop := M.rule c.state (c.tape c.head) = none

/-- **The class P**: a set `A` of words is decided in polynomial time if one machine halts on every word `w`
after at most `(|w|+2)^c` steps, for one fixed `c`, and halts in an accepting state exactly when `A w`. -/
def PolyTime (A : List Bool → Prop) : Prop :=
  ∃ (M : TM) (c : Nat), ∀ w, ∃ t, t ≤ (w.length+2)^c ∧ M.Halted (M.run t (M.init w)) ∧
    (A w ↔ M.accept (M.run t (M.init w)).state = true)

theorem TM.run_add (M : TM) (a b : Nat) (c : Config M) : M.run (a+b) c = M.run b (M.run a c) := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih _
theorem TM.run_succ (M : TM) (n : Nat) (c : Config M) : M.run (n+1) c = M.step (M.run n c) := M.run_add n 1 c
theorem TM.run_halted (M : TM) {c : Config M} (h : M.Halted c) : ∀ n, M.run n c = c
  | 0 => rfl
  | n+1 => by
    have : M.step c = c := by unfold TM.step; rw [show M.rule c.state (c.tape c.head) = none from h]
    rw [TM.run, this]; exact M.run_halted h n

/-- in a set in P the answer can be read at one fixed time -/
theorem PolyTime.at_time {A : List Bool → Prop} (h : PolyTime A) : ∃ (M : TM) (c : Nat), ∀ w,
    (A w ↔ M.accept (M.run ((w.length+2)^c) (M.init w)).state = true) := by
  obtain ⟨M,c,h⟩ := h
  refine ⟨M,c,fun w => ?_⟩
  obtain ⟨t,h1,h2,h3⟩ := h w
  rw [h3, show (w.length+2)^c = t+((w.length+2)^c-t) by omega, M.run_add, M.run_halted h2]

/-! ### A machine as a row of cells that look at their neighbours -/

/-- a tape cell: its letter, and the state if the head is here -/
abbrev TM.Cell (M : TM) := M.S × Option M.Q
def cellAt {M : TM} (c : Config M) (z : Int) : M.Cell := (c.tape z,if z = c.head then some c.state else none)

/-- the state that arrives from a neighbour `u` that moves in direction `d` -/
def TM.arrive (M : TM) (d : Dir) (u : M.Cell) : Option M.Q :=
  match u.2 with
  | none => none
  | some q => match M.rule q u.1, d with
    | some (q',_,.right),.right => some q'
    | some (q',_,.left),.left => some q'
    | _,_ => none
/-- the new content of a cell from the old contents of its left neighbour, itself and its right neighbour -/
def TM.local (M : TM) (l u r : M.Cell) : M.Cell :=
  match u.2 with
  | some q => match M.rule q u.1 with
    | none => u
    | some (q',s,.stay) => (s,some q')
    | some (_,s,_) => (s,none)
  | none => (u.1,(M.arrive .right l).or (M.arrive .left r))

theorem cellAt_step {M : TM} (c : Config M) (z : Int) :
    cellAt (M.step c) z = M.local (cellAt c (z-1)) (cellAt c z) (cellAt c (z+1)) := by
  have hn : ∀ x, x ≠ c.head → cellAt c x = (c.tape x,none) := fun x h => by simp [cellAt, h]
  have hh : cellAt c c.head = (c.tape c.head,some c.state) := by simp [cellAt]
  rcases hr : M.rule c.state (c.tape c.head) with _|⟨q,s,d⟩
  · have hs : M.step c = c := by unfold TM.step; rw [hr]
    rw [hs]
    have arr : ∀ x d, M.arrive d (cellAt c x) = none := by
      intro x d
      by_cases h : x = c.head
      · subst h; simp [TM.arrive, hh, hr]
      · simp [TM.arrive, hn x h]
    by_cases h : z = c.head
    · subst h; rw [hh]; simp [TM.local, hr]
    · rw [hn z h]; simp only [TM.local, arr, Option.or]
  · have hs : M.step c = ⟨q,c.head+d.move,fun z => if z = c.head then s else c.tape z⟩ := by
      unfold TM.step; rw [hr]
    rw [hs]
    by_cases h : z = c.head
    · subst h
      rw [hh]
      cases d <;> simp [TM.local, hr, cellAt, Dir.move] <;> first | omega | exact if_pos (by omega) | exact if_neg (by omega)
    · rw [hn z h]
      have e1 : cellAt (⟨q,c.head+d.move,fun z => if z = c.head then s else c.tape z⟩ : Config M) z =
          (c.tape z,if z = c.head+d.move then some q else none) := by simp [cellAt, h]
      rw [e1]
      by_cases h1 : z-1 = c.head
      · have h2 : z+1 ≠ c.head := by omega
        rw [h1, hh, hn _ h2]
        cases d <;> simp [TM.local, TM.arrive, hr, Dir.move] <;> first | omega | exact if_pos (by omega) | exact if_neg (by omega)
      · rw [hn _ h1]
        by_cases h2 : z+1 = c.head
        · rw [h2, hh]
          cases d <;> simp [TM.local, TM.arrive, hr, Dir.move] <;> first | omega | exact if_pos (by omega) | exact if_neg (by omega)
        · rw [hn _ h2]
          cases d <;> simp [TM.local, TM.arrive, Dir.move] <;> first | omega | exact if_pos (by omega) | exact if_neg (by omega)

/-! ### Numbers for cells -/

def TM.cells (M : TM) : List M.Cell := M.letters.flatMap fun s => (s,none)::M.states.map fun q => (s,some q)
theorem TM.cells_all (M : TM) (u : M.Cell) : u ∈ M.cells := by
  obtain ⟨s,o⟩ := u
  refine List.mem_flatMap.2 ⟨s,M.letters_all s,?_⟩
  cases o with
  | none => exact List.mem_cons_self
  | some q => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨q,M.states_all q,rfl⟩)
def TM.size (M : TM) : Nat := M.cells.length
def TM.code (M : TM) (u : M.Cell) : Nat := M.cells.idxOf u
def TM.cell (M : TM) (a : Nat) : M.Cell := M.cells.getD a (M.blank,none)
theorem TM.code_lt (M : TM) (u : M.Cell) : M.code u < M.size := List.idxOf_lt_length_of_mem (M.cells_all u)
theorem TM.cell_code (M : TM) (u : M.Cell) : M.cell (M.code u) = u := by
  have h := M.code_lt u
  unfold TM.cell TM.code at *
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_idxOf h
theorem TM.size_pos (M : TM) : 0 < M.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.code_lt (M.blank,none))

end Turing
