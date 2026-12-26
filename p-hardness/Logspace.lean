/-! Computation in logarithmic space.

A program has finitely many registers holding natural numbers.  It can add or subtract one, test for zero,
loop, ask for the input bit at the position given by a register, ask whether that position lies beyond the
end of the input, and append a bit to the output.
The input is never changed and the output is never read.  `LogSpace f` says that one fixed program computes
`f` while no register ever exceeds a fixed polynomial of the input length, i.e. every register needs only
`O(log n)` bits.  This file uses nothing about the ant. -/
namespace LogSpaceModel

inductive Prog
  | skip
  | inc (r : Nat)
  | dec (r : Nat)
  | seq (p q : Prog)
  | ifz (r : Nat) (p q : Prog)
  | ifbit (r : Nat) (p q : Prog)
  | ifend (r : Nat) (p q : Prog)
  | loop (r : Nat) (p : Prog)
  | emit (b : Bool)

abbrev Regs := Nat → Nat
def put (R : Regs) (r v : Nat) : Regs := fun i => if i = r then v else R i

/-- `Run w B p R R' o`: on input `w`, program `p` started with registers `R` stops with registers `R'`,
has written `o`, and never raised a register above `B`. -/
inductive Run (w : List Bool) (B : Nat) : Prog → Regs → Regs → List Bool → Prop
  | skip {R} : Run w B .skip R R []
  | inc {r R} : R r < B → Run w B (.inc r) R (put R r (R r+1)) []
  | dec {r R} : Run w B (.dec r) R (put R r (R r-1)) []
  | seq {p q R S T a b} : Run w B p R S a → Run w B q S T b → Run w B (.seq p q) R T (a++b)
  | ifz0 {r p q R S a} : R r = 0 → Run w B p R S a → Run w B (.ifz r p q) R S a
  | ifz1 {r p q R S a} : R r ≠ 0 → Run w B q R S a → Run w B (.ifz r p q) R S a
  | bit1 {r p q R S a} : w.getD (R r) false = true → Run w B p R S a → Run w B (.ifbit r p q) R S a
  | bit0 {r p q R S a} : w.getD (R r) false = false → Run w B q R S a → Run w B (.ifbit r p q) R S a
  | end1 {r p q R S a} : w.length ≤ R r → Run w B p R S a → Run w B (.ifend r p q) R S a
  | end0 {r p q R S a} : ¬ w.length ≤ R r → Run w B q R S a → Run w B (.ifend r p q) R S a
  | stop {r p R} : R r = 0 → Run w B (.loop r p) R R []
  | again {r p R S T a b} : R r ≠ 0 → Run w B p R S a → Run w B (.loop r p) S T b → Run w B (.loop r p) R T (a++b)
  | emit {b R} : Run w B (.emit b) R R [b]

/-- `f` can be computed in logarithmic space -/
def LogSpace (f : List Bool → List Bool) : Prop :=
  ∃ (p : Prog) (c : Nat), ∀ w, ∃ R, Run w ((w.length+2)^c) p (fun _ => 0) R (f w)

/-- a program has only one result, so it really computes a function -/
theorem Run.det {w B C p R S a} (h : Run w B p R S a) : ∀ {T b}, Run w C p R T b → S = T ∧ a = b := by
  induction h with
  | skip => intro T b h; cases h; exact ⟨rfl,rfl⟩
  | inc _ => intro T b h; cases h; exact ⟨rfl,rfl⟩
  | dec => intro T b h; cases h; exact ⟨rfl,rfl⟩
  | emit => intro T b h; cases h; exact ⟨rfl,rfl⟩
  | seq _ _ ih1 ih2 =>
    intro T b h; cases h with
    | seq h1 h2 =>
      obtain ⟨rfl,rfl⟩ := ih1 h1; obtain ⟨rfl,rfl⟩ := ih2 h2; exact ⟨rfl,rfl⟩
  | ifz0 h0 _ ih =>
    intro T b h; cases h with
    | ifz0 _ h => exact ih h
    | ifz1 h1 _ => exact absurd h0 h1
  | ifz1 h0 _ ih =>
    intro T b h; cases h with
    | ifz0 h1 _ => exact absurd h1 h0
    | ifz1 _ h => exact ih h
  | bit1 h0 _ ih =>
    intro T b h; cases h with
    | bit1 _ h => exact ih h
    | bit0 h1 _ => rw [h0] at h1; cases h1
  | bit0 h0 _ ih =>
    intro T b h; cases h with
    | bit1 h1 _ => rw [h0] at h1; cases h1
    | bit0 _ h => exact ih h
  | end1 h0 _ ih =>
    intro T b h; cases h with
    | end1 _ h => exact ih h
    | end0 h1 _ => exact absurd h0 h1
  | end0 h0 _ ih =>
    intro T b h; cases h with
    | end1 h1 _ => exact absurd h1 h0
    | end0 _ h => exact ih h
  | stop h0 =>
    intro T b h; cases h with
    | stop _ => exact ⟨rfl,rfl⟩
    | again h1 _ _ => exact absurd h0 h1
  | again h0 _ _ ih1 ih2 =>
    intro T b h; cases h with
    | stop h1 => exact absurd h1 h0
    | again _ h1 h2 =>
      obtain ⟨rfl,rfl⟩ := ih1 h1; obtain ⟨rfl,rfl⟩ := ih2 h2; exact ⟨rfl,rfl⟩

/-- registers stay below the bound -/
theorem Run.bounded {w B p R S a} (h : Run w B p R S a) : (∀ i, R i ≤ B) → ∀ i, S i ≤ B := by
  induction h with
  | skip => exact id
  | emit => exact id
  | stop _ => exact id
  | @inc r R h => intro hR i; unfold put; by_cases hi : i = r <;> simp only [hi, if_true, if_false]
                  <;> first | omega | exact hR i
  | @dec r R => intro hR i; unfold put; have := hR r; by_cases hi : i = r <;> simp only [hi, if_true, if_false]
                <;> first | omega | exact hR i
  | seq _ _ ih1 ih2 => exact fun hR => ih2 (ih1 hR)
  | again _ _ _ ih1 ih2 => exact fun hR => ih2 (ih1 hR)
  | ifz0 _ _ ih => exact ih
  | ifz1 _ _ ih => exact ih
  | bit1 _ _ ih => exact ih
  | bit0 _ _ ih => exact ih
  | end1 _ _ ih => exact ih
  | end0 _ _ ih => exact ih

/-- a number up to `(n+2)^c` has at most `c·(log₂(n+2)+1)` binary digits -/
theorem bits_bound {n c v : Nat} (h : v ≤ (n+2)^c) : v ≤ 2^(c*((n+2).log2+1)) := by
  refine Nat.le_trans h ?_
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) c

/-! ### Small programs -/

theorem Run.cast {w B p R S T a} (h : Run w B p R S a) (e : S = T) : Run w B p R T a := e ▸ h
theorem Run.seq0 {w B p q R S T} (h1 : Run w B p R S []) (h2 : Run w B q S T []) :
    Run w B (.seq p q) R T [] := Run.seq h1 h2

theorem loop_run {w B r p} (S : Nat → Regs) (O : Nat → List Bool) (n : Nat) (h0 : S n r = 0) : ∀ k, k ≤ n →
    (∀ i, i < n → S i r ≠ 0 ∧ Run w B p (S i) (S (i+1)) (O i)) →
    Run w B (.loop r p) (S (n-k)) (S n) ((List.range' (n-k) k).flatMap O) := by
  intro k
  induction k with
  | zero => intro _ _; exact Run.stop h0
  | succ k ih =>
    intro hk h
    obtain ⟨h1,h2⟩ := h (n-(k+1)) (by omega)
    rw [List.range'_succ, List.flatMap_cons]
    have h3 := ih (by omega) h
    rw [show n-k = n-(k+1)+1 by omega] at h3
    exact Run.again h1 h2 h3

theorem loop_silent {w B r p} (S : Nat → Regs) (n : Nat) (h0 : S n r = 0)
    (h : ∀ i, i < n → S i r ≠ 0 ∧ Run w B p (S i) (S (i+1)) []) : Run w B (.loop r p) (S 0) (S n) [] := by
  have := loop_run S (fun _ => []) n h0 n (Nat.le_refl n) h
  rw [Nat.sub_self] at this
  rwa [show ((List.range' 0 n).flatMap fun _ => ([]:List Bool)) = [] by simp] at this

/-- registers `R` below `t`, then the five numbers, then zeros -/
def block (R : Regs) (t a b c d e : Nat) : Regs := fun i =>
  if i < t then R i else if i = t then a else if i = t+1 then b else if i = t+2 then c
    else if i = t+3 then d else if i = t+4 then e else 0

section
variable {w : List Bool} {B : Nat} {R : Regs} {t a b c d e : Nat}
theorem put0 (v) : put (block R t a b c d e) t v = block R t v b c d e := by
  funext i; unfold put block; (repeat' split) <;> first | rfl | omega
theorem put1 (v) : put (block R t a b c d e) (t+1) v = block R t a v c d e := by
  funext i; unfold put block; (repeat' split) <;> first | rfl | omega
theorem put2 (v) : put (block R t a b c d e) (t+2) v = block R t a b v d e := by
  funext i; unfold put block; (repeat' split) <;> first | rfl | omega
theorem put3 (v) : put (block R t a b c d e) (t+3) v = block R t a b c v e := by
  funext i; unfold put block; (repeat' split) <;> first | rfl | omega
theorem put4 (v) : put (block R t a b c d e) (t+4) v = block R t a b c d v := by
  funext i; unfold put block; (repeat' split) <;> first | rfl | omega
theorem get0 : block R t a b c d e t = a := by simp [block]
theorem get1 : block R t a b c d e (t+1) = b := by
  unfold block; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem get2 : block R t a b c d e (t+2) = c := by
  unfold block; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem get3 : block R t a b c d e (t+3) = d := by
  unfold block; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem get4 : block R t a b c d e (t+4) = e := by
  unfold block; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem getlow {i} (h : i < t) : block R t a b c d e i = R i := if_pos h

theorem inc0 (h : a < B) : Run w B (.inc t) (block R t a b c d e) (block R t (a+1) b c d e) [] :=
  (Run.inc (by rw [get0]; exact h)).cast (by rw [get0, put0])
theorem inc1 (h : b < B) : Run w B (.inc (t+1)) (block R t a b c d e) (block R t a (b+1) c d e) [] :=
  (Run.inc (by rw [get1]; exact h)).cast (by rw [get1, put1])
theorem inc2 (h : c < B) : Run w B (.inc (t+2)) (block R t a b c d e) (block R t a b (c+1) d e) [] :=
  (Run.inc (by rw [get2]; exact h)).cast (by rw [get2, put2])
theorem inc3 (h : d < B) : Run w B (.inc (t+3)) (block R t a b c d e) (block R t a b c (d+1) e) [] :=
  (Run.inc (by rw [get3]; exact h)).cast (by rw [get3, put3])
theorem inc4 (h : e < B) : Run w B (.inc (t+4)) (block R t a b c d e) (block R t a b c d (e+1)) [] :=
  (Run.inc (by rw [get4]; exact h)).cast (by rw [get4, put4])
theorem dec0 : Run w B (.dec t) (block R t a b c d e) (block R t (a-1) b c d e) [] :=
  Run.dec.cast (by rw [get0, put0])
theorem dec1 : Run w B (.dec (t+1)) (block R t a b c d e) (block R t a (b-1) c d e) [] :=
  Run.dec.cast (by rw [get1, put1])
theorem dec2 : Run w B (.dec (t+2)) (block R t a b c d e) (block R t a b (c-1) d e) [] :=
  Run.dec.cast (by rw [get2, put2])
theorem dec3 : Run w B (.dec (t+3)) (block R t a b c d e) (block R t a b c (d-1) e) [] :=
  Run.dec.cast (by rw [get3, put3])
theorem dec4 : Run w B (.dec (t+4)) (block R t a b c d e) (block R t a b c d (e-1)) [] :=
  Run.dec.cast (by rw [get4, put4])
end

theorem block_congr {R t a b c d e a' b' c' d' e'} (h : a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e') :
    block R t a b c d e = block R t a' b' c' d' e' := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h; rfl

section
variable {w : List Bool} {B : Nat} {R : Regs} {t : Nat}

def clear (r : Nat) : Prog := .loop r (.dec r)
theorem clear0 (a b c d e) : Run w B (clear t) (block R t a b c d e) (block R t 0 b c d e) [] := by
  have := loop_silent (w := w) (B := B) (r := t) (p := .dec t) (fun i => block R t (a-i) b c d e) a
    (by simp [get0]) (fun i hi => ⟨by simp only [get0]; omega,dec0⟩)
  exact this.cast (block_congr (by omega))
theorem clear1 (a b c d e) : Run w B (clear (t+1)) (block R t a b c d e) (block R t a 0 c d e) [] := by
  have := loop_silent (w := w) (B := B) (r := t+1) (p := .dec (t+1)) (fun i => block R t a (b-i) c d e) b
    (by simp [get1]) (fun i hi => ⟨by simp only [get1]; omega,dec1⟩)
  exact this.cast (block_congr (by omega))
theorem clear2 (a b c d e) : Run w B (clear (t+2)) (block R t a b c d e) (block R t a b 0 d e) [] := by
  have := loop_silent (w := w) (B := B) (r := t+2) (p := .dec (t+2)) (fun i => block R t a b (c-i) d e) c
    (by simp [get2]) (fun i hi => ⟨by simp only [get2]; omega,dec2⟩)
  exact this.cast (block_congr (by omega))

/-- `t := t + (t+1)` -/
def addP (t : Nat) : Prog := .loop (t+1) (.seq (.dec (t+1)) (.inc t))
theorem add_run {a b : Nat} (h : a+b ≤ B) : Run w B (addP t) (block R t a b 0 0 0) (block R t (a+b) 0 0 0 0) [] := by
  have := loop_silent (w := w) (B := B) (r := t+1) (p := .seq (.dec (t+1)) (.inc t))
    (fun i => block R t (a+i) (b-i) 0 0 0) b (by simp [get1])
    (fun i hi => ⟨by simp only [get1]; omega,dec1.seq0 (inc0 (by omega))⟩)
  exact this.cast (block_congr (by omega))

/-- `t := t - (t+1)` -/
def subP (t : Nat) : Prog := .loop (t+1) (.seq (.dec (t+1)) (.dec t))
theorem sub_run {a b : Nat} : Run w B (subP t) (block R t a b 0 0 0) (block R t (a-b) 0 0 0 0) [] := by
  have := loop_silent (w := w) (B := B) (r := t+1) (p := .seq (.dec (t+1)) (.dec t))
    (fun i => block R t (a-i) (b-i) 0 0 0) b (by simp [get1])
    (fun i hi => ⟨by simp only [get1]; omega,(dec1.seq0 dec0).cast (block_congr (by omega))⟩)
  exact this.cast (block_congr (by omega))

/-- `t+2 := t+2 + (t+1)`, using `t+4` -/
def addCopy (t : Nat) : Prog :=
  .seq (.loop (t+1) (.seq (.dec (t+1)) (.seq (.inc (t+2)) (.inc (t+4)))))
    (.loop (t+4) (.seq (.dec (t+4)) (.inc (t+1))))
theorem addCopy_run {a b c d : Nat} (_ : b ≤ B) (h : c+b ≤ B) :
    Run w B (addCopy t) (block R t a b c d 0) (block R t a b (c+b) d 0) [] := by
  have h1 := loop_silent (w := w) (B := B) (r := t+1) (p := .seq (.dec (t+1)) (.seq (.inc (t+2)) (.inc (t+4))))
    (fun i => block R t a (b-i) (c+i) d i) b (by simp [get1])
    (fun i hi => ⟨by simp only [get1]; omega,dec1.seq0 ((inc2 (by omega)).seq0 (inc4 (by omega)))⟩)
  have h2 := loop_silent (w := w) (B := B) (r := t+4) (p := .seq (.dec (t+4)) (.inc (t+1)))
    (fun i => block R t a i (c+b) d (b-i)) b (by simp [get4])
    (fun i hi => ⟨by simp only [get4]; omega,dec4.seq0 (inc1 (by omega))⟩)
  exact Run.seq0 (h1.cast (block_congr (by omega))) (h2.cast (block_congr (by omega)))

/-- `t := t+2`, `t+2 := 0` (for `t = 0`) -/
def moveP (t k : Nat) : Prog := .loop (t+k) (.seq (.dec (t+k)) (.inc t))
theorem move2 {c : Nat} (h : c ≤ B) : Run w B (moveP t 2) (block R t 0 0 c 0 0) (block R t c 0 0 0 0) [] := by
  have := loop_silent (w := w) (B := B) (r := t+2) (p := .seq (.dec (t+2)) (.inc t))
    (fun i => block R t i 0 (c-i) 0 0) c (by simp [get2])
    (fun i hi => ⟨by simp only [get2]; omega,dec2.seq0 (inc0 (by omega))⟩)
  exact this.cast (block_congr (by omega))
theorem move1 {c : Nat} (h : c ≤ B) : Run w B (moveP t 1) (block R t 0 c 0 0 0) (block R t c 0 0 0 0) [] := by
  have := loop_silent (w := w) (B := B) (r := t+1) (p := .seq (.dec (t+1)) (.inc t))
    (fun i => block R t i (c-i) 0 0 0) c (by simp [get1])
    (fun i hi => ⟨by simp only [get1]; omega,dec1.seq0 (inc0 (by omega))⟩)
  exact this.cast (block_congr (by omega))
theorem move3 {c : Nat} (h : c ≤ B) : Run w B (moveP t 3) (block R t 0 0 0 c 0) (block R t c 0 0 0 0) [] := by
  have := loop_silent (w := w) (B := B) (r := t+3) (p := .seq (.dec (t+3)) (.inc t))
    (fun i => block R t i 0 0 (c-i) 0) c (by simp [get3])
    (fun i hi => ⟨by simp only [get3]; omega,dec3.seq0 (inc0 (by omega))⟩)
  exact this.cast (block_congr (by omega))

/-- `t := t * (t+1)` -/
def mulP (t : Nat) : Prog :=
  .seq (.loop t (.seq (.dec t) (addCopy t))) (.seq (clear (t+1)) (moveP t 2))
theorem mul_run {a b : Nat} (hb : b ≤ B) (h : a*b ≤ B) :
    Run w B (mulP t) (block R t a b 0 0 0) (block R t (a*b) 0 0 0 0) [] := by
  have h1 := loop_silent (w := w) (B := B) (r := t) (p := .seq (.dec t) (addCopy t))
    (fun i => block R t (a-i) b (i*b) 0 0) a (by simp [get0])
    (fun i hi => ⟨by simp only [get0]; omega,by
      have h2 : (i+1)*b ≤ a*b := Nat.mul_le_mul_right b hi
      have h3 : (i+1)*b = i*b+b := Nat.succ_mul i b
      exact (dec0.seq0 (addCopy_run hb (by omega))).cast (block_congr (by omega))⟩)
  exact Run.seq0 (S := block R t 0 b (a*b) 0 0) (by simpa using h1) ((clear1 _ _ _ _ _).seq0 (move2 h))

/-- rest of the count down from `b` after `k` steps, and number of full rounds -/
def left (b k : Nat) : Nat := if b = 0 then 0 else b-k%b
def rounds (b k : Nat) : Nat := if b = 0 then k else k/b
theorem rounds_le (b k : Nat) : rounds b k ≤ k := by
  unfold rounds; split
  · exact Nat.le_refl k
  · exact Nat.div_le_self k b
theorem count_step (b k : Nat) :
    (left b k-1 = 0 ∧ left b (k+1) = b ∧ rounds b (k+1) = rounds b k+1) ∨
    (left b k-1 ≠ 0 ∧ left b (k+1) = left b k-1 ∧ rounds b (k+1) = rounds b k) := by
  unfold left rounds
  by_cases hb : b = 0
  · subst hb; simp
  · simp only [if_neg hb]
    have h1 := Nat.mod_lt k (Nat.pos_of_ne_zero hb)
    have h2 := Nat.div_add_mod k b
    by_cases h : k%b+1 = b
    · left
      have e : k+1 = b*(k/b+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have h3 : (k+1)%b = 0 := by rw [e]; exact Nat.mul_mod_right _ _
      have h4 : (k+1)/b = k/b+1 := by rw [e]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hb)
      omega
    · right
      have h3 : (k+1)%b = k%b+1 := by
        rw [← h2, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      have h4 : (k+1)/b = k/b := by
        have h5 := Nat.div_add_mod (k+1) b
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb) (by omega)
      omega

/-- `t := t / (t+1)` -/
def divP (t : Nat) : Prog :=
  .seq (addCopy t) (.seq
    (.loop t (.seq (.dec t) (.seq (.dec (t+2)) (.ifz (t+2) (.seq (.inc (t+3)) (addCopy t)) .skip))))
    (.seq (clear (t+1)) (.seq (clear (t+2)) (moveP t 3))))
theorem div_run {a b : Nat} (ha : a ≤ B) (hb : b ≤ B) :
    Run w B (divP t) (block R t a b 0 0 0) (block R t (rounds b a) 0 0 0 0) [] := by
  have h0 : Run w B (addCopy t) (block R t a b 0 0 0) (block R t a b b 0 0) [] :=
    (addCopy_run hb (by omega)).cast (block_congr (by omega))
  have h1 := loop_silent (w := w) (B := B) (r := t)
    (p := .seq (.dec t) (.seq (.dec (t+2)) (.ifz (t+2) (.seq (.inc (t+3)) (addCopy t)) .skip)))
    (fun i => block R t (a-i) b (left b i) (rounds b i) 0) a (by simp [get0])
    (fun i hi => ⟨by simp only [get0]; omega,by
      have h2 := rounds_le b (i+1)
      refine dec0.seq0 (dec2.seq0 ?_)
      rcases count_step b i with ⟨h3,h4,h5⟩|⟨h3,h4,h5⟩
      · refine Run.ifz0 (by rw [get2]; exact h3) ?_
        exact ((inc3 (by omega)).seq0 (addCopy_run hb (by omega))).cast (block_congr (by omega))
      · exact Run.ifz1 (by rw [get2]; exact h3) (Run.skip.cast (block_congr (by omega)))⟩)
  have hr := rounds_le b a
  have e : left b 0 = b ∧ rounds b 0 = 0 := by
    unfold left rounds; split <;> simp_all
  refine h0.seq0 (Run.seq0 (S := block R t 0 b (left b a) (rounds b a) 0) ?_
    ((clear1 _ _ _ _ _).seq0 ((clear2 _ _ _ _ _).seq0 (move3 (by omega)))))
  have h1 := h1.cast (block_congr (a':=0) (b':=b) (c':=left b a) (d':=rounds b a) (e':=0) (by omega))
  simpa only [e.1, e.2, Nat.sub_zero] using h1

/-- number of consecutive ones of the input from position `p` on -/
def ones (w : List Bool) (p : Nat) : Nat := ((w.drop p).takeWhile id).length

theorem ones_spec (w : List Bool) (p : Nat) :
    (∀ i, i < ones w p → w.getD (p+i) false = true) ∧ w.getD (p+ones w p) false = false ∧
    (ones w p = 0 ∨ p+ones w p ≤ w.length) := by
  unfold ones
  have key : ∀ l : List Bool, (∀ i, i < (l.takeWhile id).length → l.getD i false = true) ∧
      l.getD (l.takeWhile id).length false = false ∧ (l.takeWhile id).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      cases b with
      | false => simp
      | true =>
        simp only [List.takeWhile_cons, id_eq, if_true, List.length_cons]
        refine ⟨fun i hi => ?_,by simpa using ih.2.1,by omega⟩
        cases i with
        | zero => rfl
        | succ i => simpa using ih.1 i (by omega)
  have h := key (w.drop p)
  have e : ∀ i, (w.drop p).getD i false = w.getD (p+i) false := by
    intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [e, List.length_drop] at h
  exact ⟨h.1,h.2.1,by omega⟩

/-- `t := ones w t` -/
def onesP (t : Nat) : Prog :=
  .seq (.inc (t+2)) (.seq
    (.loop (t+2) (.ifbit t (.seq (.inc t) (.inc (t+1))) (.dec (t+2))))
    (.seq (clear t) (moveP t 1)))
theorem ones_run {p : Nat} (hp : p ≤ B) (hB : w.length < B) :
    Run w B (onesP t) (block R t p 0 0 0 0) (block R t (ones w p) 0 0 0 0) [] := by
  obtain ⟨h1,h2,h3⟩ := ones_spec w p
  generalize ones w p = n at *
  have hl := loop_silent (w := w) (B := B) (r := t+2) (p := .ifbit t (.seq (.inc t) (.inc (t+1))) (.dec (t+2)))
    (fun i => if i ≤ n then block R t (p+i) i 1 0 0 else block R t (p+n) n 0 0 0) (n+1)
    (by rw [if_neg (by omega), get2])
    (fun i hi => by
      rw [if_pos (by omega)]
      refine ⟨by rw [get2]; omega,?_⟩
      by_cases h : i < n
      · rw [if_pos (by omega)]
        exact Run.bit1 (by rw [get0]; exact h1 i h) ((inc0 (by omega)).seq0 (inc1 (by omega)))
      · rw [if_neg (by omega)]
        obtain rfl : i = n := by omega
        exact Run.bit0 (by rw [get0]; exact h2) dec2)
  rw [if_pos (by omega), if_neg (by omega)] at hl
  exact (inc2 (by omega)).seq0 (Run.seq0 (hl.cast rfl) ((clear0 _ _ _ _ _).seq0 (move1 (by omega))))

/-- `t := w.length` -/
def lenP (t : Nat) : Prog :=
  .seq (.inc (t+2)) (.loop (t+2) (.ifend t (.dec (t+2)) (.inc t)))
theorem len_run (hB : w.length < B) :
    Run w B (lenP t) (block R t 0 0 0 0 0) (block R t w.length 0 0 0 0) [] := by
  have hl := loop_silent (w := w) (B := B) (r := t+2) (p := .ifend t (.dec (t+2)) (.inc t))
    (fun i => if i ≤ w.length then block R t i 0 1 0 0 else block R t w.length 0 0 0 0) (w.length+1)
    (by rw [if_neg (by omega), get2])
    (fun i hi => by
      rw [if_pos (by omega)]
      refine ⟨by rw [get2]; omega,?_⟩
      by_cases h : i < w.length
      · rw [if_pos (by omega)]
        exact Run.end0 (by rw [get0]; omega) (inc0 (by omega))
      · rw [if_neg (by omega)]
        obtain rfl : i = w.length := by omega
        exact Run.end1 (by rw [get0]; omega) dec2)
  rw [if_pos (by omega), if_neg (by omega)] at hl
  exact (inc2 (by omega)).seq0 hl

/-- `t := ` register 0, using `t+1` -/
def copyP (t : Nat) : Prog :=
  .seq (.loop 0 (.seq (.dec 0) (.seq (.inc t) (.inc (t+1))))) (.loop (t+1) (.seq (.dec (t+1)) (.inc 0)))
theorem put_low {a b c d e i v : Nat} (h : i < t) : put (block R t a b c d e) i v = block (put R i v) t a b c d e := by
  funext k; by_cases hk : k = i
  · subst hk; simp [put, block, h]
  · simp [put, block, hk]
theorem copy_run (ht : 0 < t) (h : R 0 ≤ B) :
    Run w B (copyP t) (block R t 0 0 0 0 0) (block R t (R 0) 0 0 0 0) [] := by
  have pp : ∀ x y, put (put R 0 x) 0 y = put R 0 y := by intro x y; funext i; unfold put; split <;> rfl
  have p0 : ∀ x, put R 0 x 0 = x := fun x => if_pos rfl
  have pr : put R 0 (R 0) = R := by funext i; unfold put; split <;> simp_all
  have h1 := loop_silent (w := w) (B := B) (r := 0) (p := .seq (.dec 0) (.seq (.inc t) (.inc (t+1))))
    (fun i => block (put R 0 (R 0-i)) t i i 0 0 0) (R 0) (by rw [getlow ht, p0]; omega)
    (fun i hi => ⟨by rw [getlow ht, p0]; omega,by
      refine (Run.dec.cast ?_).seq0 ((inc0 (by omega)).seq0 (inc1 (by omega)))
      rw [getlow ht, put_low ht, pp, p0, Nat.sub_sub]⟩)
  have h2 := loop_silent (w := w) (B := B) (r := t+1) (p := .seq (.dec (t+1)) (.inc 0))
    (fun i => block (put R 0 i) t (R 0) (R 0-i) 0 0 0) (R 0) (by rw [get1]; omega)
    (fun i hi => ⟨by rw [get1]; omega,by
      refine dec1.seq0 ((Run.inc (by rw [getlow ht, p0]; omega)).cast ?_)
      rw [getlow ht, put_low ht, pp, p0, Nat.sub_sub]⟩)
  simp only [Nat.sub_self, Nat.sub_zero, pr] at h1 h2
  exact h1.seq0 h2

/-- `t := n` (for `t = 0`) -/
def constP (t : Nat) : Nat → Prog
  | 0 => .skip
  | n+1 => .seq (constP t n) (.inc t)
theorem const_run : ∀ {n : Nat}, n ≤ B → Run w B (constP t n) (block R t 0 0 0 0 0) (block R t n 0 0 0 0) []
  | 0, _ => Run.skip
  | n+1, h => (const_run (n := n) (by omega)).seq0 (inc0 (by omega))
end

/-! ### Expressions -/

/-- numbers computed from the input `w` and one number `v` -/
inductive E
  | var | const (n : Nat) | add (a b : E) | sub (a b : E) | mul (a b : E) | div (a b : E)
  | ite (c a b : E) | bit (a : E) | ones (a : E) | len

def E.val (w : List Bool) (v : Nat) : E → Nat
  | .var => v | .const n => n | .add a b => a.val w v+b.val w v | .sub a b => a.val w v-b.val w v
  | .mul a b => a.val w v*b.val w v | .div a b => rounds (b.val w v) (a.val w v)
  | .ite c a b => if c.val w v ≠ 0 then a.val w v else b.val w v
  | .bit a => if w.getD (a.val w v) false then 1 else 0
  | .ones a => LogSpaceModel.ones w (a.val w v)
  | .len => w.length

/-- largest number met on the way -/
def E.big (w : List Bool) (v : Nat) : E → Nat
  | .var => v | .const n => n | .add a b => a.big w v+b.big w v | .sub a b => a.big w v+b.big w v
  | .mul a b => (a.big w v+1)*(b.big w v+1) | .div a b => a.big w v+b.big w v
  | .ite c a b => c.big w v+a.big w v+b.big w v
  | .bit a => a.big w v+1
  | .ones a => a.big w v+w.length+1
  | .len => w.length+1

def E.prog (t : Nat) : E → Prog
  | .var => copyP t | .const n => constP t n
  | .add a b => .seq (a.prog t) (.seq (b.prog (t+1)) (addP t))
  | .sub a b => .seq (a.prog t) (.seq (b.prog (t+1)) (subP t))
  | .mul a b => .seq (a.prog t) (.seq (b.prog (t+1)) (mulP t))
  | .div a b => .seq (a.prog t) (.seq (b.prog (t+1)) (divP t))
  | .ite c a b => .seq (c.prog t) (.ifz t (b.prog t) (.seq (clear t) (a.prog t)))
  | .bit a => .seq (a.prog t) (.ifbit t (.seq (clear t) (.inc t)) (clear t))
  | .ones a => .seq (a.prog t) (onesP t)
  | .len => lenP t

theorem E.val_le (w v) : ∀ e : E, e.val w v ≤ e.big w v := by
  intro e
  induction e with
  | var => exact Nat.le_refl _
  | const n => exact Nat.le_refl _
  | add a b ha hb => simp only [val, big]; omega
  | sub a b ha hb => simp only [val, big]; omega
  | mul a b ha hb => exact Nat.mul_le_mul (by omega) (by omega)
  | div a b ha hb => simp only [val, big]; have := rounds_le (b.val w v) (a.val w v); omega
  | ite c a b hc ha hb => simp only [val, big]; split <;> omega
  | bit a ha => simp only [val, big]; split <;> omega
  | ones a ha =>
    simp only [val, big]; have := (ones_spec w (a.val w v)).2.2; omega
  | len => exact Nat.le_succ _

theorem block_next (R : Regs) (t a b : Nat) :
    block (block R t a 0 0 0 0) (t+1) b 0 0 0 0 = block R t a b 0 0 0 := by
  funext i; unfold block; (repeat' split) <;> first | rfl | omega

/-- **Every expression is computed in place**, with no register above `big`. -/
theorem E.run {w B} (e : E) : ∀ (R : Regs) (t : Nat), 0 < t → e.big w (R 0) ≤ B →
    Run w B (e.prog t) (block R t 0 0 0 0 0) (block R t (e.val w (R 0)) 0 0 0 0) [] := by
  have two : ∀ (a b : E) (q : Prog) (x : Nat) (R : Regs) (t : Nat), 0 < t →
      Run w B (a.prog t) (block R t 0 0 0 0 0) (block R t (a.val w (R 0)) 0 0 0 0) [] →
      (∀ R' : Regs, R' 0 = R 0 → Run w B (b.prog (t+1)) (block R' (t+1) 0 0 0 0 0)
        (block R' (t+1) (b.val w (R 0)) 0 0 0 0) []) →
      Run w B q (block R t (a.val w (R 0)) (b.val w (R 0)) 0 0 0) (block R t x 0 0 0 0) [] →
      Run w B (.seq (a.prog t) (.seq (b.prog (t+1)) q)) (block R t 0 0 0 0 0) (block R t x 0 0 0 0) [] := by
    intro a b q x R t ht ha hb hq
    have h := hb (block R t (a.val w (R 0)) 0 0 0 0) (getlow ht)
    rw [block_next, block_next] at h
    exact ha.seq0 (h.seq0 hq)
  induction e with
  | var => intro R t ht hB; exact copy_run ht hB
  | const n => intro R t _ hB; exact const_run hB
  | add a b iha ihb =>
    intro R t ht hB
    have h1 := a.val_le w (R 0); have h2 := b.val_le w (R 0)
    simp only [big] at hB
    exact two a b _ _ R t ht (iha R t ht (by omega))
      (fun R' h => by have := ihb R' (t+1) (by omega) (by rw [h]; omega); rwa [h] at this) (add_run (by omega))
  | sub a b iha ihb =>
    intro R t ht hB
    simp only [big] at hB
    exact two a b _ _ R t ht (iha R t ht (by omega))
      (fun R' h => by have := ihb R' (t+1) (by omega) (by rw [h]; omega); rwa [h] at this) sub_run
  | mul a b iha ihb =>
    intro R t ht hB
    have h1 := a.val_le w (R 0); have h2 := b.val_le w (R 0)
    simp only [big] at hB
    have h3 : (a.big w (R 0)+1)*(b.big w (R 0)+1) =
      a.big w (R 0)*b.big w (R 0)+a.big w (R 0)+b.big w (R 0)+1 := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    have h4 : a.val w (R 0)*b.val w (R 0) ≤ a.big w (R 0)*b.big w (R 0) := Nat.mul_le_mul h1 h2
    exact two a b _ _ R t ht (iha R t ht (by omega))
      (fun R' h => by have := ihb R' (t+1) (by omega) (by rw [h]; omega); rwa [h] at this)
      (mul_run (by omega) (by omega))
  | div a b iha ihb =>
    intro R t ht hB
    have h1 := a.val_le w (R 0); have h2 := b.val_le w (R 0)
    simp only [big] at hB
    exact two a b _ _ R t ht (iha R t ht (by omega))
      (fun R' h => by have := ihb R' (t+1) (by omega) (by rw [h]; omega); rwa [h] at this)
      (div_run (by omega) (by omega))
  | ite c a b ihc iha ihb =>
    intro R t ht hB
    simp only [big] at hB
    refine (ihc R t ht (by omega)).seq0 ?_
    simp only [val]
    by_cases h : c.val w (R 0) = 0
    · rw [if_neg (by simpa using h), h]
      exact Run.ifz0 get0 (ihb R t ht (by omega))
    · rw [if_pos h]
      exact Run.ifz1 (by rw [get0]; exact h) ((clear0 _ _ _ _ _).seq0 (iha R t ht (by omega)))
  | bit a iha =>
    intro R t ht hB
    simp only [big] at hB
    refine (iha R t ht (by omega)).seq0 ?_
    simp only [val]
    by_cases h : w.getD (a.val w (R 0)) false = true
    · rw [if_pos h]; exact Run.bit1 (by rw [get0]; exact h) ((clear0 _ _ _ _ _).seq0 (inc0 (by omega)))
    · rw [if_neg h]; exact Run.bit0 (by rw [get0]; simpa using h) (clear0 _ _ _ _ _)
  | ones a iha =>
    intro R t ht hB
    have h1 := a.val_le w (R 0)
    simp only [big] at hB
    exact (iha R t ht (by omega)).seq0 (ones_run (by omega) (by omega))
  | len => intro R t _ hB; exact len_run hB

/-- all numbers stay polynomial -/
theorem E.big_poly (k : Nat) : ∀ e : E, ∃ c, ∀ (w : List Bool) (v : Nat), v ≤ (w.length+2)^k →
    e.big w v ≤ (w.length+2)^c := by
  have up : ∀ (n a b : Nat), a ≤ b → (n+2)^a ≤ (n+2)^b := fun n a b h => Nat.pow_le_pow_right (by omega) h
  have pos : ∀ n a : Nat, 0 < (n+2)^a := fun n a => Nat.pow_pos (by omega)
  have dbl : ∀ n a : Nat, 2*(n+2)^a ≤ (n+2)^(a+1) := fun n a => by
    rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have sum2 : ∀ n a b x y : Nat, x ≤ (n+2)^a → y ≤ (n+2)^b → x+y ≤ (n+2)^(a+b+1) := by
    intro n a b x y hx hy
    have h1 := up n a (a+b) (by omega); have h2 := up n b (a+b) (by omega); have h3 := dbl n (a+b)
    omega
  have one : ∀ n a x : Nat, x ≤ (n+2)^a → x+1 ≤ (n+2)^(a+1) := by
    intro n a x hx; have := pos n a; have := dbl n a; omega
  intro e
  induction e with
  | var => exact ⟨k,fun w v h => h⟩
  | const n =>
    refine ⟨n,fun w v _ => ?_⟩
    have h1 : n < 2^n := Nat.lt_two_pow_self
    have h2 : 2^n ≤ (w.length+2)^n := Nat.pow_le_pow_left (by omega) n
    simp only [big]; omega
  | add a b iha ihb =>
    obtain ⟨c,hc⟩ := iha; obtain ⟨d,hd⟩ := ihb
    exact ⟨c+d+1,fun w v h => sum2 _ _ _ _ _ (hc w v h) (hd w v h)⟩
  | sub a b iha ihb =>
    obtain ⟨c,hc⟩ := iha; obtain ⟨d,hd⟩ := ihb
    exact ⟨c+d+1,fun w v h => sum2 _ _ _ _ _ (hc w v h) (hd w v h)⟩
  | div a b iha ihb =>
    obtain ⟨c,hc⟩ := iha; obtain ⟨d,hd⟩ := ihb
    exact ⟨c+d+1,fun w v h => sum2 _ _ _ _ _ (hc w v h) (hd w v h)⟩
  | mul a b iha ihb =>
    obtain ⟨c,hc⟩ := iha; obtain ⟨d,hd⟩ := ihb
    refine ⟨(c+1)+(d+1),fun w v h => ?_⟩
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (one _ _ _ (hc w v h)) (one _ _ _ (hd w v h))
  | ite x a b ihx iha ihb =>
    obtain ⟨c,hc⟩ := iha; obtain ⟨d,hd⟩ := ihb; obtain ⟨m,hm⟩ := ihx
    exact ⟨(m+c+1)+d+1,fun w v h => sum2 _ _ _ _ _ (sum2 _ _ _ _ _ (hm w v h) (hc w v h)) (hd w v h)⟩
  | bit a iha =>
    obtain ⟨c,hc⟩ := iha
    exact ⟨c+1,fun w v h => one _ _ _ (hc w v h)⟩
  | ones a iha =>
    obtain ⟨c,hc⟩ := iha
    refine ⟨c+1+1,fun w v h => ?_⟩
    have h1 := sum2 w.length c 1 _ (w.length+1) (hc w v h) (by rw [Nat.pow_one]; omega)
    simp only [big]
    exact Nat.le_trans h1 (up _ _ _ (by omega))
  | len => exact ⟨1,fun w v _ => by simp only [big]; rw [Nat.pow_one]; omega⟩

/-! ### Writing the output -/

/-- one block of output: `len` bits, bit number `v` is `cell ≠ 0` -/
structure Piece where
  len : E
  cell : E
def Piece.out (q : Piece) (w : List Bool) : List Bool :=
  (List.range (q.len.val w 0)).map fun v => decide (q.cell.val w v ≠ 0)

def Piece.prog (q : Piece) : Prog :=
  .seq (q.len.prog 1) (.seq
    (.loop 1 (.seq (q.cell.prog 2) (.seq (.ifz 2 (.emit false) (.seq (clear 2) (.emit true))) (.seq (.dec 1) (.inc 0)))))
    (clear 0))

/-- registers 0 and 1 only -/
def two (a b : Nat) : Regs := block (fun _ => 0) 0 a b 0 0 0
theorem two_one (a b : Nat) : two a b = block (two a 0) 1 b 0 0 0 0 := by
  funext i; unfold two block; (repeat' split) <;> first | rfl | omega
theorem two_two (a b : Nat) : two a b = block (two a b) 2 0 0 0 0 0 := by
  funext i; unfold two block; (repeat' split) <;> first | rfl | omega
theorem two_zero : two 0 0 = fun _ => 0 := by
  funext i; unfold two block; (repeat' split) <;> rfl

theorem Piece.run {w B} (q : Piece) (h1 : q.len.big w 0 ≤ B)
    (h2 : ∀ v, v < q.len.val w 0 → q.cell.big w v ≤ B) :
    Run w B q.prog (two 0 0) (two 0 0) (q.out w) := by
  have hn := q.len.val_le w 0
  have a1 := q.len.run (w := w) (B := B) (two 0 0) 1 (by omega) h1
  rw [← two_one, ← two_one] at a1
  generalize hN : q.len.val w 0 = n at *
  have z : two 0 0 0 = 0 := rfl
  rw [z, hN] at a1
  have a2 := loop_run (w := w) (B := B) (r := 1)
    (p := .seq (q.cell.prog 2) (.seq (.ifz 2 (.emit false) (.seq (clear 2) (.emit true))) (.seq (.dec 1) (.inc 0))))
    (fun i => two i (n-i)) (fun i => [decide (q.cell.val w i ≠ 0)]) n (Nat.sub_self n) n (Nat.le_refl n)
    (fun i hi => ⟨by change n-i ≠ 0; omega,by
      have b1 := q.cell.run (w := w) (B := B) (two i (n-i)) 2 (by omega) (h2 i hi)
      rw [← two_two] at b1
      have z : two i (n-i) 0 = i := rfl
      rw [z] at b1
      have b3 : Run w B (.seq (.dec 1) (.inc 0)) (two i (n-i)) (two (i+1) (n-(i+1))) [] :=
        (dec1 (t := 0)).seq0 (inc0 (t := 0) (by omega))
      by_cases h : q.cell.val w i = 0
      · rw [h, ← two_two] at b1
        rw [h, show ([decide ((0:Nat) ≠ 0)] : List Bool) = []++([false]++[]) from rfl]
        exact b1.seq ((Run.ifz0 rfl Run.emit).seq b3)
      · rw [decide_eq_true h, show ([true] : List Bool) = []++(([]++[true])++[]) from rfl]
        refine b1.seq (Run.seq (S := two i (n-i)) (Run.ifz1 (by rw [get0]; exact h) (Run.seq ?_ Run.emit)) b3)
        have := clear0 (w := w) (B := B) (R := two i (n-i)) (t := 2) (q.cell.val w i) 0 0 0 0
        rwa [← two_two] at this⟩)
  simp only [Nat.sub_self, Nat.sub_zero] at a2
  have a3 := clear0 (w := w) (B := B) (R := fun _ => 0) (t := 0) n 0 0 0 0
  have := a1.seq (a2.seq a3)
  rw [show q.out w = []++((List.range' 0 n).flatMap (fun i => [decide (q.cell.val w i ≠ 0)])++[]) by
    rw [out, hN, List.range_eq_range', List.append_nil, List.nil_append, List.map_eq_flatMap]] 
  exact this

/-- **A function given by finitely many pieces is computable in logarithmic space.** -/
theorem logspace_pieces (l : List Piece) : LogSpace fun w => l.flatMap fun q => q.out w := by
  suffices h : ∃ (p : Prog) (c : Nat), ∀ w B, (w.length+2)^c ≤ B →
      Run w B p (two 0 0) (two 0 0) (l.flatMap fun q => q.out w) by
    obtain ⟨p,c,h⟩ := h
    exact ⟨p,c,fun w => ⟨_,by have := h w _ (Nat.le_refl _); rwa [two_zero] at this⟩⟩
  induction l with
  | nil => exact ⟨.skip,0,fun w B _ => Run.skip⟩
  | cons q l ih =>
    obtain ⟨p,c,h⟩ := ih
    obtain ⟨a,ha⟩ := q.len.big_poly 0
    obtain ⟨b,hb⟩ := q.cell.big_poly a
    refine ⟨.seq q.prog p,a+b+c,fun w B hB => ?_⟩
    have up : ∀ i, i ≤ a+b+c → (w.length+2)^i ≤ B := fun i hi =>
      Nat.le_trans (Nat.pow_le_pow_right (by omega) hi) hB
    have h0 := ha w 0 (by omega)
    rw [List.flatMap_cons]
    refine (q.run (Nat.le_trans h0 (up a (by omega))) fun v hv => ?_).seq (h w B (up c (by omega)))
    have := q.len.val_le w 0
    exact Nat.le_trans (hb w v (by omega)) (up b (by omega))

end LogSpaceModel
