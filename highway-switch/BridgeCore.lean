import Langton19

namespace ConvergenceBridge
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pose (s : State) : Int × Int × Int × Int := (s.x,s.y,s.dx,s.dy)

def SameOn (P : Int → Int → Prop) (s t : State) : Prop :=
  s.x = t.x ∧ s.y = t.y ∧ s.dx = t.dx ∧ s.dy = t.dy ∧
    ∀ a c, P a c → s.black a c = t.black a c

def ReadsIn (P : Int → Int → Prop) (w : List Bool) (s : State) : Prop :=
  ∀ e ∈ evS w s, P e.1 e.2.1

def readTurn (s : State) (n : Nat) : Bool :=
  (run n s).black (run n s).x (run n s).y

def EventuallyPeriodic (s : State) : Prop :=
  ∃ P : Nat, 0 < P ∧ ∃ N : Nat, ∀ t, N ≤ t → readTurn s (t+P) = readTurn s t

def Highway (s : State) : Prop :=
  ∃ N : Nat, ∀ t, N ≤ t → readTurn s (t+104) = readTurn s t

theorem same_read {P s t} (h : SameOn P s t) (hp : P s.x s.y) :
    s.black s.x s.y = t.black t.x t.y := by
  rw [← h.1, ← h.2.1]
  exact h.2.2.2.2 _ _ hp

theorem same_step {P s t} (h : SameOn P s t) (hp : P s.x s.y) :
    SameOn P (step s) (step t) := by
  have hb := same_read h hp
  rcases h with ⟨hx,hy,hdx,hdy,hcol⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [step]; rw [hb,hx,hdy]
  · simp only [step]; rw [hb,hy,hdx]
  · simp only [step, hb, hdy]
  · simp only [step, hb, hdx]
  · intro a c ha
    rw [step_black,step_black,hx,hy,hcol a c ha]

theorem foll_same (P : Int → Int → Prop) (w : List Bool) :
    ∀ s t, foll w s → SameOn P s t → ReadsIn P w s →
      foll w t ∧ SameOn P (run w.length s) (run w.length t) := by
  induction w with
  | nil => intro s t _ h _; exact ⟨True.intro,h⟩
  | cons b w ih =>
    intro s t hf hs he
    have hb := hf.1
    rw [ReadsIn, evS_cons b w s hb] at he
    have hp : P s.x s.y := he (s.x,s.y,b) (by simp)
    have hstep := same_step hs hp
    have htail : ReadsIn P w (step s) := by
      intro e hm
      exact he e (List.mem_cons_of_mem _ hm)
    have h := ih _ _ hf.2 hstep htail
    exact ⟨⟨(same_read hs hp).symm.trans hb,h.1⟩,h.2⟩

theorem same_time (P : Int → Int → Prop) (s t : State)
    (hs : SameOn P s t) (h : ∀ n, P (run n s).x (run n s).y) :
    ∀ n, SameOn P (run n s) (run n t) := by
  intro n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [run_add n 1 s, run_add n 1 t]
    exact same_step ih (h n)

theorem same_turns (P : Int → Int → Prop) (s t : State)
    (hs : SameOn P s t) (h : ∀ n, P (run n s).x (run n s).y) :
    ∀ n, readTurn s n = readTurn t n := by
  intro n
  exact same_read (same_time P s t hs h n) (h n)

theorem readTurn_add (s : State) (n k : Nat) :
    readTurn s (n+k) = readTurn (run n s) k := by
  simp [readTurn,run_add]

theorem highway_prefix {s : State} {n : Nat}
    (h : Highway (run n s)) : Highway s := by
  obtain ⟨N,h⟩ := h
  refine ⟨n+N,fun t ht => ?_⟩
  calc
    readTurn s (t+104) = readTurn s (n+((t-n)+104)) := by congr 1; omega
    _ = readTurn (run n s) ((t-n)+104) := readTurn_add _ _ _
    _ = readTurn (run n s) (t-n) := h (t-n) (by omega)
    _ = readTurn s (n+(t-n)) := (readTurn_add _ _ _).symm
    _ = readTurn s t := by congr 1; omega

theorem nonperiodic_prefix {s : State} {n : Nat}
    (h : ¬ EventuallyPeriodic (run n s)) : ¬ EventuallyPeriodic s := by
  intro hh
  obtain ⟨P,hP,N,hN⟩ := hh
  apply h
  refine ⟨P,hP,N,fun t ht => ?_⟩
  rw [← readTurn_add, ← readTurn_add, ← Nat.add_assoc]
  exact hN (n+t) (by omega)

theorem no_highway_of_nonperiodic {s : State} (h : ¬ EventuallyPeriodic s) : ¬ Highway s := by
  rintro ⟨N,hN⟩
  exact h ⟨104,by decide,N,hN⟩

theorem original_nonperiodic : ¬ EventuallyPeriodic start := by
  rintro ⟨P,hP,N,hN⟩
  exact never_periodic P hP ⟨N,hN⟩

theorem original_suffix_nonperiodic (n : Nat) : ¬ EventuallyPeriodic (run n start) := by
  intro h
  obtain ⟨P,hP,N,hN⟩ := h
  apply original_nonperiodic
  refine ⟨P,hP,n+N,fun t ht => ?_⟩
  calc
    readTurn start (t+P) = readTurn start (n+((t-n)+P)) := by congr 1; omega
    _ = readTurn (run n start) ((t-n)+P) := readTurn_add _ _ _
    _ = readTurn (run n start) (t-n) := hN (t-n) (by omega)
    _ = readTurn start (n+(t-n)) := (readTurn_add _ _ _).symm
    _ = readTurn start t := by congr 1; omega

/-- Conditional composition with a finite circuit prefix, without claiming a circuit engine. -/
theorem convergence_switch (s yes no : State) (b : Bool) (n : Nat)
    (hr : run n s = if b then yes else no)
    (hy : Highway yes) (hn : ¬ EventuallyPeriodic no) : Highway s ↔ b = true := by
  cases b with
  | false =>
    simp at hr
    have hnp : ¬ EventuallyPeriodic s := nonperiodic_prefix (by rw [hr]; exact hn)
    simp [no_highway_of_nonperiodic hnp]
  | true =>
    simp at hr
    constructor
    · intro _; rfl
    · intro _; exact highway_prefix (by rw [hr]; exact hy)

/-- A boolean verifier; its soundness proof uses only Lean's ordinary kernel. -/
def followB : List Bool → State → Bool
  | [], _ => true
  | b::w,s => (s.black s.x s.y == b) && followB w (step s)

theorem followB_sound (w : List Bool) : ∀ s, followB w s = true → foll w s := by
  induction w with
  | nil => intro s _; trivial
  | cons b w ih =>
    intro s h
    simp only [followB,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨h.1,ih _ h.2⟩

theorem foll_split (u v : List Bool) : ∀ s, foll (u++v) s →
    foll u s ∧ foll v (run u.length s) := by
  induction u with
  | nil => intro s h; exact ⟨True.intro,h⟩
  | cons b u ih =>
    intro s h
    have h' := ih _ h.2
    exact ⟨⟨h.1,h'.1⟩,h'.2⟩

theorem foll_read_mem (w : List Bool) : ∀ s, foll w s → ∀ i, i < w.length →
    ((run i s).x,(run i s).y,readTurn s i) ∈ evS w s := by
  induction w with
  | nil => intro s h i hi; simp at hi
  | cons b w ih =>
    intro s h i hi
    rw [evS_cons b w s h.1]
    cases i with
    | zero => simp [readTurn,run,h.1]
    | succ i =>
      exact List.mem_cons_of_mem _ (ih _ h.2 i (by simpa using hi))

end ConvergenceBridge
