import FoldCore
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

inductive Rows : Nat → Type
  | leaf : Nat → Rows 0
  | branch : Rows n → Rows n → Rows (n+1)
deriving DecidableEq

def Rows.get : Rows n → Nat → Nat
  | .leaf v, _ => v
  | .branch l r, i => if i % 2 = 0 then l.get (i/2) else r.get (i/2)

def Rows.modify : Rows n → Nat → (Nat → Nat) → Rows n
  | .leaf v, _, f => .leaf (f v)
  | .branch l r, i, f => if i % 2 = 0 then .branch (l.modify (i/2) f) r else .branch l (r.modify (i/2) f)

theorem Rows.get_modify (t : Rows n) (f : Nat → Nat) (i j : Nat)
    (hi : i < 2^n) (hj : j < 2^n) :
    (t.modify i f).get j = if i = j then f (t.get j) else t.get j := by
  induction t generalizing i j with
  | leaf v =>
    have h : i = j := by simp at hi hj; omega
    simp [Rows.modify, Rows.get, h]
  | @branch n l r ihl ihr =>
    rw [Nat.pow_succ] at hi hj
    have hi' : i/2 < 2^n := by omega
    have hj' : j/2 < 2^n := by omega
    by_cases h1 : i%2=0 <;> by_cases h2 : j%2=0
    · have h : (i/2 = j/2) ↔ i=j := by omega
      simp [Rows.modify, Rows.get, h1,h2,ihl _ _ hi' hj', h]
    · have h : i≠j := by omega
      simp [Rows.modify, Rows.get,h1,h2,h]
    · have h : i≠j := by omega
      simp [Rows.modify, Rows.get,h1,h2,h]
    · have h : (i/2 = j/2) ↔ i=j := by omega
      simp [Rows.modify, Rows.get, h1,h2,ihr _ _ hi' hj', h]

def Rows.empty : (n : Nat) → Rows n
  | 0 => .leaf 0
  | n+1 => .branch (empty n) (empty n)

theorem Rows.empty_get (n i : Nat) : (Rows.empty n).get i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [Rows.empty, Rows.get, ih]

def insideR (x y : Int) : Prop := -256 ≤ x ∧ x < 256 ∧ -384 ≤ y ∧ y < 128
instance (x y : Int) : Decidable (insideR x y) := by unfold insideR; infer_instance

def ix (x : Int) : Nat := (x+256).toNat
def iy (y : Int) : Nat := (y+384).toNat
def rowGrid (m : Rows 9) : Grid := fun x y =>
  decide (insideR x y) && (m.get (iy y)).testBit (ix x)

theorem ix_injective {x x' : Int} (h : insideR x y) (h' : insideR x' y') : ix x = ix x' ↔ x = x' := by
  constructor <;> intro he
  · unfold ix at he; unfold insideR at h h'; omega
  · subst x'; rfl

theorem iy_injective {y y' : Int} (h : insideR x y) (h' : insideR x' y') : iy y = iy y' ↔ y = y' := by
  constructor <;> intro he
  · unfold iy at he; unfold insideR at h h'; omega
  · subst y'; rfl

def toggleR (m : Rows 9) (x y : Int) : Rows 9 :=
  m.modify (iy y) (fun v => v ^^^ (1 <<< ix x))

theorem toggleR_ok (m : Rows 9) (x y : Int) (h : insideR x y) :
    rowGrid (toggleR m x y) = flip (rowGrid m) x y := by
  funext a b
  by_cases h' : insideR a b
  · have hi : iy y < 2^9 := by unfold iy; unfold insideR at h; omega
    have hj : iy b < 2^9 := by unfold iy; unfold insideR at h'; omega
    simp only [rowGrid, toggleR, h', decide_true, Bool.true_and, flip, Rows.get_modify _ _ _ _ hi hj]
    by_cases hy : b=y
    · subst b
      rw [if_pos rfl, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hx : a=x
      · subst a; simp
      · have hn : ix x ≠ ix a := by intro he; exact hx ((ix_injective h h').mp he).symm
        simp [hx, hn, Ne.symm hn, Nat.testBit_two_pow]
    · have hne : iy y ≠ iy b := by intro he; exact hy ((iy_injective h h').mp he).symm
      simp [hne,hy]
  · have hn : ¬ (a=x ∧ b=y) := by rintro ⟨rfl,rfl⟩; exact h' h
    simp [rowGrid, h', flip, hn]


def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) (fun a => k (a+1))
theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by cases n <;> rfl

def Rows.modifyC {α : Type} : Rows n → Nat → (Nat → Nat) → (Rows n → α) → α
  | .leaf v, _, f, k => forceNat (f v) (fun v' => k (.leaf v'))
  | .branch l r, i, f, k => if i%2=0 then l.modifyC (i/2) f (fun l' => k (.branch l' r))
    else r.modifyC (i/2) f (fun r' => k (.branch l r'))
theorem Rows.modifyC_eq {α : Type} (t : Rows n) (i : Nat) (f : Nat → Nat) (k : Rows n → α) :
    t.modifyC i f k = k (t.modify i f) := by
  induction t generalizing i with
  | leaf v => simp [Rows.modifyC,Rows.modify,forceNat_eq]
  | branch l r ihl ihr =>
    by_cases h : i%2=0 <;> simp [Rows.modifyC,Rows.modify,h,ihl,ihr]

def forceInt {α : Type} (i : Int) (k : Int → α) : α :=
  match i with
  | .ofNat n => forceNat n (fun n' => k (.ofNat n'))
  | .negSucc n => forceNat n (fun n' => k (.negSucc n'))
theorem forceInt_eq {α : Type} (i : Int) (k : Int → α) : forceInt i k = k i := by cases i <;> simp [forceInt,forceNat_eq]
def forcePose {α : Type} (p : Pose) (k : Pose → α) : α :=
  forceInt p.x (fun x => forceInt p.y (fun y => forceInt p.dx (fun dx => forceInt p.dy (fun dy => k ⟨x,y,dx,dy⟩))))
theorem forcePose_eq {α : Type} (p : Pose) (k : Pose → α) : forcePose p k = k p := by cases p; simp [forcePose,forceInt_eq]

structure StateR where
  m : Rows 9
  p : Pose
deriving DecidableEq

def StateR.toState (s : StateR) : State := ⟨rowGrid s.m,s.p⟩

def stepR (s : StateR) (expected : Bool) : Option StateR :=
  if h : insideR s.p.x s.p.y then
    if rowGrid s.m s.p.x s.p.y = expected then
      s.m.modifyC (iy s.p.y) (fun v => v ^^^ (1 <<< ix s.p.x)) (fun m => forcePose (mv s.p expected) (fun p => some ⟨m,p⟩))
    else none
  else none

theorem stepR_ok {s t : StateR} {w : Bool} (h : stepR s w = some t) :
    sees s.toState = w ∧ step s.toState = t.toState := by
  unfold stepR at h
  split at h
  · rename_i hi
    split at h
    · rename_i hw
      rw [Rows.modifyC_eq, forcePose_eq] at h
      change some (⟨toggleR s.m s.p.x s.p.y, mv s.p w⟩ : StateR) = some t at h
      cases h
      refine ⟨hw,?_⟩
      simp [StateR.toState, step, sees, hw, toggleR_ok _ _ _ hi]
    · contradiction
  · contradiction

def walkR : List Bool → StateR → Option StateR
  | [], s => some s
  | b::bs, s => (stepR s b).bind (walkR bs)

theorem walkR_ok (w : List Bool) {s t : StateR} (h : walkR w s = some t) :
    Reads w s.toState.grid s.toState.pose ∧ run w.length s.toState = t.toState := by
  induction w generalizing s with
  | nil => simp [walkR] at h; subst t; simp [Reads,run]
  | cons b bs ih =>
    simp only [walkR, Option.bind_eq_some_iff] at h
    obtain ⟨u, hs, hu⟩ := h
    obtain ⟨hs1, hs2⟩ := stepR_ok hs
    obtain ⟨hr, he⟩ := ih hu
    constructor
    · simp only [Reads]
      refine ⟨hs1,?_⟩
      have hh : u.toState = ⟨flip s.toState.grid s.toState.pose.x s.toState.pose.y, mv s.toState.pose b⟩ := by
        rw [← hs2]; simp only [step, hs1]
      rwa [hh] at hr
    · simp only [List.length_cons, run, hs2]; exact he
#print axioms walkR_ok
end LangtonAnt
