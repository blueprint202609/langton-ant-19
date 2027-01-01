import Lean
namespace R5InverseHistory
-- Six possible partial actions on a binary cell: zero, identity, and
-- the four matrix units (a unique allowed input and a unique output).
inductive CellAction where
| zero
| id
| unit (a b : Bool)
deriving DecidableEq
def run : CellAction → Bool → Option Bool
| .zero, _ => none
| .id, x => some x
| .unit a b, x => if x=a then some b else none
def mul : CellAction → CellAction → CellAction
| .zero, _ => .zero
| _, .zero => .zero
| .id, q => q
| p, .id => p
| .unit a b, .unit c d => if b=c then .unit a d else .zero
def compose (p q : Bool → Option Bool) (x : Bool) : Option Bool :=
  (p x).bind q
theorem mul_run (p q : CellAction) (x : Bool) :
  run (mul p q) x = compose (run p) (run q) x := by
  cases p <;> cases q <;> cases x <;>
    first | decide | (rename_i a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide) | (rename_i a b; cases a <;> cases b <;> decide)
theorem assoc (p q r : CellAction) :
  mul (mul p q) r = mul p (mul q r) := by
  cases p <;> cases q <;> cases r <;>
    first | decide | (rename_i a b c d e f; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide) | (rename_i a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide) | (rename_i a b; cases a <;> cases b <;> decide)
def read (x : Bool) : CellAction := .unit x (!x)
def history : List Bool → CellAction
| [] => .id
| x::xs => mul (read x) (history xs)
theorem history_append (a b : List Bool) :
  history (a++b) = mul (history a) (history b) := by
  induction a with
  | nil => change history b = mul .id (history b); cases history b <;> rfl
  | cons x xs ih => simp [history,ih,assoc]
theorem quotient_future {a b : List Bool} (h : history a=history b) (c : List Bool) (x : Bool) :
  run (history (a++c)) x = run (history (b++c)) x := by
  rw [history_append,history_append,h]
def representative : CellAction → List Bool
| .zero => [false,false]
| .id => []
| .unit a b => if a=b then [a,!a] else [a]
theorem representative_correct (p : CellAction) :
  history (representative p) = p := by
  cases p with
  | zero => decide
  | id => rfl
  | unit a b => cases a <;> cases b <;> decide

def inv : CellAction → CellAction
| .zero => .zero
| .id => .id
| .unit a b => .unit b a
theorem inv_involutive (p : CellAction) : inv (inv p) = p := by cases p <;> rfl
theorem inv_mul (p q : CellAction) : inv (mul p q) = mul (inv q) (inv p) := by
  cases p <;> cases q <;>
    first | decide | (rename_i a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide) | (rename_i a b; cases a <;> cases b <;> decide)
theorem inv_read (b : Bool) : inv (read b) = read (!b) := by cases b <;> decide
def revcomp (s : List Bool) : List Bool := s.reverse.map Bool.not
theorem reverse_history (s : List Bool) : history (revcomp s) = inv (history s) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [revcomp,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    rw [history_append]
    change mul (history (revcomp s)) (history [!b]) = inv (history (b::s))
    rw [ih]
    cases b <;> simp only [history,inv_mul,inv_read] <;> rfl

def rho (u : Int) (r : Bool) : Int × Bool := (-u-1,r)
theorem rho_involutive (u : Int) (r : Bool) : rho (rho u r).1 (rho u r).2 = (u,r) := by
  unfold rho
  congr 1 <;> omega
theorem reversed_port_phase (u : Int) (h : u % 2 = 0) : (-u) % 4 = u % 4 := by omega
def V : List Bool := [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false]
theorem V_reverse_rotation : revcomp V = V.drop 18 ++ V.take 18 := by decide
#print axioms inv_mul
#print axioms reverse_history
#print axioms rho_involutive
#print axioms reversed_port_phase
#print axioms V_reverse_rotation
end R5InverseHistory
