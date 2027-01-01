import Lean
namespace R5CellHistoryMonoid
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
#print axioms mul_run
#print axioms assoc
#print axioms history_append
#print axioms quotient_future
#print axioms representative_correct
end R5CellHistoryMonoid
