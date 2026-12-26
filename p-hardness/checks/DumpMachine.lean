import Eval
/-! Writes the rule table of the machine of `Eval`, for `check_machine.py`. -/
open Turing Turing.Eval
deriving instance Repr for Sym
deriving instance Repr for Mode
deriving instance Repr for St
deriving instance Repr for Dir
def nm {α} [Repr α] (a : α) : String := (((repr a).pretty 1000).replace "Turing.Eval." "").replace "Turing." ""
#eval do
  for q in M.states do
    for s in M.letters do
      match rule q s with
      | none => pure ()
      | some (q',s',d) => IO.println s!"{nm q}|{nm s}|{nm q'}|{nm s'}|{nm d}"
