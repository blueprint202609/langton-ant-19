import Lean
namespace R5ChargeBridgeSupport
abbrev V := Nat × Nat × Nat
abbrev Ray := Nat × Nat × Bool -- u modulo 4, y modulo 2, sign (true positive)
def add (a b : V) : V :=
  ((a.1+b.1)%4,(a.2.1+b.2.1)%4,(a.2.2+b.2.2)%4)
def neg (a : V) : V := ((4-a.1)%4,(4-a.2.1)%4,(4-a.2.2)%4)
def weight (u r : Nat) : V :=
  if u=0 then (if r=0 then (3,1,1) else (1,0,0))
  else if u=1 then (if r=0 then (0,1,0) else (0,0,1))
  else if u=2 then (if r=0 then (3,3,3) else (1,2,2))
  else (if r=0 then (0,3,2) else (0,2,3))
def signed (p : Ray) : V :=
  if p.2.2 then weight p.1 p.2.1 else neg (weight p.1 p.2.1)
def rays : List Ray :=
  (List.range 4).foldl (fun l u =>
    l ++ [(u,0,false),(u,0,true),(u,1,false),(u,1,true)]) []
def two (t : V) : Bool :=
  rays.any (fun a => rays.any (fun b => decide (add (signed a) (signed b)=t)))
theorem no_two_N02 : two (2,2,0)=false := by decide
theorem no_two_E02 : two (2,0,2)=false := by decide
theorem yes_two_12 : two (0,2,2)=true := by decide
def pattern : Bool :=
  rays.all (fun a => rays.all (fun b =>
    if add (signed a) (signed b)=(0,2,2) then
      decide (a.2.1=b.2.1 ∧ (a.1+2)%4=b.1 ∧ a.2.2≠b.2.2)
    else true))
theorem only_transfer : pattern=true := by decide
def parity (a : V) := (a.1+a.2.1+a.2.2)%2
theorem parity_add (a b : V) : parity (add a b)=(parity a+parity b)%2 := by
  simp [parity,add]
  omega
theorem odd_weights : rays.all (fun a => decide (parity (signed a)=1))=true := by decide
def total : List Ray → V
 | [] => (0,0,0)
 | a::as => add (signed a) (total as)
theorem parity_total (L : List Ray) (h : ∀ a, a∈L → a∈rays) :
    parity (total L)=L.length%2 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have h0 := List.all_eq_true.mp odd_weights a ha
    have wa : parity (signed a)=1 := of_decide_eq_true h0
    have ht : ∀ z, z∈as → z∈rays := by intro z hz; exact h z (by simp [hz])
    simp [total,parity_add,wa,ih ht]
    omega
-- The short-support obstruction is exhaustive over all periodic signed weights.
def noShort (t : V) : Bool :=
  decide (t≠(0,0,0)) && (!rays.any (fun a => decide (signed a=t))) &&
    !two t &&
    (!rays.any (fun a => rays.any (fun b => rays.any
       (fun c => decide (add (signed a) (add (signed b) (signed c))=t)))))
theorem no_short_N02 : noShort (2,2,0)=true := by decide
theorem no_short_E02 : noShort (2,0,2)=true := by decide
#print axioms no_two_N02
#print axioms no_two_E02
#print axioms yes_two_12
#print axioms only_transfer
#print axioms parity_total
#print axioms no_short_N02
#print axioms no_short_E02
end R5ChargeBridgeSupport
