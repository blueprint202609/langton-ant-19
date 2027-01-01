import Lean
namespace R5PhaseShiftedInverse
def J (w : List Bool) : List Bool := w.reverse.map Bool.not
theorem J_append (u v : List Bool) : J (u++v) = J v ++ J u := by simp [J,List.reverse_append,List.map_append]
theorem J_inv (w : List Bool) : J (J w) = w := by
 induction w with
 | nil => rfl
 | cons b w ih =>
   have h : J (b::w) = J w ++ [!b] := by simp [J]
   rw [h,J_append,ih]
   cases b <;> rfl
def A : List Bool := [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true]
def B : List Bool := [true,false,true,false,false,false,false,true,true,true,true,false,true,false]
def V := A++B
theorem A_JB : A ++ J B = V := by decide
theorem JA_B : J A ++ B = V := by decide
theorem JV : J V = B++A := by decide
def I (w : List Bool) : List Bool := A ++ J w ++ B
theorem I_square (w : List Bool) : I (I w) = V ++ w ++ V := by
  calc
    I (I w) = (A ++ J B) ++ w ++ (J A ++ B) := by
      simp only [I,J_append,J_inv,List.append_assoc]
    _ = V ++ w ++ V := by rw [A_JB,JA_B]
theorem I_spaced (u v : List Bool) : I (u++V++v) = I v ++ I u := by
 unfold I
 rw [J_append,J_append,JV]
 simp [List.append_assoc]
theorem I_unspaced (u v : List Bool) : I (u++v) = A ++ J v ++ J u ++ B := by
 simp [I,J_append,List.append_assoc]
theorem I_length (u v : List Bool) :
  (I v ++ I u).length = (I (u++v)).length + 32 := by
 simp [I,J,A,B] <;> omega
#print axioms I_square
#print axioms I_spaced
#print axioms I_unspaced
#print axioms I_length
end R5PhaseShiftedInverse
