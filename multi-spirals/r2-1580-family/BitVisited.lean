import PackedRows
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

def stepBV (V:Nat) (s:StateB) (c:Bool) : Option StateB :=
  if bitGrid V s.p.x s.p.y then stepB s c else none
def walkBV (V:Nat) : List Bool → StateB → Option StateB
 | [],s=>some s
 | c::w,s=>(stepBV V s c).bind (walkBV V w)

theorem stepBV_ok {V:Nat} {s t:StateB} {c:Bool} (h:stepBV V s c=some t) :
  bitGrid V s.p.x s.p.y=true ∧ sees s.toState=c ∧ step s.toState=t.toState := by
  unfold stepBV at h
  split at h
  · rename_i hv
    have H:=stepB_ok h
    exact ⟨hv,H⟩
  · contradiction

theorem walkBV_ok (V:Nat) (w:List Bool) {s t:StateB} (h:walkBV V w s=some t) :
  Reads w s.toState.grid s.toState.pose ∧ run w.length s.toState=t.toState ∧
  (∀ z∈cells w s.p, bitGrid V z.1 z.2=true) := by
  induction w generalizing s with
  | nil => simp [walkBV] at h; subst t; simp [Reads,run,cells]
  | cons c w ih =>
    simp only [walkBV,Option.bind_eq_some_iff] at h
    obtain ⟨u,hs,hu⟩:=h
    obtain ⟨hv,h1,h2⟩:=stepBV_ok hs
    obtain ⟨hr,he,hc⟩:=ih hu
    have hh:u.toState=⟨flip s.toState.grid s.toState.pose.x s.toState.pose.y,mv s.toState.pose c⟩:=by
      rw [←h2]; simp only [step,h1]
    refine ⟨⟨h1,?_⟩,?_,?_⟩
    · rwa [hh] at hr
    · simp only [List.length_cons,run,h2];exact he
    · have hp:u.p=mv s.p c := congrArg State.pose hh
      intro z hz
      simp only [cells,List.mem_cons] at hz
      rcases hz with h|h
      · subst z; exact hv
      · rw [hp] at hc; exact hc _ h

theorem walkBV_append (V:Nat) (a b:List Bool) (s:StateB) :
  walkBV V (a++b) s=(walkBV V a s).bind (walkBV V b) := by
  induction a generalizing s with
  | nil => rfl
  | cons c a ih =>
    simp only [List.cons_append,walkBV]
    cases hs:stepBV V s c with
    | none => rfl
    | some u => exact ih u

theorem walkBV_join {V:Nat} {a b:List Bool} {s t u:StateB}
 (ha:walkBV V a s=some t) (hb:walkBV V b t=some u) :
 walkBV V (a++b) s=some u := by rw [walkBV_append,ha];exact hb

theorem rep_plus (a b:Nat) (w:List Bool) : rep (a+b) w=rep a w ++ rep b w := by
  induction b with
  | zero => simp [rep]
  | succ b ih => rw [Nat.add_succ,rep,rep,ih,List.append_assoc]

#print axioms walkBV_ok
#print axioms walkBV_join
#print axioms rep_plus
end LangtonAnt
