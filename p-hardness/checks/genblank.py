"""Writes base/BlankHighway.lean (python3 checks/genblank.py OUTPUT): boards of the empty-board walk at six times (checked by the kernel)."""
import sys
D=[(0,1),(1,0),(0,-1),(-1,0)]
def pack(B): return sum(1<<((y+64)*128+x+64) for x,y in B)
B=set();x=y=0;h=3;T=10079;K=5
snaps=[(0,pack(B),64*128+64,3)]
cuts=[T*i//K for i in range(1,K+1)]
for t in range(1,T+1):
    c=(x,y);b=c in B;B^={c};h=(h+(3 if b else 1))%4;x+=D[h][0];y+=D[h][1]
    if t in cuts: snaps.append((t,pack(B),(y+64)*128+x+64,h))
o=open(sys.argv[1],'w');w=lambda s:o.write(s+'\n')
w('''import Switch
/-! The walk from the south-east exit is the ordinary highway: from its first step on it makes,
turn for turn, the turns that the ant makes on the empty board from step 10079 on.
Written by `genblank.py`; the boards below are checked by the kernel, not trusted. -/
namespace Switch12
open Langton
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- the empty board, ant at the origin; it faces west so that its highway runs south-east -/
def blank : State := {black := fun _ _ => false, x := 0, y := 0, dx := -1, dy := 0}
''')
for i,(t,n,p,d) in enumerate(snaps): w(f'def N{i} : Nat := {hex(n)}')
w('')
for i in range(K):
    (t0,_,p0,d0),(t1,_,p1,d1)=snaps[i],snaps[i+1]
    w(f'theorem blank{i} : sim {t1-t0} N{i} {p0} {d0} (isAt N{i+1} {p1} {d1}) = true := by decide +kernel')
w('')
p,d=snaps[-1][2],snaps[-1][3]
w(f'''theorem blank_rel : Rel N{K} {p} {d} (run {T} blank) := by
  have h0 : Rel N0 8256 3 blank :=
    ⟨fun a c => by simp [blank, bd, N0], by decide, by decide, by decide, by decide, by decide⟩
  have h := hop (hop (hop (hop (hop h0 blank0) blank1) blank2) blank3) blank4
  simp only [← run_add] at h
  exact h

/-- inside the window: the board after {T} steps agrees with the corner on all cells still to be read -/
theorem blank_check : (List.range 73).all (fun i => (List.range 50).all fun k =>
    (bd N{K} ((i:Int)-9) (-15-(k:Int)) == hwCells.contains ((i:Int)+1,-(k:Int))) ||
    !rayB ((i:Int)+1) (-(k:Int))) = true := by decide +kernel
theorem hwCells_small : hwCells.all (fun q => decide (q.1 ≤ 8 ∧ -4 ≤ q.2)) = true := by decide

theorem blank_joins : SameOn Ray hwState (translate 10 15 (run {T} blank)) := by
  have hr := blank_rel
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [translate, hwState, hr.x]; decide
  · simp only [translate, hwState, hr.y]; decide
  · simp only [translate, hwState, hr.dx]; decide
  · simp only [translate, hwState, hr.dy]; decide
  · intro a c hray
    simp only [translate, hwState]
    rw [hr.b]
    have hq := ray_quadrant hray
    by_cases hm : a < 74 ∧ -49 ≤ c
    · have hi : ((a-1).toNat:Int)=a-1 := Int.toNat_of_nonneg (by omega)
      have hk : ((-c).toNat:Int)=-c := Int.toNat_of_nonneg (by omega)
      have h := List.all_eq_true.1 (List.all_eq_true.1 blank_check (a-1).toNat
        (List.mem_range.2 (by omega))) (-c).toNat (List.mem_range.2 (by omega))
      rw [hi, hk, show a-1-9=a-10 by omega, show -15-(-c)=c-15 by omega, show a-1+1=a by omega,
        Int.neg_neg, ray_to_B hray] at h
      simp only [Bool.not_true, Bool.or_false, beq_iff_eq] at h
      exact h.symm
    · rw [bd_out (by omega), Bool.eq_false_iff]
      intro h
      have := of_decide_eq_true (List.all_eq_true.1 hwCells_small _ (List.contains_iff_mem.1 h))
      simp only at this; omega

/-- **It is the highway**: same turns as the empty-board walk, for ever. -/
theorem se_is_blank_highway (j : Nat) (inside : Int → Int → Bool) (t : Nat) :
    readTurn (seExit j inside) (t+1) = readTurn blank ({T}+t) := by
  have hi : t%104 < 104 := Nat.mod_lt _ (by decide)
  have h1 := hw_at _ (se_relative j inside) (t/104) (t%104) hi
  have h2 := hw_at _ blank_joins (t/104) (t%104) hi
  rw [show 104*(t/104)+t%104 = t by omega] at h1 h2
  rw [se_read_succ, readTurn_add, h1, ← h2, translate_read]

end Switch12''')
