import FoldCore
namespace LangtonAnt
abbrev Cell := Int × Int
def Avoid (d r : List Cell) : Prop := ∀ z∈r,z∉d
theorem parity_absent (z:Cell) (L:List Cell) (h:z∉L) : parity z L=false := by
 induction L with
 | nil=>rfl
 | cons a L ih=>
  have H:¬z=a ∧ z∉L:=by simpa using h
  simp [parity,Ne.symm H.1,ih H.2]

theorem reads_agree (w:List Bool) (B C:Grid) (p:Pose)
 (h:∀ z∈cells w p,B z.1 z.2=C z.1 z.2) : Reads w B p ↔ Reads w C p := by
 rw [reads_iff,reads_iff]
 constructor <;> intro H i hi hi'
 · rw [←h _ (List.getElem_mem hi')];exact H i hi hi'
 · rw [h _ (List.getElem_mem hi')];exact H i hi hi'

theorem reads_avoid (w:List Bool) (B:Grid) (p:Pose) (d:List Cell)
 (h:Avoid d (cells w p)) : Reads w (flips B d) p ↔ Reads w B p := by
 apply reads_agree
 intro z hz
 simp [flips,parity_absent z d (h z hz)]

theorem flips_comm (B:Grid) (a b:List Cell) :
 flips (flips B a) b=flips (flips B b) a := by
 funext x y
 simp only [flips];rw [Bool.xor_assoc,Bool.xor_comm (parity (x,y) a),←Bool.xor_assoc]

structure PatchSegment where
 p : Pose
 q : Pose
 before : Grid
 after : Grid
 word : List Bool
 pre : List Cell
 post : List Cell

def PatchSegment.ok (s:PatchSegment) : Prop :=
 Reads s.word (flips s.before s.pre) s.p ∧
 endPose s.word s.p=s.q ∧
 flips (flips s.before s.pre) (cells s.word s.p)=flips s.after s.post

def Compatible (a b:PatchSegment) : Prop :=
 Avoid b.pre (cells a.word a.p) ∧ Avoid a.post (cells b.word b.p)
def Chain : List PatchSegment → State → State → Prop
 | [],s,t=>s=t
 | a::A,s,t=>s=⟨a.before,a.p⟩ ∧ Chain A ⟨a.after,a.q⟩ t
def patchWord (A:List PatchSegment) := A.flatMap PatchSegment.word
def preAll (A:List PatchSegment) := A.flatMap PatchSegment.pre
def postAll (A:List PatchSegment) := A.flatMap PatchSegment.post

theorem avoid_flatMap (d:List Cell) (A:List PatchSegment)
 (h:∀ a∈A,Avoid a.pre d) : Avoid (preAll A) d := by
 intro z hz ht
 obtain ⟨a,ha,hz'⟩:=List.mem_flatMap.mp ht
 exact h a ha z hz hz'

theorem patch_endPose (A:List PatchSegment) (s t:State)
 (hc:Chain A s t) (h:∀ a∈A,a.ok) : endPose (patchWord A) s.pose=t.pose := by
 induction A generalizing s t with
 | nil=>cases hc;rfl
 | cons a A ih=>
   obtain ⟨e,hc⟩:=hc
   subst s
   have ha:=h a (by simp)
   have hr:=ih _ _ hc (fun b hb=>h b (by simp [hb]))
   change endPose (a.word++patchWord A) a.p=t.pose
   rw [endPose_append,ha.2.1];exact hr

theorem avoid_tail (a:PatchSegment) (A:List PatchSegment) (t:State)
 (hc:Chain A ⟨a.after,a.q⟩ t) (h:∀ b∈A,b.ok)
 (hd:∀ b∈A,Avoid a.post (cells b.word b.p)) :
 Avoid a.post (cells (patchWord A) a.q) := by
 generalize e: (⟨a.after,a.q⟩:State) = s at hc
 have hp:s.pose=a.q:=congrArg State.pose e.symm
 rw [←hp]
 clear e hp
 induction A generalizing s t with
 | nil=>simp [patchWord,cells,Avoid]
 | cons b A ih=>
   obtain ⟨e,hc⟩:=hc;subst s
   have hb:=h b (by simp)
   change Avoid a.post (cells (b.word++patchWord A) b.p)
   rw [cells_append,hb.2.1]
   intro z hz
   rcases List.mem_append.mp hz with h0|h1
   · exact hd b (by simp) z h0
   · exact ih t (fun b hb=>h b (by simp [hb])) (fun b hb=>hd b (by simp [hb])) _ hc z h1

/-- Product of locally certified substitutions. Their initial patches must
avoid earlier words and their final residual patches must avoid later
words. All other cell colors are irrelevant. -/
theorem patch_chain (A:List PatchSegment) (s t:State)
 (hc:Chain A s t) (h:∀ a∈A,a.ok) (hd:A.Pairwise Compatible) :
 Reads (patchWord A) (flips s.grid (preAll A)) s.pose ∧
 flips (flips s.grid (preAll A)) (cells (patchWord A) s.pose)=flips t.grid (postAll A) := by
 induction A generalizing s t with
 | nil=>
   cases hc
   simp [patchWord,preAll,postAll,cells,Reads,flips_nil]
 | cons a A ih=>
   obtain ⟨e,hc⟩:=hc;subst s
   have ha:=h a (by simp)
   have hd0:=List.pairwise_cons.mp hd
   have T:=ih _ _ hc (fun b hb=>h b (by simp [hb])) hd0.2
   have preSafe:Avoid (preAll A) (cells a.word a.p):=
     avoid_flatMap _ _ (fun b hb=>(hd0.1 b hb).1)
   have postSafe:Avoid a.post (cells (patchWord A) a.q):=
     avoid_tail a A t hc (fun b hb=>h b (by simp [hb])) (fun b hb=>(hd0.1 b hb).2)
   have first:Reads a.word (flips (flips a.before a.pre) (preAll A)) a.p:=
     (reads_avoid _ _ _ _ preSafe).mpr ha.1
   have eq:flips (flips (flips a.before a.pre) (preAll A)) (cells a.word a.p) =
       flips (flips a.after (preAll A)) a.post := by
     rw [flips_comm (flips a.before a.pre),ha.2.2,flips_comm]
   change Reads (a.word++patchWord A) (flips a.before (a.pre++preAll A)) a.p ∧
     flips (flips a.before (a.pre++preAll A)) (cells (a.word++patchWord A) a.p)=flips t.grid (a.post++postAll A)
   rw [←flips_append,reads_append,ha.2.1,eq]
   constructor
   · exact ⟨first,(reads_avoid _ _ _ _ postSafe).mpr T.1⟩
   · rw [cells_append,ha.2.1,←flips_append,eq,flips_comm (flips a.after (preAll A)),T.2,flips_append]
     rw [←flips_append,flips_comm t.grid]
     exact flips_append t.grid a.post (postAll A)

#print axioms patch_chain
end LangtonAnt
