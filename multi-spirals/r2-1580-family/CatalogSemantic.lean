import LinkedFamilyCore
import BitVisited
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

def GoodOpt (g:Entry) (o:Opt) : Prop :=
  (g.piece o).ok ∧ (∀ z∈cells o.word g.S.p,rowGrid g.reads z.1 z.2=true) ∧
  (∀ z∈o.post,rowGrid certE z.1 z.2=true)
def GoodCatalog (G:List Entry) : Prop := ∀ g∈G,∀ o∈g.options,GoodOpt g o

def patchB (m:Nat) : List Cell → Nat
 | []=>m
 | z::d=>patchB (m^^^(1<<<index z.1 z.2)) d
def insideBList (d:List Cell) : Bool := d.all (fun z=>decide (inside z.1 z.2))
theorem patchB_ok (m:Nat) (d:List Cell) (h:insideBList d=true) :
 bitGrid (patchB m d)=flips (bitGrid m) d := by
 induction d generalizing m with
 | nil=>simp [patchB,flips_nil]
 | cons z d ih =>
   simp only [insideBList,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
   rw [patchB,ih _ h.2,bitToggle _ _ _ h.1,flips_cons]

theorem goodOpt_bit (g:Entry) (o:Opt) (A B V:Nat) (s t:StateB)
 (ha:packedRowsCheck A g.S.m=true) (hb:packedRowsCheck B g.T.m=true)
 (hv:packedRowsCheck V g.reads=true)
 (hi:insideBList o.pre=true) (hj:insideBList o.post=true)
 (hs:s.m=patchB A o.pre) (ht:t.m=patchB B o.post)
 (hsp:s.p=g.S.p) (htp:t.p=g.T.p)
 (hr:walkBV V o.word s=some t)
 (hpost:o.post.all (fun z=>rowGrid certE z.1 z.2)=true) : GoodOpt g o := by
 have A0:=packedRows_ok _ _ ha
 have B0:=packedRows_ok _ _ hb
 have V0:=packedRows_ok _ _ hv
 have s0:bitGrid s.m=flips (rowGrid g.S.m) o.pre := by rw [hs,patchB_ok _ _ hi,A0]
 have t0:bitGrid t.m=flips (rowGrid g.T.m) o.post := by rw [ht,patchB_ok _ _ hj,B0]
 have H:=walkBV_ok V o.word hr
 simp only [StateB.toState,s0,t0,hsp,htp,V0] at H
 have R:=(run_of_reads _ _ _ H.1).1
 rw [R] at H
 exact ⟨⟨H.1,congrArg State.pose H.2.1,congrArg State.grid H.2.1⟩,H.2.2,List.all_eq_true.mp hpost⟩

theorem pairCheck_good (a b:Entry) (o v:Opt)
 (H:GoodOpt a o) (K:GoodOpt b v)
 (ho:o∈a.options) (hv:v∈b.options)
 (h:pairCheck a b=true) : Compatible (a.piece o) (b.piece v) := by
 simp only [pairCheck,Bool.and_eq_true] at h
 have h1:=List.all_eq_true.mp h.1 v hv
 have h2:=List.all_eq_true.mp h.2 o ho
 constructor
 · intro z hz hpre
   have e:=H.2.1 z hz
   have f:=List.all_eq_true.mp h1 z hpre
   simp [e] at f
 · intro z hz hpost
   have e:=K.2.1 z hz
   have f:=List.all_eq_true.mp h2 z hpost
   simp [e] at f

theorem good_selection (G:List Entry) (O:List Opt)
 (h:Selected G O) (hc:GoodCatalog G) :
 (∀ p∈pieces G O,p.ok) ∧ (∀ p∈pieces G O,∀ z∈p.post,rowGrid certE z.1 z.2=true) := by
 induction G generalizing O with
 | nil=>cases O <;> simp [pieces]
 | cons g G ih=>
   cases O with
   | nil=>simp [Selected]at h
   | cons o O=>
    have H:=hc g (List.mem_cons_self) o h.1
    have T:=ih O h.2 (fun a ha=>hc a (List.mem_cons_of_mem _ ha))
    constructor
    · intro p hp;rcases List.mem_cons.mp hp with e|e
      · subst p;exact H.1
      · exact T.1 p e
    · intro p hp z hz;rcases List.mem_cons.mp hp with e|e
      · subst p;exact H.2.2 z hz
      · exact T.2 p e z hz

theorem good_selected_pair (G:List Entry) (O:List Opt)
 (h:Selected G O) (hc:GoodCatalog G) (hp:pairAll G=true) :
 (pieces G O).Pairwise Compatible := by
 induction G generalizing O with
 | nil=>cases O <;> simp [pieces]
 | cons g G ih=>
   cases O with
   | nil=>simp [Selected]at h
   | cons o O=>
    simp only [pairAll,Bool.and_eq_true]at hp
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih O h.2 (fun a ha=>hc a (List.mem_cons_of_mem _ ha)) hp.2⟩
    intro p hmem
    obtain ⟨a,ha,v,hv,e⟩:=mem_piece_selected G O h.2 p hmem
    subst p
    exact pairCheck_good g a o v (hc g List.mem_cons_self o h.1)
      (hc a (List.mem_cons_of_mem _ ha) v hv) h.1 hv (List.all_eq_true.mp hp.1 a ha)

theorem good_catalog_nonperiodic (G:List Entry) (O:List Opt) (s:StateR)
 (h:Selected G O) (hc:GoodCatalog G) (hp:pairAll G=true)
 (hl:links G s ⟨certB0,compactPose⟩=true)
 (hv:Valid certBand compactBlocks compactPose 4 4 (rowGrid certB0) (fun z=>rowGrid certV z.1 z.2=true))
 (hband:certBand=compactBand)
 (Q:Nat) (hQ:0<Q) :
 ¬∃ T,∀ t,T≤t→turn ⟨flips s.toState.grid (preAll (pieces G O)),s.p⟩ (t+Q)=
    turn ⟨flips s.toState.grid (preAll (pieces G O)),s.p⟩ t := by
 let P:=pieces G O
 have H:=good_selection G O h hc
 have Ch:=selection_chain G O s ⟨certB0,compactPose⟩ h hl
 have R:=patch_chain P s.toState (⟨certB0,compactPose⟩:StateR).toState Ch H.1 (good_selected_pair G O h hc hp)
 have S : ∀ z∈postAll P,rowGrid certE z.1 z.2=true := by
   intro z hz
   obtain ⟨a,ha,hz'⟩:=List.mem_flatMap.mp hz
   exact H.2 a ha z hz'
 have V:=valid_change hv (safe_post (postAll P) S)
 have E:= (run_of_reads (patchWord P) _ s.p R.1).1
 have EP:=patch_endPose P s.toState (⟨certB0,compactPose⟩:StateR).toState Ch H.1
 have er:run (patchWord P).length ⟨flips s.toState.grid (preAll P),s.p⟩ =
    ⟨flips (rowGrid certB0) (postAll P),compactPose⟩ := by
   rw [E]
   have rg:flips (flips s.toState.grid (preAll P)) (cells (patchWord P) s.p)=flips (rowGrid certB0) (postAll P):=R.2
   have rp:endPose (patchWord P) s.p=compactPose:=EP
   rw [rg,rp]
 rw [hband] at V
 exact never_periodic V compact_breaks _ _ er Q hQ


theorem good_linked_permanent (G:List Entry) (fixed s:List Pt) (st:StateR)
 (h:Selects (groupPoints G) s)
 (hr:allChoiceRules G=true)
 (h0:(fixed++originals G).Nodup)
 (h1:(fixed++s).Nodup)
 (hbase:st.toState.grid=(start (fixed++originals G)).grid)
 (hpose:st.p=⟨0,0,0,1⟩)
 (hc:GoodCatalog G) (hp:pairAll G=true)
 (hl:links G st ⟨certB0,compactPose⟩=true)
 (hv:Valid certBand compactBlocks compactPose 4 4 (rowGrid certB0) (fun z=>rowGrid certV z.1 z.2=true))
 (hband:certBand=compactBand)
 (Q:Nat) (hQ:0<Q) :
 ¬∃ T,∀ t,T≤t→turn (start (fixed++s)) (t+Q)=turn (start (fixed++s)) t := by
 obtain ⟨O,hO,pick⟩:=exists_selection G s h hr
 have H1:(fixed++picked G O).Nodup:=by rw [pick];exact h1
 have H:=seed_patch G O fixed hO hr h0 H1
 rw [pick]at H
 have W: ⟨flips st.toState.grid (preAll (pieces G O)),st.p⟩=start (fixed++s) := by
   rw [hbase,H,hpose];rfl
 have R:=good_catalog_nonperiodic G O st hO hc hp hl hv hband Q hQ
 rw [W]at R
 exact R


#print axioms goodOpt_bit
#print axioms good_linked_permanent
end LangtonAnt
