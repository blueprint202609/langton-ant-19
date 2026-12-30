import CatalogCore
import Geometry
namespace LangtonAnt
theorem valid_change {f:Band} {bs:List Block} {p:Pose} {gx gy:Int} {B C:Grid}
 {Vis:Cell→Prop} (h:Valid f bs p gx gy B Vis)
 (ha:∀ z k,Vis (F f k z)→C z.1 z.2=B z.1 z.2) :
 Valid f bs p gx gy C Vis := by
 refine ⟨h.band,h.good,h.drift_eq,h.closes,?_,h.visited,?_⟩
 · apply (reads_agree _ C B p (fun z hz=>ha z 0 (h.visited z hz))).mpr
   exact h.reads0
 · intro z k hz
   simp only [flips]
   rw [ha z (k+1) hz]
   have H:Vis (F f k (fold f z)):=hz
   rw [ha (fold f z) k H]
   exact h.leftover z k hz

theorem safe_fold (z:Cell) (k:Nat) (h:rowGrid certE z.1 z.2=true) :
 rowGrid certE (F certBand k z).1 (F certBand k z).2=true := by
 induction k generalizing z with
 | zero=>exact h
 | succ k ih=>exact ih _ ((cert_safe cert_masks).1 z h)

-- A slightly expanded protected set certE includes every possible final
-- residual patch and is closed under the same fold.
theorem safe_post (d:List Cell) (h:∀ z∈d,rowGrid certE z.1 z.2=true) :
 ∀ z k, rowGrid certV (F certBand k z).1 (F certBand k z).2=true →
 flips (rowGrid certB0) d z.1 z.2=rowGrid certB0 z.1 z.2 := by
 intro z k hz
 have hn:z∉d:=by
  intro hm
  have he:=safe_fold z k (h z hm)
  have hb:rowGrid certV (F certBand k z).1 (F certBand k z).2=false:=
   (cert_safe cert_masks).2 _ he
  rw [hb] at hz;contradiction
 simp [flips,parity_absent z d hn]

theorem catalog_nonperiodic (G:List Entry) (O:List Opt) (s:StateR)
 (h:Selected G O) (hc:G.all Entry.check=true) (hp:pairAll G=true)
 (hl:links G s ⟨certB0,compactPose⟩=true)
 (hv:Valid certBand compactBlocks compactPose 4 4 (rowGrid certB0) (fun z=>rowGrid certV z.1 z.2=true))
 (hband:certBand=compactBand)
 (Q:Nat) (hQ:0<Q) :
 ¬∃ T,∀ t,T≤t→turn ⟨flips s.toState.grid (preAll (pieces G O)),s.p⟩ (t+Q)=
    turn ⟨flips s.toState.grid (preAll (pieces G O)),s.p⟩ t := by
 let P:=pieces G O
 have H:=selection_ok G O h hc
 have Ch:=selection_chain G O s ⟨certB0,compactPose⟩ h hl
 have R:=patch_chain P s.toState (⟨certB0,compactPose⟩:StateR).toState Ch H.1 (selected_pair G O h hc hp)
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

#print axioms catalog_nonperiodic
end LangtonAnt
