import FamilyTheoremCore
import CatalogChoices
namespace LangtonAnt
theorem seed_grid_matches (L:List Pt) (m:Rows 9)
 (hL:L.Nodup) (hi:insideList L=true)
 (hm:patchRows (Rows.empty 9) L=m) :
 rowGrid m=(start L).grid := by
 have H:=patchRows_ok (Rows.empty 9) L hi
 rw [hm]at H
 rw [H]
 funext x y
 have h:=parity_nodup (z:=(x,y)) hL
 simp [flips,rowGrid,Rows.empty_get,start,h]

theorem linked_permanent (G:List Entry) (fixed s:List Pt) (st:StateR)
 (h:Selects (groupPoints G) s)
 (hr:allChoiceRules G=true)
 (h0:(fixed++originals G).Nodup)
 (h1:(fixed++s).Nodup)
 (hbase:st.toState.grid=(start (fixed++originals G)).grid)
 (hpose:st.p=⟨0,0,0,1⟩)
 (hc:G.all Entry.check=true) (hp:pairAll G=true)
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
 have R:=catalog_nonperiodic G O st hO hc hp hl hv hband Q hQ
 rw [W]at R
 exact R

#print axioms linked_permanent
end LangtonAnt
