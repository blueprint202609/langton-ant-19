import CatAll
import KernelPairs
import MetaProof
import KernelInitialPure
import CountProof
import PureBlockProof
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem init_inside : insideList (fixedSeed++originals catalog)=true := by rw [originals_match];exact initial_checks0.1
theorem init_rows : patchRows (Rows.empty 9) (fixedSeed++originals catalog)=st0.m := by rw [originals_match];exact initial_checks0.2
theorem base_start_grid :
 st0.toState.grid=(start (fixedSeed++originals catalog)).grid :=
 seed_grid_matches _ _ (family_cardinality _ originals_select).1 init_inside init_rows

theorem kernel_originals : originals kernelCatalogPacked = originals catalog := originals_reword _ _
theorem kernel_groups : groupPoints kernelCatalogPacked = choiceGroups :=
 (groups_reword _ _).trans groups_match
theorem kernel_rules : allChoiceRules kernelCatalogPacked=true := (rules_reword _ _).trans catalog_rules
theorem kernel_pairs : pairAll kernelCatalogPacked=true := (pairAll_reword _ _).trans pure_catalog_pairs
theorem kernel_links : links kernelCatalogPacked st0 ⟨certB0,compactPose⟩=true :=
 (links_reword _ _ _ _).trans pure_catalog_links

theorem family_never_periodic (s : List Pt) (hs:Selects choiceGroups s)
 (Q:Nat) (hQ:0<Q) :
 ¬∃ T,∀ t,T≤t→turn (start (fixedSeed++s)) (t+Q)=turn (start (fixedSeed++s)) t := by
 have hsel:Selects (groupPoints kernelCatalogPacked) s:=by rw [kernel_groups];exact hs
 have hn:(fixedSeed++originals kernelCatalogPacked).Nodup := by rw [kernel_originals]; exact (family_cardinality _ originals_select).1
 have hb:st0.toState.grid=(start (fixedSeed++originals kernelCatalogPacked)).grid := by rw [kernel_originals]; exact base_start_grid
 exact good_linked_permanent kernelCatalogPacked fixedSeed s st0 hsel kernel_rules
   hn (family_cardinality _ hs).1 hb rfl good_kernelCatalogPacked kernel_pairs kernel_links baseline_valid_pure rfl Q hQ
#print axioms family_never_periodic
#print axioms family_exact_count
#print axioms family_cardinality
#print axioms family_distinct
end LangtonAnt
