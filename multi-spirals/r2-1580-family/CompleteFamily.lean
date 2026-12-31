import LinkedFamilyCore
import StringCatalog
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
theorem family_never_periodic (s : List Pt) (hs:Selects choiceGroups s)
 (Q:Nat) (hQ:0<Q) :
 ¬∃ T,∀ t,T≤t→turn (start (fixedSeed++s)) (t+Q)=turn (start (fixedSeed++s)) t := by
 have hsel:Selects (groupPoints catalog) s:=by rw [groups_match];exact hs
 exact linked_permanent catalog fixedSeed s st0 hsel catalog_rules
   (family_cardinality _ originals_select).1 (family_cardinality _ hs).1
   base_start_grid rfl catalog_checks pure_catalog_pairs pure_catalog_links baseline_valid_pure rfl Q hQ
#print axioms family_never_periodic
#print axioms family_exact_count
end LangtonAnt
