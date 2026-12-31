import StringCatalog
import KernelPairs
import FamilyTheoremCore
import PureBlockProof
namespace LangtonAnt
theorem selected_never_periodic (O : List Opt) (h:Selected catalog O) (Q:Nat) (hQ:0<Q) :
 ¬∃ T,∀ t,T≤t→turn ⟨flips st0.toState.grid (preAll (pieces catalog O)),st0.p⟩ (t+Q)=
    turn ⟨flips st0.toState.grid (preAll (pieces catalog O)),st0.p⟩ t :=
 catalog_nonperiodic catalog O st0 h catalog_checks pure_catalog_pairs pure_catalog_links baseline_valid_pure rfl Q hQ
#print axioms selected_never_periodic
end LangtonAnt
