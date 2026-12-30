import CompactFamily
import DistinctCount
namespace LangtonAnt
theorem group_nodup_check : choiceGroups.all (fun g=>decide g.Nodup)=true := by decide
theorem all_choices_distinct : (chooseAll choiceGroups).Nodup := by
 apply chooseAll_nodup
 intro g hg
 exact of_decide_eq_true (List.all_eq_true.mp group_nodup_check g hg)
theorem family_exact_count :
 (chooseAll choiceGroups).length=983040 ∧ (chooseAll choiceGroups).Nodup :=
 ⟨family_count,all_choices_distinct⟩
#print axioms family_exact_count
end LangtonAnt
