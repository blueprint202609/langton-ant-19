import StringCatalog
import CatalogChoices
import CompactFamily
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem orig0 : ce0.original=none := rfl
theorem picks0 : ce0.options.map Opt.pick=[(0,0)] := rfl
theorem rule0 : (!ce0.options.isEmpty && ce0.options.all (choiceRule ce0))=true := by decide
theorem orig1 : ce1.original=some (-23,47) := rfl
theorem picks1 : ce1.options.map Opt.pick=[(-23,47),(-23,45)] := rfl
theorem rule1 : (!ce1.options.isEmpty && ce1.options.all (choiceRule ce1))=true := by decide
theorem orig2 : ce2.original=none := rfl
theorem picks2 : ce2.options.map Opt.pick=[(0,0)] := rfl
theorem rule2 : (!ce2.options.isEmpty && ce2.options.all (choiceRule ce2))=true := by decide
theorem orig3 : ce3.original=some (-45,31) := rfl
theorem picks3 : ce3.options.map Opt.pick=[(-45,31),(-45,29)] := rfl
theorem rule3 : (!ce3.options.isEmpty && ce3.options.all (choiceRule ce3))=true := by decide
theorem orig4 : ce4.original=none := rfl
theorem picks4 : ce4.options.map Opt.pick=[(0,0)] := rfl
theorem rule4 : (!ce4.options.isEmpty && ce4.options.all (choiceRule ce4))=true := by decide
theorem orig5 : ce5.original=some (-54,5) := rfl
theorem picks5 : ce5.options.map Opt.pick=[(-54,5),(-52,5)] := rfl
theorem rule5 : (!ce5.options.isEmpty && ce5.options.all (choiceRule ce5))=true := by decide
theorem orig6 : ce6.original=none := rfl
theorem picks6 : ce6.options.map Opt.pick=[(0,0)] := rfl
theorem rule6 : (!ce6.options.isEmpty && ce6.options.all (choiceRule ce6))=true := by decide
theorem orig7 : ce7.original=some (-51,-9) := rfl
theorem picks7 : ce7.options.map Opt.pick=[(-51,-9),(-51,-8),(-50,-7),(-49,-9),(-49,-8)] := rfl
theorem rule7 : (!ce7.options.isEmpty && ce7.options.all (choiceRule ce7))=true := by decide
theorem orig8 : ce8.original=none := rfl
theorem picks8 : ce8.options.map Opt.pick=[(0,0)] := rfl
theorem rule8 : (!ce8.options.isEmpty && ce8.options.all (choiceRule ce8))=true := by decide
theorem orig9 : ce9.original=some (-54,-19) := rfl
theorem picks9 : ce9.options.map Opt.pick=[(-54,-19),(-52,-19)] := rfl
theorem rule9 : (!ce9.options.isEmpty && ce9.options.all (choiceRule ce9))=true := by decide
theorem orig10 : ce10.original=none := rfl
theorem picks10 : ce10.options.map Opt.pick=[(0,0)] := rfl
theorem rule10 : (!ce10.options.isEmpty && ce10.options.all (choiceRule ce10))=true := by decide
theorem orig11 : ce11.original=some (-46,-45) := rfl
theorem picks11 : ce11.options.map Opt.pick=[(-46,-45),(-44,-45)] := rfl
theorem rule11 : (!ce11.options.isEmpty && ce11.options.all (choiceRule ce11))=true := by decide
theorem orig12 : ce12.original=none := rfl
theorem picks12 : ce12.options.map Opt.pick=[(0,0)] := rfl
theorem rule12 : (!ce12.options.isEmpty && ce12.options.all (choiceRule ce12))=true := by decide
theorem orig13 : ce13.original=some (-3,-57) := rfl
theorem picks13 : ce13.options.map Opt.pick=[(-3,-57),(-3,-55)] := rfl
theorem rule13 : (!ce13.options.isEmpty && ce13.options.all (choiceRule ce13))=true := by decide
theorem orig14 : ce14.original=none := rfl
theorem picks14 : ce14.options.map Opt.pick=[(0,0)] := rfl
theorem rule14 : (!ce14.options.isEmpty && ce14.options.all (choiceRule ce14))=true := by decide
theorem orig15 : ce15.original=some (1,-57) := rfl
theorem picks15 : ce15.options.map Opt.pick=[(1,-57),(1,-55)] := rfl
theorem rule15 : (!ce15.options.isEmpty && ce15.options.all (choiceRule ce15))=true := by decide
theorem orig16 : ce16.original=none := rfl
theorem picks16 : ce16.options.map Opt.pick=[(0,0)] := rfl
theorem rule16 : (!ce16.options.isEmpty && ce16.options.all (choiceRule ce16))=true := by decide
theorem orig17 : ce17.original=some (29,-14) := rfl
theorem picks17 : ce17.options.map Opt.pick=[(29,-14),(27,-14)] := rfl
theorem rule17 : (!ce17.options.isEmpty && ce17.options.all (choiceRule ce17))=true := by decide
theorem orig18 : ce18.original=none := rfl
theorem picks18 : ce18.options.map Opt.pick=[(0,0)] := rfl
theorem rule18 : (!ce18.options.isEmpty && ce18.options.all (choiceRule ce18))=true := by decide
theorem orig19 : ce19.original=some (-35,-54) := rfl
theorem picks19 : ce19.options.map Opt.pick=[(-35,-54),(-33,-54)] := rfl
theorem rule19 : (!ce19.options.isEmpty && ce19.options.all (choiceRule ce19))=true := by decide
theorem orig20 : ce20.original=none := rfl
theorem picks20 : ce20.options.map Opt.pick=[(0,0)] := rfl
theorem rule20 : (!ce20.options.isEmpty && ce20.options.all (choiceRule ce20))=true := by decide
theorem orig21 : ce21.original=some (-18,-55) := rfl
theorem picks21 : ce21.options.map Opt.pick=[(-18,-55),(-18,-54),(-17,-54)] := rfl
theorem rule21 : (!ce21.options.isEmpty && ce21.options.all (choiceRule ce21))=true := by decide
theorem orig22 : ce22.original=none := rfl
theorem picks22 : ce22.options.map Opt.pick=[(0,0)] := rfl
theorem rule22 : (!ce22.options.isEmpty && ce22.options.all (choiceRule ce22))=true := by decide
theorem orig23 : ce23.original=some (-49,-32) := rfl
theorem picks23 : ce23.options.map Opt.pick=[(-49,-32),(-51,-29),(-49,-34),(-49,-31)] := rfl
theorem rule23 : (!ce23.options.isEmpty && ce23.options.all (choiceRule ce23))=true := by decide
theorem orig24 : ce24.original=none := rfl
theorem picks24 : ce24.options.map Opt.pick=[(0,0)] := rfl
theorem rule24 : (!ce24.options.isEmpty && ce24.options.all (choiceRule ce24))=true := by decide
theorem orig25 : ce25.original=some (16,-48) := rfl
theorem picks25 : ce25.options.map Opt.pick=[(16,-48),(17,-49),(17,-47),(18,-47),(19,-47),(19,-46),(19,-44),(20,-46)] := rfl
theorem rule25 : (!ce25.options.isEmpty && ce25.options.all (choiceRule ce25))=true := by decide
theorem orig26 : ce26.original=none := rfl
theorem picks26 : ce26.options.map Opt.pick=[(0,0)] := rfl
theorem rule26 : (!ce26.options.isEmpty && ce26.options.all (choiceRule ce26))=true := by decide
theorem orig27 : ce27.original=some (-48,56) := rfl
theorem picks27 : ce27.options.map Opt.pick=[(-48,56),(-46,55)] := rfl
theorem rule27 : (!ce27.options.isEmpty && ce27.options.all (choiceRule ce27))=true := by decide
theorem orig28 : ce28.original=none := rfl
theorem picks28 : ce28.options.map Opt.pick=[(0,0)] := rfl
theorem rule28 : (!ce28.options.isEmpty && ce28.options.all (choiceRule ce28))=true := by decide
theorem orig29 : ce29.original=some (42,-60) := rfl
theorem picks29 : ce29.options.map Opt.pick=[(42,-60),(43,-58)] := rfl
theorem rule29 : (!ce29.options.isEmpty && ce29.options.all (choiceRule ce29))=true := by decide
theorem orig30 : ce30.original=none := rfl
theorem picks30 : ce30.options.map Opt.pick=[(0,0)] := rfl
theorem rule30 : (!ce30.options.isEmpty && ce30.options.all (choiceRule ce30))=true := by decide
theorem groups_match : groupPoints catalog=choiceGroups := by
  simp only [catalog,groupPoints,orig0,orig1,orig2,orig3,orig4,orig5,orig6,orig7,orig8,orig9,orig10,orig11,orig12,orig13,orig14,orig15,orig16,orig17,orig18,orig19,orig20,orig21,orig22,orig23,orig24,orig25,orig26,orig27,orig28,orig29,orig30,picks0,picks1,picks2,picks3,picks4,picks5,picks6,picks7,picks8,picks9,picks10,picks11,picks12,picks13,picks14,picks15,picks16,picks17,picks18,picks19,picks20,picks21,picks22,picks23,picks24,picks25,picks26,picks27,picks28,picks29,picks30]; rfl
theorem catalog_rules : allChoiceRules catalog=true := by
  simp only [allChoiceRules,catalog,List.all_cons,rule0,rule1,rule2,rule3,rule4,rule5,rule6,rule7,rule8,rule9,rule10,rule11,rule12,rule13,rule14,rule15,rule16,rule17,rule18,rule19,rule20,rule21,rule22,rule23,rule24,rule25,rule26,rule27,rule28,rule29,rule30,Bool.true_and,List.all_nil]
def originalChoices : List Pt := [(-23,47),(-45,31),(-54,5),(-51,-9),(-54,-19),(-46,-45),(-3,-57),(1,-57),(29,-14),(-35,-54),(-18,-55),(-49,-32),(16,-48),(-48,56),(42,-60)]
theorem originals_match : originals catalog=originalChoices := by
  simp only [catalog,originals,orig0,orig1,orig2,orig3,orig4,orig5,orig6,orig7,orig8,orig9,orig10,orig11,orig12,orig13,orig14,orig15,orig16,orig17,orig18,orig19,orig20,orig21,orig22,orig23,orig24,orig25,orig26,orig27,orig28,orig29,orig30];rfl
theorem originals_select : Selects choiceGroups (originals catalog) := by rw [originals_match];simp [Selects,choiceGroups,originalChoices]
#print axioms groups_match
#print axioms catalog_rules
#print axioms originals_select
end LangtonAnt
