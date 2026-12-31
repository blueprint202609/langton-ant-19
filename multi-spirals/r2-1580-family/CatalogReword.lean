import CatalogSemantic
import StringCatalog
namespace LangtonAnt
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def rewordOpt (f:Opt→List Bool) (o:Opt) : Opt := {o with word:=f o}
def rewordEntry (f:Opt→List Bool) (g:Entry) : Entry :=
 {g with options:=g.options.map (rewordOpt f)}
def rewordCatalog : List Entry→List (Opt→List Bool)→List Entry
 | [],_=>[]
 | g::G,[]=>g::G
 | g::G,f::F=>rewordEntry f g :: rewordCatalog G F

theorem pairCheck_reword_left (g h:Entry) (f:Opt→List Bool) :
 pairCheck (rewordEntry f g) h=pairCheck g h := by
 simp only [pairCheck,rewordEntry,List.all_map,Function.comp_def,rewordOpt]
theorem pairCheck_reword_right (g h:Entry) (f:Opt→List Bool) :
 pairCheck g (rewordEntry f h)=pairCheck g h := by
 simp only [pairCheck,rewordEntry,List.all_map,Function.comp_def,rewordOpt]
theorem pairAll_tail_reword (g:Entry) (G:List Entry) (F:List (Opt→List Bool)) :
 (rewordCatalog G F).all (pairCheck g)=G.all (pairCheck g) := by
 induction G generalizing F with
 | nil=>rfl
 | cons h G ih=>
  cases F with
  | nil=>rfl
  | cons f F=>simp only [rewordCatalog,List.all_cons,pairCheck_reword_right,ih]
theorem reword_left_all (g:Entry) (G:List Entry) (f:Opt→List Bool) :
 G.all (pairCheck (rewordEntry f g))=G.all (pairCheck g) := by
 induction G with
 | nil=>rfl
 | cons h G ih=>simp only [List.all_cons,pairCheck_reword_left,ih]
theorem pairAll_reword (G:List Entry) (F:List (Opt→List Bool)) :
 pairAll (rewordCatalog G F)=pairAll G := by
 induction G generalizing F with
 | nil=>rfl
 | cons g G ih=>
  cases F with
  | nil=>rfl
  | cons f F=>simp only [rewordCatalog,pairAll,reword_left_all,pairAll_tail_reword,ih]

theorem links_reword (G:List Entry) (F:List (Opt→List Bool)) (s t:StateR) :
 links (rewordCatalog G F) s t=links G s t := by
 induction G generalizing F s with
 | nil=>rfl
 | cons g G ih=>
  cases F with
  | nil=>rfl
  | cons f F=>simp only [rewordCatalog,links,rewordEntry,ih]

theorem originals_reword (G:List Entry) (F:List (Opt→List Bool)) :
 originals (rewordCatalog G F)=originals G := by
 induction G generalizing F with
 | nil=>rfl
 | cons g G ih=>
  cases F with
  | nil=>rfl
  | cons f F=>simp only [rewordCatalog,originals,rewordEntry,ih]

theorem groups_reword (G:List Entry) (F:List (Opt→List Bool)) :
 groupPoints (rewordCatalog G F)=groupPoints G := by
 induction G generalizing F with
 | nil=>rfl
 | cons g G ih=>
  cases F with
  | nil=>rfl
  | cons f F=>simp only [rewordCatalog,groupPoints,rewordEntry,List.map_map,Function.comp_def,rewordOpt,ih]

theorem rules_reword (G:List Entry) (F:List (Opt→List Bool)) :
 allChoiceRules (rewordCatalog G F)=allChoiceRules G := by
 induction G generalizing F with
 | nil=>rfl
 | cons g G ih=>
  cases F with
  | nil=>rfl
  | cons f F=>
    change ((! (rewordEntry f g).options.isEmpty && (rewordEntry f g).options.all (choiceRule (rewordEntry f g))) &&
      allChoiceRules (rewordCatalog G F)) =
      ((!g.options.isEmpty && g.options.all (choiceRule g)) && allChoiceRules G)
    rw [ih]
    simp only [rewordEntry,List.isEmpty_map,List.all_map,Function.comp_def,choiceRule,rewordOpt]
    rfl
#print axioms pairAll_reword
#print axioms links_reword
#print axioms originals_reword
#print axioms groups_reword
#print axioms rules_reword
end LangtonAnt
