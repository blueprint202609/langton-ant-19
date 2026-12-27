from pathlib import Path
import json
data=json.load(open('prefix-state.json'));D=set(map(tuple,data['delta']));E=set();work=list(D)
def fl(x,y):return (x+4 if x<-5 else x-4 if x>=-1 else x,y+4 if y<-200 else y-4 if y>=-196 else y)
while work:
 p=fl(*work.pop())
 if p not in E:E.add(p);work.append(p)
assert E.isdisjoint(map(tuple,data['V']))
defs=[];nodes={};counter=[0]*10
def node(level,childs):
 key=(level,*childs)
 if key in nodes:return nodes[key]
 i=counter[level];counter[level]+=1;name=f"m{level}_{i}"
 val=f"Rows.leaf {childs[0]}" if level==0 else f"Rows.branch {childs[0]} {childs[1]}"
 defs.append(f"def {name} : Rows {level} := {val}")
 nodes[key]=name;return name
def tree(B):
 rows=[0]*512
 for x,y in B:
  assert -256<=x<256 and -384<=y<128
  rows[y+384] |= 1<<(x+256)
 def build(l):
  if len(l)==1:return node(0,(l[0],))
  a=build(l[::2]);b=build(l[1::2]);return node((len(l)).bit_length()-1,(a,b))
 return build(rows)
roots=[tree(data[k]) for k in ('B0','B1','V')]+[tree(E)]
content='''import FoldMasks
namespace LangtonAnt
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
'''+'\n'.join(defs)+'\n'
for nm,r in zip(['compactB0','compactB1','compactVisited','compactProtected'],roots):content+=f'def {nm} : Rows 9 := {r}\n'
content+='''theorem compact_masks_verified : certMasks compactB0 compactB1 compactVisited compactProtected = true := by decide
theorem compact_leftover (z : Int × Int) (k : Nat)
    (hv : rowGrid compactVisited (F certBand (k+1) z).1 (F certBand (k+1) z).2 = true) :
    rowGrid compactB1 z.1 z.2 = rowGrid compactB0 (fold certBand z).1 (fold certBand z).2 :=
  cert_leftover compact_masks_verified z k hv
#print axioms compact_masks_verified
#print axioms compact_leftover
end LangtonAnt
'''
Path('ConcreteMasks.regenerated.lean').write_text(content)
print('nodes',counter,'source',len(content),'protected',len(E))
