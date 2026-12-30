"""Independently regenerate the fold certificate from the listed finite seed."""
import json
import certify_long as C
J=json.load(open("seed1855-verified.json"))
seed=[tuple(map(int,l.split()))for l in open("seed1855.txt")]
assert len(seed)==len(set(seed))==1855
assert set(seed)==set(map(tuple,J["normalized"]))
C.SEED=seed
Z=C.verify([0,-1,0,0,0],3861753,20,1024)
assert Z["certified"]
for k in ("start","pose","base_length","delta","read_count","fold","seq"):
 assert json.dumps(Z[k])==json.dumps(J["certificate"][k]),k
print({k:Z[k] for k in ("certified","start","pose","base_length","delta","read_count","fold","diff","safe")})
print("PASS: exact fold certificate for the supplied seed; not a Lean proof or minimality proof.")
