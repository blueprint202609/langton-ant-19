# Reproducing the completed straight-wall catalogue

C++17; run from this directory (data filenames are relative).
```sh
g++ -O3 -std=c++17 generate_wall_words.cpp -o generate_wall_words
./generate_wall_words 20 > words20.txt
./generate_wall_words 24 > words24.txt
g++ -O3 -std=c++17 new_wall_triples_fast.cpp -o new_wall_triples_fast
for i in 0 46 92 138 184; do
  ./new_wall_triples_fast 20 "$i" "$((i+46))" > "new-wall20-fast-$i.out" 2> "new-wall20-fast-$i.log"
done
g++ -O3 -std=c++17 check_frame_fast.cpp -o check_frame_fast
./check_frame_fast
```
The 11-word catalogue was checked by two programs, `strip3_complete.cpp` (explicit event ordering) and `transducer_complete3.cpp` (row-frame composition), using the six ranges 0–2, 2–4, 4–6, 6–8, 8–10, 10–11. `strip_pairgraph.cpp` adds the canonical pairing graph check. The original input geometry table for the corner cases originated in the companion joint wall/corner research. The generators and commands to regenerate those tables are below. The wall catalogue and Lean proof do not rely on them.

## Reproduce the bounded corner runs

The geometry generators below are from the companion wall/corner search of this research project. They generate the fixed geometry tables (16-step wall endpoint L1 norm ≤9, relative x in [-20,20]; 24-step wall endpoint L1 norm ≤7, relative x in [-12,12]). All tests of corner length ≤17 cover precisely these tables, not all possible endpoints or origins for such lengths.
```sh
python3 geometry.py 9
python3 geometry24.py 7
python3 - <<'PY'
import json
for s in ('geometry','geometry24'):
    with open(s+'.txt','w') as f:
        for x in json.load(open(s+'.json')):
            print(*x,file=f)
PY
g++ -O3 -std=c++17 axis_slots.cpp -o axis_slots
g++ -O3 -std=c++17 turn_slots.cpp -o turn_slots
./axis_slots 17 16 < geometry.txt > axis16-17.txt
./axis_slots 17 24 < geometry24.txt > axis24-17.txt
./turn_slots 17 16 < geometry.txt > turn16-17.txt
./turn_slots 17 24 < geometry24.txt > turn24-17.txt
python3 verify_axes.py
python3 verify_turns.py
g++ -O3 -std=c++17 axis_control.cpp -o axis_control && ./axis_control < control.txt
g++ -O3 -std=c++17 turn_control.cpp -o turn_control && ./turn_control < control.txt
g++ -O3 -std=c++17 fast_corner.cpp -o fast_corner
for i in 0 1 2 3; do ./fast_corner 17 16 "$i" 4 <turn16-17.txt; done
for i in 0 1 2 3 4 5; do ./fast_corner 17 24 "$i" 6 <turn24-17.txt; done
g++ -O3 -std=c++17 fast_corner_near.cpp -o fast_corner_near
# The supplied near24-geometries.txt is the set of 48 charge-compatible geometries.
g++ -O3 -std=c++17 fast_corner_targeted.cpp -o fast_corner_targeted
for n in 19 21 23; do ./fast_corner_targeted "$n" 24 0 1 <near24-geometries.txt; done
```
