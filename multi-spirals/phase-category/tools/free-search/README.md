# Free search over sets of trails

The program that found the three followers of the outermost exchange in the five-lap spiral. See METHODS.md, section B, for the method and LANE-LAWS.md, section 5, for the results.

    g++ -O3 -march=native -fopenmp -std=c++17 -w -o joint33 joint33.cpp
    python3 follow.py 3

`follow.py n` (n = 0 to 7) takes one of the eight recorded word sets, prescribes the trail that each follower has to leave, searches the follower freely and reads its word off. For n = 3 it returns the words of 160, 304 and 342 steps in about 20 seconds on three cores. Sets 0 and 2 were run as well, with the same outcome.

## Reproduction wrapper

Run `bash reproduce.sh recorded` for the three recorded trail counts and a fresh witness reconstruction using the actual free search. It uses a temporary directory, copies the source and input files, and requires Python 3 and a C++17 compiler with OpenMP. A failed or empty witness recovery stops with UNKNOWN. On 2 January 2027 the new recorded-mode run reproduced the three counts and all three exact 160/304/342-step words; [log](../../verification/free-search-recorded-20270102.log).

For a fresh full search, `bash reproduce.sh full` reconstructs the three successive search windows from the recorded automata (30..−18, 30..−24, 30..−30), merges roots between stages, compares the counts and canonical output automata with the records, and then recovers the witness. This full invocation is supplied for reproduction, but has not been rerun to completion for this update. Use `CAP` and `OMP_NUM_THREADS` to control resources. Its failure or capacity exhaustion is reported conservatively as UNKNOWN, not an exclusion.

## Calling joint33

    VB=1 EN=X EX=W TV=17 SAVE=out LAYDIR=tmp ./joint33 lanes right left "m,S" cap < trail.txt

| argument | meaning |
|---|---|
| lanes | number of lanes sent over the trail, one after another |
| right, left | extra columns on the entry side and on the exit side of the trail |
| m,S | at most m crossings of one column boundary, spread of their heights at most S |
| cap | largest number of states in one layer |
| trail.txt | the black rays, one "u (y mod 2)" per line |

| variable | meaning |
|---|---|
| EN, EX | entry and exit wall for each lane: W, N, X for both, or a digit 0 to 7 for one phase |
| TV | largest sum of the height differences between successive crossings |
| LOADD, SAVE | read and write a whole set of trails as a layered automaton |
| OUT, OUTL | file with the trail that lane number OUTL must leave |
| PATHS, PATHF | number of sample paths and the file they are added to; `rec.py` turns them into words |
| LAYDIR | existing directory for the temporary layers (default `lay`) |

Keep `VB=1`: every result quoted in LANE-LAWS.md was computed with it. The other variables in the source belong to experiments and are not documented here. A run that reaches `cap` or a packing limit proves nothing. The original exploratory executable can exit 0 on both failure and success: check the explicit completion marker and output files, and never interpret a return code alone as proof of nonexistence. The wrapper above requires a positive completion and matching records.

## Files

- `core-trail.txt`: the 13 rays left by the 104/71-step exchange.
- `trails/c17`, `d17`, `ee17`: the sets of trails after one, two and three W followers. First line: first column, last column, number of columns. Then for each column the number of states and, for each state, the next state for the four colours of the rays with y even (+1) and y odd (+2); −1 means none.
- `mergeroots.py in out`: merges the starting states, which makes the next follower faster, and prints the number of trails.
- `swap-three-west-followers.json`: the eight word sets. Headings are wall directions, as in the other part files.

The full sets need several gigabytes of temporary disk space.
