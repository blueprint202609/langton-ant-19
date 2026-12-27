# Necessary conditions for multilayer affine Langton spirals

Research note and reproducibility package, 2026-12-27 JST.

**Main result (conditional geometric theorem).** Within the isolated straight-wall affine model defined below, any finite number of parallel layers built from the known 32-turn word V must have pairwise transverse separation at least two lattice units. For r layers the transverse diameter is therefore at least 2(r−1). This is not a classification theorem for Langton's ant or an exclusion of r≥3 spirals. In particular r=3 requires diameter ≥4, r=4 requires ≥6.

**Further results.** An integer dual proves r≤9 for a particular catalogue of identity-corner charge profiles. Unknown corner paths can be synthesized through suffix-XOR equations on translation rays instead of prescribing their turn words. Exact positive controls come from two experimentally established local double-layer corner types. No feasible r≥3 corner or permanent r≥3 spiral was established by these searches.

## 1. Isolated affine wall model and geometric reduction

Write R=0 (white read, turn right), L=1 (black read, turn left). The ant flips each visited cell and moves one step after turning. Starting north at the origin, use

```
V = RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR
```

The 32 pre-read positions (p_x,p_y) and colors have displacement (−4,0) and the final heading is north. Their transverse coordinate satisfies −4 ≤ p_y ≤ 0.

Fix a finite list of layers i in chronological order, with origins (x_i,y_i) at group zero. The wall in group g≥0 is a repetition of V with its origin translated by (2g,2g): its pre-read cells are

```
(X,Y) = (x_i + 2g − 4j + p_x, y_i + 2g + p_y)
```

where 0≤j<a_i+g (a_i is a fixed integer; only sufficiently large g is relevant). The same argument allows more generally a_i+e_i g repetitions for integral e_i≥1. Within each group all appearances are in the fixed layer order and repetitions and phases are chronological. **Isolation hypothesis:** for each of the eight classes (Y mod 2, (X−Y) mod 4), there exist arbitrarily large Y with bounded X in that class at which no other portions of the orbit contribute reads, including earlier transients, other sides, or corners. Equivalently, the eventual straight interior realizes the complete event list below starting from a white cell, with no intervening extra reads. This hypothesis must be established for a proposed global orbit. It is not being deduced from the general spiral classification conjectures.

For fixed (X,Y) and a given layer/phase, the only possible lift is

```
g = (Y−y_i−p_y)/2
j = (x_i+2g+p_x−X)/4.
```

It is integral exactly when Y ≡ y_i+p_y (mod 2) and X−Y ≡ x_i−y_i+p_x−p_y (mod 4). As Y tends to infinity with X bounded, g grows as Y/2 and j as Y/4. Thus all these finitely many lifts eventually satisfy g≥0 and 0≤j<a_i+e_i g, and no other lifts occur. At any one cell their chronological order is lexicographic in (−y_i−p_y, i, p_x, phase): the first key compares groups, the second layers within a group, and the third repetitions within one layer and group, since j increases with p_x. A finite initial black support lies outside sufficiently distant samples. The read colors therefore start at white and alternate in every one of the eight classes. This supplies an exact necessary local test for arbitrarily far straight interiors, not just a finite simulation.

## 2. Finite automaton with no layer-count cutoff

Set the phase a_i = (x_i−y_i) mod 4. For age a=0,…,4, phase p=0,…,3, and residue h=0,…,3 let W(a,p,h) be the list of colors of the V phases satisfying p_y=−a and (p+p_x−p_y) mod 4=h, sorted by (p_x, phase index).

Scan horizontal template heights H from largest to smallest. At any such height a state consists of H mod 2, eight next-expected-color bits, the chronological list A of previous layers with ages y_i−H between 1 and 4, and a flag D recording whether two layer heights have distance 0 or 1. The initial state, after translation of the maximum height, is (0, white×8, empty, false). At H, insert n new age-zero layers of arbitrary phases and at arbitrary ranks preserving the relative order of A. For each h, concatenate W for all active layers and demand alternation starting with bit (H mod 2,h). Update the four bits and age surviving layers, discarding ages 4 after reading them. Set D if n≥2 or if n≥1 and an old age-one layer exists.

The possibly unbounded n has a provable finite bound. Define signed charge Q(w)=#R−#L. An alternating word starting with bit b has Q≤1−b. The top row of every new wall contributes +2 across the four residues. Write C_old for the total charge of the old layers at this height and b_h for the four starting bits. Necessarily

```
2n + C_old ≤ Σ_h (1−b_h),
n ≤ floor((Σ_h (1−b_h)−C_old)/2).
```

Hence enumerating all n below this dynamic ceiling and all interleavings is complete, without assuming a priori that r is small.

Directly from the 32-turn trace, each full layer has zero charge separately in each of the eight residue classes. It has an even number of reads in each class. Its row charges are (2,4,0,−4,−2) from top to bottom. If the active list becomes empty after a height, a complete cluster has been scanned, and its expected bits reset to white. Clusters with height gaps larger than four can thus be examined independently, renormalizing the top parity each time. If any close pair exists, the cluster containing it finishes with D=true and all expected bits white.

Exhaustion of the reachable-state graph gives:

| quantity | count |
|---|---:|
| reachable states | 121 |
| valid transitions (including terminating edges, counted with multiplicity) | 248 |
| states having D=true | 40 |
| accepting terminating edges with D=false | 8 |
| accepting terminating edges with D=true | 0 |
| greatest active-list size | 3 |
| greatest new-layer ceiling in all reachable states | 2 |

Thus no close pair is possible; then sorting the r heights proves the transverse diameter bound for every finite r. This graph is a finite certificate; `checks/audit_strip.py` rebuilds it independently directly from V with the dynamic bound and **no hard cap**, and checks equality of all 121 states. The original certificate's conservative cutoff condition (≤4) is checked in Lean.

## 3. Corner charge and interface compatibility

For a corner reference region translated by U=(−2,2) each group, write cells uniquely as

```
q(k,p,z) = (p−2z, k−p+2z),  k=x+y, p=x mod 2, z=(p−x)/2.
```

Fix a ray (k,p). In the model, the incoming arm is a sequence of V copies at P+(4j,0), j≥1, the corner is a finite turn word from P to Q changing heading north to west, and the outgoing arm is the 270-degree clockwise rotation of V at Q+(0,−4j), j≥0. All components translate by gU. For each pre-read template phase in an arm there is at most one incoming/outgoing index and group reading the base point q(k,p,0), obtained by solving the two linear coordinates subject to the arm-index bound. For a corner phase at lift z there is exactly one group −z reading the base point. Ordering visits by (group, layer, part, repeat, phase), where parts are incoming/finite/outgoing, gives the chronological color word. For the isolated local geometry this permits an exact finite test on each ray. Beyond the finite range of corner and arm-end diagonals, arm-only event sequences have repeating order and colors modulo four in k: when k changes by four, all group indices of an incoming tail shift by +2, and those of an outgoing tail do not change; only one family of tails remains at each end. Thus boundary residues suffice for these tails (this reduction still assumes an isolated corner model). No global orbit completeness is inferred solely from local tests.

Define the signed color charge on a ray as white reads minus black reads. The rays' visit lists beginning white and alternating imply Q_total(k,p) ∈ {0,1}. Each fixed component contributes additively. Alignment of a horizontal arm with the previous or next rotated corner requires agreement of the relative transverse offsets and relative longitudinal coordinates modulo four. A convenient input interface is I=((y_i−y_0, (x_i−x_0) mod4))_i; output from Q_i=(u_i,v_i) is O= (−(u_i−u_0),(v_i−v_0) mod4)_i. The rotation and variable integer wall lengths imply O=I_next. Four successive corner joins must close with the chronological layer shift and the last layer's group translation, rather than requiring four identical identity corners. "Identity" refers only to I=O.

## 4. Exact integer dual on a specified identity-corner catalogue

The finite source catalogue consists of 5,593 finite corner words, with two canonical parity placements each (11,186 profiles). For a word whose displacement is (dx,dy), the canonical start/end are P=(−dx−p,p), Q=(−p,dy+p), p∈{0,1}, and λ=(dx+dy+2p) mod 4. The archived `charges.py` computes each charge vector by summing the finite corner reads and the uniquely lifted arm reads. The tails have zero charge; their four boundary residues are checked. This is a **particular canonical profile catalogue**, not all possible displacements, corners, translations, nonidentity interfaces, or arbitrary spirals.

In λ=1, for every one of the 5,593 allowed profiles C_i, the archived 74 integer weights w(k,p) satisfy

```
Σ w(k,p) C_i(k,p) ≥ 998,
Σ max(w(k,p),0) = 9674.
```

If a composition of r profiles has total ray charges in {0,1}, then 998r ≤ Σ w C_total ≤9674. Consequently r≤9. The λ=3 variant follows by exchanging the parity coordinate; the exchange is verified for every profile. The dual is independent of the floating-point linear-program solution that generated the weights. `checks/audit_dual.py` checks the inequalities directly in integers, including both parity classes. It does not establish that every composition with r≤9 is feasible.

Historical search logs in the source archives report 675 unordered charge-compatible triples among identity-corner words, and 4,050 chronological order cases rejected by both SMT and an exact threshold-interval method. In a reduced catalogue containing 336 words found in the compatible triple search, HiGHS reports infeasible for r=4…9; the full-catalogue integer MILP runs reported time limits. Other finite nonidentity and layer-insertion searches rejected their tested cases. Solver-reported UNSAT, MILP infeasible, and time-limit UNKNOWN are kept distinct. None of these is a global prohibition on r≥3; their full solver computations have not been re-run or kernel-certified here.

## 5. Suffix-XOR formulation for unknown corners

For each unknown finite corner i define Z_i(k,p,z)∈GF(2) as its odd visit footprint at the reference lift z. Set S_i(k,p,t)= XOR_{z≥t} Z_i(k,p,z). This suffix vanishes above the finite support; consecutive values recover Z_i(t)=S_i(t) XOR S_i(t+1).

A known event at group g and layer/part (j,b) reading the base ray point is preceded by unknown corner i's translated visit at lift z exactly when −z<g, or −z=g and (i,1)<(j,b). By integer arithmetic its contribution is S_i(−g+e), with e=0 if (i,1)<(j,b), otherwise e=1. Thus the XOR of these suffixes over all unknown corners must equal the known event's required color XOR the parity of earlier known events. No unknown turn word is assumed, only its finite support and, if being solved in a box, the specified candidate box.

At the unknown corner's own reference cell of lift z, prior known reads determine background C. Contributions of another unknown layer i are S_i(z) if i is earlier in that group and S_i(z+1) otherwise. Its own earlier-group contribution is S_j(z+1), and the parity at the end of its execution is S_j(z). This makes pre- and post-execution color constraints share the same suffix variables. A candidate succeeds only if an actual path from the prescribed initial pose reads the prescribed colors, arrives at the prescribed final pose, and realizes exactly the odd footprint; GF(2) feasibility alone is not enough.

Placing two adjacent footprint flips at lifts k and k+1 changes just S(k+1), giving a local control variable. Also, horizontal/vertical moves alternate, so the four coordinate parity classes follow a fixed cycle. The parity of the total visits to class j is (floor(L/4)+[j<L mod4]) mod2 when numbered by this cycle for an L-step path. XORing with the first class eliminates the full-cycle term, producing three relative parity constraints.

**Replayed positive controls.** For the two local double-layer corner types in the archived `double-beam.json`, the four paths of lengths 2,899, 2,119, 1,641 and 481 were reconstructed from their actual odd footprints. Both corner-family and straight-arm local tests passed. Simultaneous two-unknown-corner constraints were checked on the second type (10,005 suffix variables, 220 independent pin equations). These are exact local replay controls, not successful free search or new globally-certified r≥3 orbits.

**Negative and unresolved experiments (historical logs).** Among 19,456 sampled one-unknown geometries, 4,324 failed straight tests, 13,447 had incompatible known-event XOR conditions, 1,674 were outside the tested box bound, and 11 passed the finite XOR test. One-unknown bounded SAT: 201 cases (91 UNSAT, 85 UNKNOWN, 25 geometric exclusions). Three unknown layers: 898 compact geometries, 640 linear-XOR-feasible, 258 inconsistent; additional parity constraints excluded seven; two bounded SAT formulations report respectively 295 UNSAT/227 UNKNOWN/18 geometric exclusions and 281 UNSAT/163 UNKNOWN/36 exclusions. Four unknown layers: 702 geometries, 240 linear-XOR-feasible and 462 inconsistent; 144 SAT conditions, 96 UNSAT/38 UNKNOWN/10 geometric exclusions. No SAT path was reported in those batches. In stacking the two known double-layer types, the 5,608 tested relative placements (diagonal shift −350…350, parity shift 0/1, free longitudinal group phase) gave 4,232 charge conflicts and 1,376 necessary terminal-order conflicts, all rejected in this prescribed family. The last event of an alternating nonempty white-start odd-charge block must be white; that of a white-start zero-charge block is black. These are local model restrictions. UNKNOWN cases and wider geometries remain open.

## 6. Formalization and trust boundary

Lean 4.35.0, standard library only, checked with `--trust=0`:

- `Charge.lean`: alternating-list charge bounds, concatenation additivity, modular wall alignment, scalar integer dual inequality.
- `StripCertificate.lean`: finite transition closure, reachability closure, no reachable dense accepting transition. Uses `decide +kernel`, not a solver result admitted as an axiom.
- **New `StripGeometry.lean`**: reconstructs the actual V path and all 80 word-table entries; verifies row supply, eight-class charge balance, congruences, unrestricted integer lift and uniqueness, group/repetition order, arbitrary chronological layer insertion, charge ceiling completeness, and inclusion of every valid nonidle row in the verified reachable-state graph (`valid_row_closed`). No fixed layer cap is assumed in that lemma. Its axioms audit uses only propext, Classical.choice and Quot.sound.
- `Suffix.lean` and `LastCharge.lean`: integer time threshold, suffix/terminal XOR identities, dipole operation, four-class relative parity, terminal-color charge identity.

The infinite-orbit isolation hypothesis, large-Y clipping argument, global correspondence from a layer list to an entire height scan, and global four-corner consistency are mathematical arguments/obligations, not a fully formalized global theorem. The archived corner catalogue and dual integer check have Python verification, with generic scalar dual lemma in Lean; the large catalogue itself is not yet reflected in Lean. No claim is made that the SAT/SMT results are all kernel checked. The open target is to construct a globally isolated cyclic r≥3 model (or prove a genuinely complete exclusion), possibly allowing long repairs spanning a corner and adjacent side.

## Provenance and reproducibility

The original research data are represented here by the exact 5,593 accepted catalogue words (gzip), the integer dual, the strip-state certificate, and the two-layer control sequence. The original 11,186-profile JSON is regenerated byte-for-byte and checked by its SHA-256. Only inputs relevant to these checks are included; historical solver batch counts above are reported as experiments, not as fully reproduced proofs. Historical archive digests are retained separately.

The wall and two-layer sequence follow [Benjamin Gundersen's MIT-licensed double-spiral construction](https://github.com/404RubberDuck/langton-ant-research/tree/619c3193a6d0965a8d3f2414e0a1348cce75ced7/two-lap-spiral); see the license in the sibling double-6654 folder. See also [the research discussion](https://github.com/nasqret/langton/issues/1). No authorship of external wall discoveries or original counterexamples is claimed.

Run `bash run.sh /path/to/lean` (Lean 4.35.0; Python 3.10+; gzip; libz3.so.4 imported by historical helper modules, though these checks do not call the solver). It repeats the strip and dual checks, reconstructs the full catalogue, verifies its original SHA-256, replays the local positive controls, and compiles five Lean files from scratch. Logs from the original audit are retained with their original names. The global existence or impossibility of r≥3 remains open.
