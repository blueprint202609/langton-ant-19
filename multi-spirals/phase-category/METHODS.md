# Algorithms, tools and reproduction

## A. The two-layer search

The global phase graph is a small quotient of the physical situation: enumerate rotations, legal common translations and ordered port types; keep rank permutation, macroscopic winding and common phase voltage. Find closed paths with an r-cycle and winding +4. Missing transitions can be prioritized before any search for long literal words. The abstract tool tools/phase_category.py is a transparent reference, with a **bounded partial-winding** search; its "empty" result excludes only the given graph and winding bound. The geometric tool tools/R5_module_port_closure.py tests fixed modules and specified generation slips, with exact coordinate arithmetic, nonnegative wall growth and a chronology search. It is not a global history checker.

For a local transition, work with actual colour histories. Given a fixed prior trail, a column frontier step validates all retired read events and keeps only active history. For a finite generator catalogue, the complete reachable frontier graph recognizes a regular language with white prefix/suffix loops. Use exact type labels from the virtual-coordinate A/B cut, preserving start and final phases. The resulting relation can be joined to the output language of a preceding lane (or to the input language of a desired following lane). Untimed black/white counts and phase charges are filters, never enough to infer legality. Recover words and replay them on all integer rays.

## B. The free column-boundary search that supplied S12

The five-lap work used a complementary search that does not restrict the turn words to a catalogue. This description is from the successful project computation, not a claim that the older catalogue scripts in this folder generated the winning words.

1. Fix the R4 exchange of 104 and 71 turns and its 13-ray trail.
2. At a vertical column boundary, encode the sequence of crossing heights, **in passage order**, with entrance/exit direction and phase. The search limits the number of crossings of each boundary to 23, height width to 13 and total up/down excursion to 17. It does not impose an individual word-length cap.
3. Advance the column. Enumerate compatible local passages through cells, enforcing right on white, left on black and alternating revisits. Keep the boundary information required for exact past/future compatibility; merge equal states.
4. Run from both sides (the incoming and outgoing periodic walls) within the stated margins, joining equal boundary states. White-space allowances were increased to 10 and 24–30 columns on the two sides.
5. Preserve the output *set of trails* as a column automaton. Do not choose only one representative word or residual. Use that automaton as the input to the next lane. In the successful computation, the three followers produced 1,180, 1,288 and 74 output trails respectively. The third search reached roughly 65 million states and met the outgoing wall near column −29; the lower excursion budget 15 had failed in the tested range.
6. Fix an accepted final trail and reconstruct backwards, through follower 3, then 2, then 1. The recovered words of 160,304,342 turns form the breakthrough. The actual final full outer swap component is [in the published construction](../r5-five-laps/parts/outermost-swap.json).

This bounded local search must keep enough ordered crossing/connectivity information to ensure a single actual path; local flow or colour consistency alone is not sufficient. "No solution" is a finite model result only if enumeration completed. The free-search program is in [tools/free-search/](tools/free-search/), with the recorded trail sets and a short run that recovers the three follower words. The other tools below implement exact catalogue/frontier relation methods.

## C. Commands

From this directory:

    bash reproduce.sh
    bash reproduce.sh advanced
    bash reproduce.sh r5
    bash reproduce.sh lane-laws
    bash reproduce.sh free-search

Default: reference algebraic and charge tests; exact historical 617-word frontier closure and independently replayed transition certificate; Lean files if Lean 4.9.0 is installed. Set LEAN to the full path. The 24 main lemma sources and eight lane-laws files use only Lean/Init or local dependencies. The latter are built in dependency order, in a temporary directory. All output is ordinary local files; no remote service is required. The optional advanced example uses the expanded finite W catalogue, with exact typed factorization, to reconstruct a literal 23-ray -> 31-ray witness. It verifies that the words it emits are legal on all integer rays.

The lane-laws mode runs only the eight lane-laws Lean files. The free-search mode counts the three archived trail sets and reconstructs the three followers; see the [full-search wrapper](tools/free-search/README.md) for the much heavier fresh search and its status.

The r5 mode expects the repository's neighbouring r5-five-laps directory and compiles a separately written C++17 checker. It uses its xz board and formula (not its Python proof code).

## D. Tool index and data formats

| Tool | Input and purpose |
|---|---|
| phase_category.py | JSON object r, start, rotation, edges; each edge source,target,perm (0-based), rotation, affine=[twist,voltage]. Finds candidate closed phase path; cap/rotation bounds explicit. No assertion of physical module legality. |
| trail_relation.py | JSON start, finish, arcs=[source,input symbol,output symbol,dest]; exact synchronous product, preserves shared trail correlation. |
| charge_characters.py | Stored 16 weights x 4 and 128 potentials; exact local difference and generated image group test. |
| verify_module.py | Literal lane JSON x,y,heading,word,steps,exit; W/N in the NE wall convention. Symbolic affine read events on all integer rays. |
| R5_frontier_category.py / R5_frontier_verify_independent.py | Historical 617 concrete W words, fixed input trail; zero accepting states from complete closure. Separate direct reconstruction checks 45,658 full histories. |
| R5_shifted_phase_frontier{,_wide}.py | Two-object V/BA exact history transfer library, with support checks; configurable finite catalogue via R5_CATALOG; frontier width explicit. |
| R5_phase_min_generators_trie.py | Exact typed-generator factorization; set R5_CATALOG, R5_MIN_OUT. Writes JSON with retained arrows and factorizations. |
| R5_build_D98_accept.py | Construct complete all-phase input accept automaton for the expanded finite W catalogue under the support checks. This may be large. |
| R5_compose_output_language_resumable.py / R5_compose_input_preimage_resumable.py | Exact forward image and backward preimage of a trail language, checkpointed. Input is a GLOBAL NFA and phase-specific finish file; set PIN, POUT, FINAL_A (or settings in the script), OUT, R5_CATALOG, R5_MIN_GENERATORS and CAP. |
| R5_macro_language_intersection.py / R5_exact_literal_pair_macro.py | Exact language/macro product and literal pair reconstruction. The latter accepts the two finite coordinate masks in a JSON list. |
| R5_two_sided_transducer_compact.py | Joint searching between input/output language; compact packed state IDs and resumable checkpoint. Input two GLOBAL NFAs. Set MAXTIME/CAP, OUT and catalogue/minimum generator paths. |
| R5_nfa_reverse_only.py / R5_nfa_two_sided_reduce_fast.py | Phase-aware exact NFA quotient, requiring C++ helper R5_bisim_partition_fast compiled alongside. |
| R5_module_port_closure.py | Fixed-module integer coordinate closure and temporal rank transport; does not prove absence of nonlocal interference. |
| R5_four_quadrant_verify.py / R5_quadrant_seed.py / R5_left_gap_cone.py | Specified compound corner geometry and history/seed verification. Scope limited to the four-compound-corner model. |
| lane_laws.py / cyclic_run_check.py | Checks for LANE-LAWS.md: lane order, port parity, wall growth and erasers on the published five-lap parts and on random words; finite facts behind the cyclic-run theorem. |
| free-search/ | Free column-boundary search with sets of trails as input and output; see its README. |
| independent_r5.cpp | Independent all-generation check of the published R5 board and formula, plus finite replay. |

The bundled data with suffix .gz.b64 is a plain base64-encoded gzip stream to allow text-only GitHub upload. reproduce.sh unpacks it to the original filename. Input/output NFA format is GLOBAL n; four start-state rows (one per angular residue), one finish row, then for each state its next-column residue and four adjacency rows (symbols 0..3). Each row starts with the count followed by state IDs. For phase-labelled variants, .finish.json maps phase to accepting state IDs. The code verifies angular residue transitions. Missing or truncated states, uncompleted product, or time/size cap give no exclusion. Checkpoint files contain Python pickle; only load your own trusted local outputs, never an untrusted externally supplied checkpoint.

`data/outer-swap-with-three-followers.json` is an earlier exchange of 101 and 71 steps with three followers. It is not the 104/71-step exchange used in the published five-lap spiral; that one is in `tools/free-search/swap-three-west-followers.json` and in [the published construction](../r5-five-laps/parts/outermost-swap.json).

Reports in reports/ are dated historical experiments; new generators and the final R5 construction do not contradict those scoped exclusions. 
