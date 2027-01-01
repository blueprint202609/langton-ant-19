# Verification index

## Fresh core check

Lean 4.9.0, commit 8f9843a4a5fe, --trust=0, stack 200000. Each of the 24 source files immediately under lean/ completed with exit status 0 in the clean build on 2 January 2027. R5PureVTail needed a larger recursion-depth option; with that option, the kernel accepted it. The statements and proof terms are unchanged. See lean-version.txt, core-status.txt, and fresh/*.log. The printed axioms are limited to propext, Classical.choice and Quot.sound (or none). No sorry, admit, native_decide, or added mathematical axiom occurs in those sources. These are lemma-level checks, not a fully formalized ant-dynamics proof.

Two expensive older concrete example files (R5PumpedDetour, R5PumpedProfile) are included under lean/historical. Their original January 1 logs report success; their fresh recheck was still running at publication preparation, so they are **not counted** in the 24-file clean build. Historical logs in this directory are supplied for provenance; run them separately if desired.

## Lane-laws checks

The eight new lane-laws sources were all kernel-checked on 1 January, and their bytes match the archived originals. [Original logs and source hashes](lane-laws-20270101/) distinguish these checks from the 24-file fresh core build above. They formalize the stated lemmas, not the full geometric lifting. Run `bash reproduce.sh lane-laws` to check them together.

## Fresh computational checks

- [free-search-recorded-20270102.log](free-search-recorded-20270102.log): all three recorded trail counts (1,180, 1,288, 74) and exact 160/304/342-step follower reconstruction. The full large free search was not rerun.

- charge-fresh.txt: 256 local pose-turn identities; four generated charge characters give order 256.
- phase-reference-fresh.txt: adjacent transpositions, abstract phase composition.
- relation-reference-fresh.txt: synchronous relation product control.
- frontier-617-fresh.log: 617 fixed W words, arbitrary finite composition, 24 white-side and 50 bounded-position states, completed, no accepting state.
- frontier-617-independent-fresh.log: separately rebuilt 45,658 full histories, 196 white arrows, 334 white-to-window arrows, 62 window arrows, zero terminal.
- literal-pair-fresh.log: expanded catalogue positive control, recovered a 300-step word transforming 23 rays into 31, passed independent all-ray replay.
- closure-r1-fresh.log and permanence-r1-fresh.log: actual fixed-module integer closure and four-quadrant certificate control.
- independent-r5-200.log: published five-lap board and formula separately checked; 257,864 exact representative rays, 2,826,281 black cells exactly, 200 generations / 954,548,000 steps. independent-r5-negative.log: one removed cell rejected.

Only completed, scoped runs support exclusions. Historical 617-word nonacceptance is superseded in broader search space, not contradicted by the final R5 example. The external third-party review of the R5 example is separate from these checks.

Fresh run on 2 January 2027: all eight files passed the new build entrypoint using Lean 4.9.0, commit 8f9843a4a5fe, `--trust=0`. See [fresh log](lane-laws-fresh-20270102.log).
