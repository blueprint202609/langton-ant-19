# Lean files

Lean 4.33.0, core library only. `python3 build.py 12.5 4` compiles every module with `--trust=0`, replays it with `leanchecker`, and prints the axioms of the main theorems ([All.lean](All.lean)). It uses at most 12.5 GB and 4 processes. [results.csv](results.csv) has the SHA-256, time and peak memory of each module in our run. The comments are mostly in Japanese; theorem numbers are those of [../CLASSIFICATION.ja.md](../CLASSIFICATION.ja.md).

To check what is claimed, read the statements in `LangtonAnt/Overview.lean` and `Thm12/Overview.lean` with `Thm12/Statement.lean`, and the definitions they name. In these files `true` means black and left, `false` white and right.

| Text | Lean name | File |
|---|---|---|
| Theorem 3 | `growth_formula`, `theorem3`, `growth_values`, `different_tails` | [LangtonAnt/Overview.lean](LangtonAnt/Overview.lean) |
| Theorem 4 | `theorem4_rings`, `propositionB`, `theorem4_design`, `theorem4_values`, `no_symmetric_spiral` | same |
| Theorem 5 | `propositionA`, `propositionA_lap17`, `propositionA_lap14` | same |
| Theorem 6 | `ant_lower`, `ant_upper` | [NoMiddle.lean](NoMiddle.lean) |
| Theorem 7 | `lemma7_if`, `lemma7_only_if` | [Lemma7.lean](Lemma7.lean) |
| Theorem 12 | `theorem12`, `near_absorb`, `unbounded`, `hyp_satisfiable`, `spiral_sqrt` | [Thm12/Overview.lean](Thm12/Overview.lean) |
| Theorem 12, "initially white" is automatic for finite starts | `white_of_finite`, `theorem12_finite` | [Thm12x/White.lean](Thm12x/White.lean) |
| Proposition 9, finite facts only | `no_all_outward`, `no_all_far_inward`, `fact3`, `fact4`, `fact5a`, `fact5b` | [Ring1.lean](Ring1.lean) |
| Proposition 19, finite facts only | `before_band`, `odd_visits`, `only16`, `cand_complete`, `band_moves` | [Band.lean](Band.lean) |
| Proposition 13, arithmetic core only | `prop6_core` | [Prop6.lean](Prop6.lean) |
| Lemma 14, counting only | `lemma8`, `gap_steps` | [Lemma8.lean](Lemma8.lean) |
| Lemma 15, counting only | `pigeon`, `lemma9_core` | [Lemma9.lean](Lemma9.lean) |

Theorems 1 and 2 are in [../../reverse-orbit](../../reverse-orbit/), Theorems 16 and 17 in [../../highway-switch](../../highway-switch/), Claim 18 in [../../p-hardness](../../p-hardness/).

`Lemma7` to `Lemma9` and `Prop6` keep the numbers of [../notes/NO_MIDDLE.ja.md](../notes/NO_MIDDLE.ja.md). Seven modules (`Defs`, `Basic`, `Sym`, `Highway`, `Engine`, `Reverse`, `Cases`) and `Lock` are the same as in `reverse-orbit/`; they are repeated so that this folder builds by itself.
