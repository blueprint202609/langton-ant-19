# Lean files for LANE-LAWS.md

- `GuardedColumn`, `PhysicalParity`, `CyclicRun`, `ColumnCertificate`, `FrozenGap`, `CyclicStripTheorem`, `DefectCharge`: lemmas for section 2.
- `BundlePortParity`: lemmas for section 4.

Compile each file to an `.olean` with Lean 4.9.0 in this order: GuardedColumn, ColumnCertificate, CyclicRun, FrozenGap, CyclicStripTheorem, PhysicalParity, DefectCharge, with `LEAN_PATH` containing this folder. The author compiled them at `--trust=0` on 1 January 2027. All eight published source files were matched byte for byte to the original checked archives on 2 January. [Original logs and source hashes](../../verification/lane-laws-20270101/) are included. Run `bash build.sh` here, or `bash reproduce.sh lane-laws` from the phase-category root; this includes the standalone BundlePortParity file.

Fresh run on 2 January 2027: all eight files passed the new build entrypoint using Lean 4.9.0, commit 8f9843a4a5fe, `--trust=0`. See [fresh log](../../verification/lane-laws-fresh-20270102.log).
