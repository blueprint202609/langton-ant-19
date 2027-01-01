# Lean files for LANE-LAWS.md

- `GuardedColumn`, `PhysicalParity`, `CyclicRun`, `ColumnCertificate`, `FrozenGap`, `CyclicStripTheorem`, `DefectCharge`: lemmas for section 2.
- `BundlePortParity`: lemmas for section 4.

Compile each file to an `.olean` with Lean 4.9.0 in this order: GuardedColumn, ColumnCertificate, CyclicRun, FrozenGap, CyclicStripTheorem, PhysicalParity, DefectCharge, with `LEAN_PATH` containing this folder. The author compiled them at `--trust=0` on 1 January 2027. They were not compiled again for this addition, and `reproduce.sh` does not run them.
