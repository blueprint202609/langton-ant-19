# Original lane-laws kernel checks

Recovered from the project's saved 1 January 2027 archives:
- r5-cyclic-run-theorem-20270101.zip, 05:25 JST: seven core files GuardedColumn, ColumnCertificate, CyclicRun, FrozenGap, PhysicalParity, CyclicStripTheorem, DefectCharge. The original summary records all seven checked with Lean 4.9.0 (8f9843a4a5fe), --trust=0, standard axioms only.
- r5-mixed-bundle-port-parity-20270101.zip, 06:23 JST: BundlePortParity, 9.759 seconds; the log prints no nonstandard axioms.

On 2 January all eight source files were compared byte for byte with the archived versions: 8/8 exact. The checksums in source-sha256.txt identify these sources. Logs are copies of the original records; the optional large separate finite-catalogue enumeration was not complete at the original checkpoint and is not needed for the generic lemmas. This is not a formal proof of the complete R5 orbit.
