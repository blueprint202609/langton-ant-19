# Langton highway convergence: Lean bridge

## Verification scope

This supplement formalizes the shared finite exterior, both infinite outcomes,
four constant register decoders, and the logical composition with any finite
circuit-and-routing prefix satisfying the specified interface. It uses the
unchanged public 19-cell certificate as a dependency.

- Source: [../Langton19.lean](../Langton19.lean), unchanged since commit 8d2e5c2.
- SHA-256: 7dd75e1d8f744b92aeea8d4e9b5bdb20575aa481fbe9872bfa000d6cbe304967
- Lean 4.33.0, commit d8b18978322de05a8f3dba51ef03cf5461676c17.
- No Mathlib is needed. Compile with `--trust=0 -j1 -s262144`.
- Finite certificate checks use `decide +kernel`, not `native_decide`.
- The theorem dependency audit uses `#print axioms` (Audit.lean).
- `Highway` means eventual 104-periodicity of the turn sequence;
  `EventuallyPeriodic` permits every strictly positive turn period.
  In the constructed YES branch the direction repeats and the position
  advances by (2,2) every 104 moves (not merely a repeating loop).
  Identifying the word with a cyclic rotation of the empty-board highway
  is independently checked in verify_bridge.py, not formalized here.

## Principal new theorems

| Theorem | Unconditional conclusion / premise |
|---|---|
| same_finite_board_two_outcomes | For every n>=0, radius r=43+4n, and every interior coloring, a common finite board with the two entry poses exists. North has 104-periodic turns, south has no eventual period. |
| south_avoids_square | Every south-branch read is outside the square, for every future time. |
| north_block_pose | At every block k, position is (r+2k,r+1+2k), direction north. |
| decoder4R_any / decoder4L_any / decoder5R_any / decoder5L_any | Four exact register decoding paths on any board agreeing inside the respective square. |
| routed_prefix_switch | If a finite prefix preserves the exterior and reaches the selected entry pose, eventual 104-periodicity iff the computed bit is true. |
| routed_periodicity_switch | Same hypothesis, eventual periodicity of any positive period iff bit true. |
| route_certificate_finite | Finite Boolean turn-consistency and footprint checks, plus exterior and endpoint hypotheses, imply both equivalences. |
| attachLocal_replay | Local route is sufficient; adjoining the certified exterior gives the desired infinite outcome. |
| route4R_result / route4L_result / route5R_result / route5L_result | Full concrete approach-decoder-exit route at r=43, all four cases, including both infinite outcomes, with finite board support. |

Supporting modules:
- BridgeCore: semantic agreement, prefix transfer, verified finite replay.
- Highway: ray invariant and induction over all blocks.
- Spiral, Cut, Tail: affine lap bounds and all future reads outside the square.
- North, NEEvents, Shared: derive exact 16-cell corner from the original
  spiral for every radius, with finite coefficient and parity checks.
- FiniteBoard: finite support, two outcomes on the same board.
- Translation: explicit block displacement and protected south trajectory.
- RoutingInterface, RouteCertificate: exact conditional composition with a finite prefix.
- RouteSamples: four concrete complete route certificates at radius 43.
  `generate_samples.py` reconstructs the Lean source; the generated proof
  is checked independently by the kernel. These examples begin at the
  circuit exit with the register already written, not at a circuit input.

## Remaining proof obligations for fully formalized P-hardness

Added later: [../p-hardness](../p-hardness/) proves P-hardness in Lean with a
different spiral, circuit layout and wiring. The list below is about completing
the construction of this folder and PROOF.md, and it is unchanged.

The results above are genuine unbounded semantic theorems. They are not
a kernel proof of P-hardness. The following portions of PROOF.md remain
outside the Lean theorem closure:

1. A fully formal Boolean Circuit Value Problem and complexity reduction
   model, including an independently checked P-completeness theorem.
2. Uniform gate and row compiler for Gajardo–Moreira–Goles, proving output
   correctness, isolation of the output register, and freedom of corridors.
3. Uniform routing construction for all circuit sizes and both output bits
   satisfying route_certificate_finite, beyond any concrete replay.
4. A logspace transducer with proven output length and workspace bound,
   including exterior generation and coordinate normalization.
5. If required as part of the exact target language, identify the verified
   104-turn word with the empty-board highway modulo cyclic shift in Lean.

No unproved theorem is inserted as an axiom or as a placeholder in the Lean
files. These obligations are intentionally external to their dependency
closure. PROOF.md is the earlier paper proof, not a claim of fully verified
complexity theory.

## Build

With `lean` and `leanchecker` of Lean 4.33.0 on the PATH, `./build.sh` compiles
`../Langton19.lean` and the 14 modules of this folder, replays each of them with
`leanchecker`, and prints the axioms of the theorems above.

The integer replay needs only Python 3: `python3 verify_bridge.py`.
`python3 generate_samples.py` regenerates RouteSamples.lean.
