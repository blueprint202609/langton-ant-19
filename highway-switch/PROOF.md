# A circuit-to-highway convergence reduction using the 19-cell spiral

> **Status.** This is a hand proof. Nobody else has reviewed it, and the construction
> below is **not** proven in Lean as a whole. P-hardness itself is proven in Lean in
> [../p-hardness](../p-hardness/), by another construction that does not use this one.
> For the proof below, Lean covers the two infinite outcomes of section 1,
> the register decoders of section 2, and four sample routes; [FORMALIZATION.md](FORMALIZATION.md)
> lists what is covered and what is missing. The circuit layout of Gajardo, Moreira and
> Goles is cited, not re-checked here.

## Claim and scope

For the standard finite-black-set Langton ant, consider the decision problem H: does the turn sequence eventually become the ordinary 104-step translating highway? The same reduction also works if H instead asks for eventual periodicity of the turn sequence with any positive period.

There is a logspace many-one reduction from the Boolean Circuit Value Problem to H, based on the published circuit layout of Gajardo, Moreira and Goles (GMG) and the Lean-verified 19-cell spiral of this repository. The construction below is a mathematical argument with independently replayed integer certificates; as a whole it is not a kernel-verified Lean theorem. The finite circuit layout itself is invoked from GMG rather than reimplemented in the replay script. No undecidability or P membership claim follows.

Sources:
- GMG, *Complexity of Langton's Ant*, §2–3 and Figs. 1, 4–8: https://arxiv.org/abs/nlin/0306022.
- The 19-cell Lean certificate [../Langton19.lean](../Langton19.lean).
  SHA-256 7dd75e1d8f744b92aeea8d4e9b5bdb20575aa481fbe9872bfa000d6cbe304967.

## 1. Shared exterior with two infinite outcomes

Use the coordinates of the pinned Lean source. For m>=4 let r=27+4m, Q=[-r,r]^2, j=m-1. Cut the certified 19-cell trajectory at
T=18745+4744j+256j(j-1)+4397+480j.
It is immediately after connector w7 in segment 14, zero-based read index 203. At the cut the ant is at (r−2,−r−1), facing south. Define B to be the black set at this cut with all points of Q removed. We permit an arbitrary black set inside Q.

**Spiral exit.** The pinned turn_lap theorem gives the future reads by an affine grammar. For a segment with parameters (a,w,px,py,hx,hy,sx,sy) put u=(-4hy,4hx). A read e in its V block is at e+k·s+i·u in lap k with 0<=i<a+k; connector reads are at e+k(s+u), where e is measured after a repetitions. The finite checks in verify_bridge.py prove:
- in every V strip of every later lap k>=m, the absolute perpendicular coordinate is at least 28+4k;
- for every fixed connector read of those laps one signed coordinate is at least 28+4k;
- remaining reads of w7 after index 203 of the cut have a signed coordinate >=32+4j, and the final segment >=33+4j.
As all these bounds exceed r, no future read lies in Q. Consequently the entire future from the south entry is the original nonperiodic spiral irrespective of interior colouring.

**Highway exit.** Start instead at (r,r+1), north. Relative to (r,r), the NE quadrant x>=0,y>=1 has precisely the following black points, independent of m:
(0,3),(0,4),(0,5),(0,6),(0,7),(1,1),(1,5),(1,6),(1,7),(2,1),(2,2),(2,3),(2,6),(3,1),(3,4),(3,5).
Proof: all original seed/prefix points have x<=34, and every read of lap k has x<=38+4k (maximize the repetition index along the x coordinate). Only k=m-2,m-1 can contribute. For repeated V reads reindex from the end maximizing the moving coordinate, so relative coordinates have nonpositive slopes both in m and in reverse repeat index. Checking m=4 and reverse repeat index zero therefore excludes all repeated reads in the quadrant. Connector relative slopes are likewise nonpositive. Exactly 72 qualifying connector reads occur at m=4, all with zero slopes (12 from segment 0 and 60 from segment 8, lap m-1). Their parity yields the displayed points.

The local NE state starts at (0,1), north. Its first 104 reads stay in x>=0,y>=1, ending at (2,3) north with translation D=(2,2). The 104-turn word is a cyclic shift of the blank-board highway. To certify eternity, let A,A' be the local initial and final black sets, and R be the union of forward rays q_i+nD, n>=0, over all first-block read points q_i. The exact finite symmetric difference A △ (A'−D) has 12 points, none in R. This is an inductive invariant: if the relative board at block j agrees with A on R, it makes the same reads and has the same odd-toggle set F=A△A'. For z in R, also z+D is in R, and relative board at block j+1 has colour (A△F)(z+D)=A(z). Thus all future blocks agree, and all their read points stay outside Q. No finite simulation cutoff is used to infer either infinite outcome.

## 2. Explicit output-register decoder

GMG's §2 construction uses a pair of horizontally adjacent cells for each one-bit register, with the final output at the bottom of the finite circuit. Output is written by toggling the pair from its initial false colour when necessary. We use one additional isolated Copy row (or two for orientation) to make the final register isolated at the lowest row, with the ant leaving the last row heading west. Such rows, their horizontal shifts and direction changes are part of the GMG layout. We can reserve the immediate left and right neighbours of the final pair to be unread in the circuit prefix: the pair is accessed without reading nearby cells of its register row, and the last Copy gate is isolated. Pad the left side of the final row by an ordinary path so its exit is strictly to the left of the whole circuit. This is a layout modification, not an appeal to reachability-classification of eventual behaviour.

Use R=white, L=black. If needed, reflect the GMG layout and exchange colours so its background is R; this is an exact conjugacy of the turning rule. If the output is then R for false and L for true, append a NOT gate so the original circuit value true gives an R register. All layout operations are computable without knowing the circuit outcome.

Translate the circuit so the final register is (a,0),(a+1,0), and choose x translation to make the ant's global invariant x+y+1_{vertical heading} even. This quantity is invariant modulo 2. All circuit reads are at y>=0. The output pair has two variant constant decoders, coordinates (u,v) in [0,h-1]^2, register at (1,h-1),(2,h-1), entry (0,2) heading east. All cells not listed are R, except the register pair which has the circuit output colour.

- h=4, fixed L cells (0,1),(3,2). R pair: 20 reads and exit (4,2) east. L pair: 32 reads and exit (4,0) east.
- h=5, fixed L cells (3,0),(4,0),(2,1),(0,2),(1,2),(2,2),(3,2),(1,3),(2,3),(0,4). R pair: 14 reads and exit (5,3) east. L pair: 22 reads and exit (5,1) east.

Both finite truth tables were replayed exactly. The only top-row reads are the pair plus the immediate right neighbour (h=4) or the immediate left neighbour (h=5); these are reserved by the final Copy row. Earlier circuit writes are irrelevant to the decoder except at the pair. Position decoder at translation (a−1,1−h); h=4 if a even and h=5 if a odd. The entry has even invariant, and the two exits are (a−1+h,−1) east for R and (a−1+h,−3) east for L. Their x coordinate is odd.

## 3. Uniform attachment to the two exterior exits

For words below, N/E/S/W denote the **direction of the next move**, not the turn. At each visited cell set its initial colour L or R so the prescribed 90-degree turn occurs. All these routing paths are simple and mutually disjoint outside the fixed decoder. A straight displacement by two in a chosen direction is a four-move dogleg, e.g. S,E,N,E translates two east while preserving east heading.

Circuit exit pose (X,Y) west can be arranged with X<=a−5, Y>=3, and X strictly less than every circuit read's x coordinate. Set decoder entry (e_x,e_y)=(a−1,3−h).
- If Y−1−e_y odd, first move SW (displacement -1,-1, heading remains west). Update X,Y accordingly.
- Move S, then repeat WSES until reaching y=e_y facing south. Turn E. Repeat SENE until the decoder entry is reached east-facing. The parity invariant makes these repetition counts integral. The south-going approach stays in the free left margin; the east-going approach stays below the circuit and to the left of the decoder until entry.

Choose r of the form 27+4m large enough to contain the whole circuit/adapter and margins, and r>=max(|X|+4,|a|+12,|Y|+4) for the approach. Let z=a−1+h (odd).
- From R exit (z,−1) east, repeat SENE to (r,−1), turn N, repeat WNEN to (r,r+1) north. 
- From L exit (z,−3) east, repeat SENE to (r−2,−3), turn S, repeat ESWS to (r−2,−r−1) south.
All repeat counts are nonnegative integers; r is odd. The upper and lower horizontal corridors use distinct y rows, their vertical arms run outside the right edge of the circuit. The lower arm doglegs east (so it does not retrace its incoming horizontal corridor). The only read outside Q is the next read at the selected port. Inside Q, both paths avoid all earlier circuit reads, apart from the decoder's intentional register read. The path from west to the decoder is disjoint from the output paths.

The code independently tests both decoder choices and both colours for m=4,5,8, plus many bounds and parity cases. Sample tests start at the circuit-exit pose with a correctly written register; the complete GMG gate engine is not reimplemented. Uniformity of the paths is established by the formulas, rather than extrapolated from the tests.

## 4. Logspace generation

Choose topologically listed Boolean circuits with assigned input as the standard P-complete source. Use the GMG finite circuit construction with Copy, NOT, AND, Duplicate and Cross gates; no circuit output value is evaluated by the transducer. If a staged representation is required, allocate fixed polynomial slots for all prior gate values; for each gate in topological order copy/duplicate the two named predecessor registers, route them by a deterministic adjacent-cross schedule, compute the gate and retain its value. Such a stage schedule is enumerable by rescanning the circuit and storing only gate, stage, and slot counters; it avoids needing to compute a topological sort or depths. The GMG drawings then use the polynomial rectangular row layout, with final Copy and (if needed) NOT stages as described above. Their gate tiles are constants and translation/rotation and row routing use logarithmic-sized coordinate counters.

All circuit bounds and the outlet and register positions are polynomially bounded and can be recomputed by rescanning the generator. Choose m polynomial so Q is sufficiently large. For each potential black coordinate in a polynomial bounding square (including B), compute its membership by the circuit generator and route formulas, or, outside Q, by parity of visits through time T to the given point. The prefix of length 18745 is a fixed finite constant; the subsequent O(m²) reads are enumerated by nested lap, segment, repetition, and word counters using logspace. Each coordinate needs only a parity bit while scanning the reads. Thus B is output without storing the full board. Enumerate the square once and emit the coordinates whose colours are L; this also eliminates duplicate coordinates. Recenter and rotate the board, if the input convention requires the ant to start at (0,0) facing north. All steps preserve finite support, polynomial size, and logarithmic workspace.

The circuit computes its assigned value within Q and then executes the reader and one of the two paths. Value true selects the R register and the proven highway; false selects L and the proven nonperiodic trajectory. Therefore CVP <=_L H. This is a conditional-on-the-established-GMG-construction mathematical reduction (whose interface is made explicit above), not a derivation of an entirely new circuit simulator. No upper bound for H or undecidability statement is made.

### Descriptive complexity formulation

Over ordered encodings of finite circuits with a truth assignment, this gives a uniform logarithmic-space transduction I with
  Value(C,assignment)=1 iff Highway(I(C,assignment)).
Using the usual ordered-structure characterization of logarithmic space by first-order logic with deterministic transitive closure, the output relation of I is expressible by an FO(DTC) interpretation on tuple-coded coordinates (or the corresponding ordered encoding). This does not assert that the interpretation is pure FO, or that Highway itself has an FO(DTC) definition.

## Reproduction

Run `python3 verify_bridge.py`; it reads `../Langton19.lean`. It checks the coefficient inequalities on every V/connector read, NE corner parity, the exact ray certificate, both decoder truth tables, and routing/traces. `receipt.json` is the retained run result. The Lean files of this folder are independent of this script.
