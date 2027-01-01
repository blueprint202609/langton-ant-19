# Definitions and precise scope of the results

## 1. Ant, coordinates and ports

Let the ant state be (x,y,h,B), where B is the set of black sites and h=0,1,2,3 denotes N,E,S,W. On a white site turn right, on a black site left, complement the colour, and move one step in the new heading. We encode right as R and left as L. The parity C=x+y+h mod 2 is invariant: both coordinate parity and heading parity change each move.

A **lane** is a finite turn word with specified entry and exit poses, embedded between periodic V walls. In the northeast frame, wall directions W,N correspond to ant headings N,E. Set u=x−y. For a family translated by (2,2) each generation, a ray is labelled (u,y mod 2); its events are ordered by decreasing y, then actual lane chronology, then time in a lane. Wall word

    V = RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR

has 32 steps, physical displacement (−4,0) in the W convention, and returns to its heading. Its eight ray-residue histories (u mod 4,y mod 2) start R, alternate, and finish L. See R5PureVTail.lean.

A port contains direction, ordered lanes, actual coordinates and phase. In a fixed heading normalize to C=0; use the common translation group preserving posture parity. For a W port of even u, phase is (u/2 mod 2,y mod 2), encoded by 2*(u/2 mod 2)+(y mod 2). For other headings use a rotated local frame. Do not mistake this for a quotient of arbitrary integer translations or forget the common translation parameter when lifting.

## 2. A typed path category and its labels

Given a specified set of local modules, form a graph whose objects are compatible phase ports (direction and ordered phase vector) and whose generating arrows retain their literal words, entry/exit spacing data, and chronological constraints. The **free path category** C_r has finite composable paths as arrows, concatenation as composition, and empty paths as identities. A generator that is certified individually is not automatically certified in every composite: the geometric/history lift must be verified. One may instead keep full boundary histories in the objects and compose genuine relations; this refined construction is described below.

Define:
- sigma(f) in S_r: map each incoming rank to its outgoing rank. For chronological f then g, sigma(g composed f)=sigma(g) sigma(f).
- w(f) in Z: macroscopic signed quarter turns of the wall, with L +1 and R −1. This is not the sum of the individual R/L turns inside a detour.
- A(f): common phase voltage, an affine action; associated displacement and gap constraints remain integral.

An outward-growing primitive r-lap candidate is a closed path with sigma an r-cycle and w=4, together with a consistent choice of integer geometry, read chronology, finite seed and permanent valid growth. The groupoid of formal inverses of arrows can be studied algebraically, but a formal inverse need not be a physical turn word. A closed path in the phase quotient is a **necessary screen**, not automatically an orbit.

**Adjacent swaps.** A product using each adjacent transposition (i,i+1), i=1,...,r−1 exactly once, in any order, is an r-cycle. More generally, transpositions on the edges of a tree, each used once, give a cycle on the vertices. Proof: repeatedly remove a leaf v; its unique transposition inserts v into the cycle on the smaller tree, regardless of the position of that factor (conjugating its neighbour by the factors preceding it). This is elementary group theory, not a new group theorem. The reference tool verifies the adjacent case for r=2,...,7.

**Monotone obstruction.** Let F map phase objects to an ordered set, nondecreasing along the given generators. A closed path must lie in one level set of F. If every generator staying in that level set fixes a common rank, the closed action fixes that rank. Consequently, for r>1 it cannot be an r-cycle. The Lean file R5CategoricalObstruction.lean proves this for arbitrary object and rank types (F into Nat), and the additive inequality for exceptional-edge budgets. If along edges s<=m+F(source)−F(target), summing on a closed path gives sum s<=sum m. This is useful for ruling out finite catalogues and for locating the missing edges. Old 24-type catalogue checks in R5ExactGroupoid and R5NeutralMonotone use particular generators and potentials. They do not apply to the later successful additional modules without rechecking hypotheses.

**Prime rank and commutators (algebraic observation).** If H<=S_p is transitive and nonabelian for prime p, [H,H] is nontrivial and normal, hence its orbits all have equal size and it acts transitively. Its order is divisible by p. The order of S_p contains only one factor p, so H/[H,H] has order coprime to p; every p-cycle in H lies in [H,H]. To use this for realizable paths, one still needs actual closed arrows at a common object and a positive relation neutral in rotation and other integer grades. In particular, if a,b have orders m,n in the rank image, a^m b^n and a b a^(m−1) b^(n−1) use the same multiset of closed arrows but the latter contributes a commutator. This is a way to preserve grades without assuming inverse arrows. It does not by itself prove a primitive spiral of any rank.

## 3. Common phase voltage

For phase pair a=(alpha,beta) in F_2^2 the quarter-turn action is T(a)=(alpha+beta,beta); T^2=I. A normalized phase action is (epsilon,v) acting by T^epsilon a+v. Thus the action group is F_2^2 semidirect C_2, of order eight (isomorphic to D_8, the dihedral group of a square). For chronological f then g,

    (epsilon_g, v_g) o (epsilon_f, v_f)
      = (epsilon_g+epsilon_f, T^epsilon_g v_f+v_g).

With trivial total twist, a fixed point exists iff the total voltage is zero. If a freely selectable common translation is inserted at a seam between a prefix and suffix with equal twists, exactly one voltage corrects the loop for every starting phase. This is a **phase** theorem, not an existence assertion for that physical translating module. R5PhaseVoltage.lean proves composition and unique correction.

## 4. Charge and exact colour order

For any finite completed ray history, R−L = b_out−b_in (white/black 0/1). For a legal history its reads must also alternate and start at b_in; equal counts alone are weaker. The exact integer ray equation is useful in SAT/flow relaxation and bidirectional filtering.

Weighted sums of these ray differences modulo 4 give port-potential invariants. The supplied basis in data/r5-residual-charge-basis.json, expressed initially in an old-fold coordinate frame, supplies four characters on u mod 8 and y mod 2 and their 128 pose potentials. tools/charge_characters.py checks the 256 one-step identities in the NE convention (128 parity-compatible residues and two turn choices) and that the weights generate all 256 elements of (Z/4)^4. These give necessary congruences, not sufficiency, and this check is not a proof of completeness of all possible invariants. R5PhaseChargeQuotient.lean verifies the explicit quotient by the diagonal-shift subgroup via Q(a,b,c,d)=(b−a,c+a,d+a) mod 4. The quotient is (Z/4)^3; the stated north/east neutrality conditions hold for that model.

## 5. Splicing and the history monoid

A history at a true cell is a word in the two reads R,L. It denotes a partial map on {0,1}; each read requires the named current colour and complements it. Composition gives exactly six possible partial actions: the identity, empty map, and four one-input-to-one-output maps. This monoid includes invalid histories and has a faithful action on colours. A nonempty legal cell history is determined by its first colour and length parity. Equal actions remain equal under adding any later cell history. R5CellHistoryMonoid.lean proves the table, associative law, append and future congruence. Preserve the ordering of **different** heights; merging merely because two events share a residue without respecting chronology is unsound.

Represent multiplicities of fully aligned read events by integer-valued functions on the event set. With a common middle V wall repeated k>=0 times, compose extended histories by H(A)+H(B)−H(common). At the repetition index n, the identity

    1[n>=0] + 1[n<k] − 1 = 1[0<=n<k]

justifies the subtraction (R5HistorySplice.lean). Formal subtraction is not time reversal. To use it on a physical word, poses and times must first be aligned.

## 6. Conditional finite frontier and inverse type

If each generator travels downward in u by at least 2 and its nonperiodic support is contained in [exit_u−3,entry_u+4], an active frontier is [current_u−3,current_u+4]. Older supports cannot be affected by future generators; after four positive generators the oldest earlier support lies above the new frontier. Therefore a finite fixed catalogue with bounded causal lookback gives a finite exact search modulo pure V tails and phase translations. This is a statement under the support/progress assumptions. R5HistorySplice and R5FiniteLookback certify the elementary inequalities; the Python tools check the concrete supports and construct reachable states. A larger catalogue or nonmonotone generator requires reconsidering the bound.

Reverse complement J(w)=reverse(w) with R/L swapped is the anti-operation on histories. Split V=A B with |A|=18, |B|=14. The two cut objects use virtual coordinate u−2*mode, where mode is 0 or 1. A is a zero-virtual-progress 0->1 bridge; B is a four-column-progress 1->0 bridge. J(V)=BA. The wrapped inverse I(w)=A J(w) B obeys I(I(w))=V w V and I(u V v)=I(v) I(u). In the two-object category, consecutive reverse-complement words at the intermediate cut can be used with no artificial V gap. R5PhaseShiftedInverse, R5InverseHistory, R5RayReversal and R5ShiftedPhaseFrontier give the algebraic identities and support lemmas. The shift-based inverse still requires compatible physical history. The 32-cut extension is only valid for a checked monotone subcategory; do not assume the eight-column bound in arbitrary cuts.

## 7. Relational semantics of trail languages

A colour column is a symbol 0..3 encoding the black bits of the two ray parities. A local lane induces a typed relation R contained in X x Y on input/output trail words, realized by a letter-to-letter finite transducer wherever the support lemmas apply. For a fixed input language L, R(L) is the existential image of L. If the next lane has relation S, the composed image is (S o R)(L). On every letter, synchronize R's output and S's input; project the shared output out only after forming the product transition. This does not lose correlations. A witness of a product run recovers compatible constituent words. R5TrailLanguageProduct.lean proves product exactness and associativity, R5InverseLanguage.lean gives the existential preimage, universal box adjunction, and exact pruning. R5MacroProduct.lean proves the exact batched transition image.

Typed accepting sets, initial phase and angular residue must survive quotients. A forward bisimulation respecting accepting sets preserves the language (R5LanguageBisimulation.lean); applying the same construction to the reversed machine preserves its reverse language and hence the original language. A removed generator can be replaced by an exact word with the same source and target, so generation is unchanged (R5TypedGeneratorReduction.lean).

Use Hamming distance on finite masks for target-guided searches; XOR translation is an isometry and weighted relation composition adds costs (R5WeightedTrailCategory.lean). Distance alone does not imply a realizable local repair.

## 8. Integer lifting and permanence

For a module i, rotate and translate its rank-indexed start/exit poses to a common physical frame. A seam to module j seeks positive integer lengths n_k and integer generation slips m_k satisfying

    T_j + P_j(k) + m_k G_j - (T_i + Q_i(k)) = n_k D,

where D is the physical 32-step wall displacement for the shared direction, G_i/G_j are module growth vectors, and k is the **outgoing rank** (apply the permutation first). Growth of that seam must be a nonnegative multiple of D. Chronological order must be transported consistently with the slips. Sum around the loop for the global coordinate congruence and solve real integer inequalities, not just residue tests. The supplied connector solves a stated fixed-module/single-slip model. A nonnegative seam can still intersect other parts.

Finally use the full chronological ray history in all quadrants, including each extending wall, and derive the finite initial colour set from the histories of negative generations. A finite reference-frame check and proofs of separation and periodic exterior tails establish all generations. The independent C++ verifier in tools/independent_r5.cpp implements this for the published five-lap formula. It verifies exact board equality, not just a long finite run. The proof is not currently an end-to-end Lean theorem.

All conclusions about missing words or edges are specific to the catalogue, phase class, boundary model and completion status used. Arbitrary-r existence remains open.
