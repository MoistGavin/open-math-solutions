# A403164 with exact counts of fixed points and 3-cycles

The written proof and Lean formalization prove [OEIS A403164](https://oeis.org/A403164) for every size, including the empty permutation. The companion gives the exact joint counts of 3-cycles and fixed points, along with their limiting probabilities for even and odd sizes. [BBBOYRE’s earlier proof](https://github.com/BBBOYRE/oeis-lean-proofs/tree/7ee52867d635dba5fd353c647720a2553eb3d89f) of the generating function also describes the split by 3-cycles. The additional question studied here is the joint distribution with fixed points. We make no priority claim.

## Start here

* [The companion](A403164Companion.md) states both probability tables, gives exact recurrences, derives the split by fixed points and proves convergence.
* [JointCounts.lean](lean/JointCounts.lean) gives the exact split in the two positive classes. [FixedInvolutions.lean](lean/FixedInvolutions.lean) gives the split with no 3-cycles. [JointLimits.lean](lean/JointLimits.lean) proves the two tables in `IncCycles.Stats.even_law` and `IncCycles.Stats.odd_law`. All omitted entries vanish by `IncCycles.Stats.joint_support`.

* [The complete counting argument](A403164.md) gives the decomposition, two placement sums, generating functions and a direct ballot bijection for the involution term. Its source is [A403164.md](A403164.md).
* [OEIS403164.lean](lean/OEIS403164.lean) finishes the proof. The theorem `IncCycles.OEIS_A403164` has no assumptions. It states the coefficient identity for the combinatorial count, the normalized square root and the literal quotient from the source entry. The quotient is interpreted in the fraction field of integer formal power series. The resulting element is in the power series ring.
* [CycleReading.lean](lean/CycleReading.lean) defines `oeisCount` as the cardinality of a subtype of permutations of `Fin n`. The cycle is read from its minimum up to its return. The theorem `increasing_iff` proves equivalence to the descent test used inside the proof. The ordered set is indexed from zero, so adding one to all labels gives the usual indexing from 1 to n.
* [A403164.lean](lean/A403164.lean) gives the integral identity after clearing the denominators, proves uniqueness of the root and series, and records the refinement by number of increasing triangles.
* [Audit.lean](Audit.lean) prints the types and axiom dependencies of the main results. The whitelist is `propext`, `Classical.choice` and `Quot.sound`.

## How the proof fits together

1. Avoidance and CycleStructure bound cycle lengths and establish the relative order and maximum number of increasing 3-cycles. InvolutionCount partitions the actual permutation count by this number. ReverseSets, InvolutionSets, BallotEncoding and BallotCount prove the zero-triangle count via a ballot path bijection.
2. GridCertificate verifies the finite tables, the witnesses for decreasing cells and the covering lists. GridProof proves necessity and sufficiency in a framed permutation. Frames obtains such frames from the actual cycle labels. Roles, Layouts, LabelCycles and LabelUnique assign each remaining position a role and prove that each permutation admits exactly one layout.
3. Corner, CornerCount and CornerSeries give explicit deletion and insertion bijections, the ballot number and the Catalan power series for each corner. Shape recovers sizes from each layout. CornerPerm, CornerTracks, Wiring, LocalEquiv and LocalCount construct the bijection between fillings of a valid layout and actual corner diagrams. Its name is `IncCycles.Placement.placementEquiv`.
4. RowOrder, Slots, Interleave and LayoutFactors give the binomial factors via independent subset choices. LayoutSum and BoxSum sum over all shapes with every parameter bounded by the permutation size. PlacementCounts proves `IncCycles.Placement.class_one` and `class_two` for all n. These discharge **both** hypotheses of the intermediate theorem `IncCycles.Series.from_placements`.
5. SeriesTools, Central, NegBinomial, ShapeSeries and AssemblySeries translate the finite sums into integer power series, with all geometric expansions justified degree by degree. SeriesReduction does the final algebra. The specialization and literal statement are in the two concluding files linked above.

6. SecondDiff and ParityRecurrence derive the integer second differences and prove strict convexity. In Lean, `diff g n` ends at index `n+2`. The written recurrence uses the last index as its argument. RatioLimits proves the convergence step. ClassLimits and TriangleLaw derive the separate limits and the probability law for 3-cycles.
7. FixedCells, FixedInvolutions and FixedModels determine all fixed positions. FreeDiagonal adds one point to an unshared diagonal and proves the recurrence for its even lengths. JointCounts proves that the exact cases exhaust the distribution. FreeLimits and JointLimits finish the joint probability law.

## Reproduce

Run the following commands from the extracted directory with Lean 4.33.1 and Python 3.9 or newer. The Mathlib v4.33.1 revision resolves to `0df444a360eaa60ab8c11dca51a86af692955474`. The toolchain, Lake manifest and dependency revision match [the reference repository](https://github.com/MoistGavin/open-math-solutions/tree/290a8c4bb67692c199cf6ec5e267739a70bf8f47).

```sh
lake exe cache get
lake env python3 verify.py
python3 check_403164.py b403164.txt 15
python3 check_rates.py 15
```

When the binary cache is unavailable, build the imported dependencies from source with `lake build`. The recorded local run used source-built Mathlib. The verifier checks the digests in [sources.json](sources.json), compiles the 51 modules from source in a temporary directory, treats warnings as errors, disables automatic implicit arguments, checks 144 axiom reports and replays all modules with `leanchecker`.

The Python program generates all 123-avoiding permutations independently of the proof, reads their cycles, and compares the exact sets to three separate decoders. It checks that each decoded permutation appears once. The [independent check](checks.txt) reaches size 15, compares both placement sums through size 41, checks the conjectural series through size 150 and matches every listed table value.

The [companion check](check_rates.py) compares the row recurrences to independent series calculations through size 180, enumerates all 123-avoiders through size 15 to verify the joint counts, and calculates the distributions at sizes 9,999 and 10,000 with exact integers. The [numerical comparison](rates.txt) reports rounded frequencies. The limiting claims follow from the Lean theorems.

## Source and scope

Ayman Sulaiman Al Adawi's [11 December 2026 source snapshot](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403164.seq) states the generating function as conjectural and observes the bound of three on increasing cycle lengths. The included [b-file](https://oeis.org/A403164/b403164.txt) is Al Adawi's OEIS table, accessed 12 December 2026. The table is credited to Ayman Sulaiman Al Adawi and The OEIS Foundation Inc. under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). See [OEIS licensing terms](https://oeis.org/wiki/Legal_Documents). The classical 123-avoiding involution count is attributed in the note. Its proof here is self-contained. These checks establish the mathematical identity. Historical priority and peer review remain open.
