# Binary necklaces as Boolean words

A supplementary problem and proof in Lean 4.33.1 with Mathlib v4.33.1. We make no historical priority claim.

## Objects and main results

The inputs a, b, r are the number of ones, number of zeros and half the number of cyclic color changes. The main results assume 0 < r ≤ min(a,b). A word is a Boolean list. A primitive necklace is the quotient of valid words under list rotation. Reflection is reversal followed by a cyclic shift.

* `Bead.Necklace a b r` counts each primitive rotation class once.
* `Bead.Reflective a b r` restricts this quotient to words equal to a rotation of their reversal.
* `Bead.Axial a b r h` restricts it to words with a reflection fixing exactly h bead positions. At even length the possible values are 0 for a gap axis and 2 for a bead axis.
* `Bead.MirrorPair a b r` consists of two-element sets of distinct rotation classes exchanged by reversal.

`Bead.mirror_counts` identifies the exact integer quotients of the two Möbius sums with the numbers of reflective classes and distinct mirror pairs. `Bead.halving` and `Bead.unsigned_halving` compute the difference and total of the two axis counts after doubling every parameter. `Bead.axis_formulas` gives the two individual counts. `Bead.lower_bound`, `Bead.dominance`, `Bead.tie_iff` and `Bead.tie_one_counts` prove the inequality and classification. `Bead.example_counts` gives 304 classes with 24 mirrors, 140 distinct pairs, 16 bead axes and 8 gap axes at (8,8,4).

Start with the [mathematical note](NecklaceMirrors.md). The main Lean statements are in [BeadTheorems.lean](lean/BeadTheorems.lean). [RunNotes.md](RunNotes.md) describes the run encoding.

## Provenance

This is a separately posed problem about prescribed binary run totals, developed in this workspace. The argument uses standard positive composition counts, dihedral symmetries and Möbius inversion. The two doubling identities were derived in this work from the fixed-axis counts. We have not established their priority. The mathematical note gives a direct folded-path derivation. The Lean proof reaches the same doubled counts from the parity of reflection-fixed runs and a bijection to Boolean words.

## Reproduce the checks

From the extracted directory, use Lean 4.33.1 with the pinned Mathlib v4.33.1 and Python 3.9 or newer.

```sh
lake exe cache get
lake env python3 verify.py
python3 check.py
python3 axes.py
python3 mirror_check.py --compare .
```

If the cache is unavailable, use `lake build` to compile the imported modules from source. This was the method used locally. The verifier checks the source file digests in [sources.json](sources.json), uses a temporary build directory, disables automatic implicit variables, treats warnings as errors and runs the axiom audit followed by kernel replay for all 36 modules. The audit covers 57 declarations and permits only `propext`, `Classical.choice` and `Quot.sound`. See the [numerical results](checks.txt).

The three numerical programs compare direct enumeration to the formulas through length 16, verify 506 even-length parameter triples through length 22 and compare two formulas at 5,530 half-size triples. The Lean results apply at every feasible size.

## Reading the word-level proof

1. BeadBits counts changes including the closing edge, even for a two-bead circle. BeadDecode proves existence and uniqueness of a block decomposition after cutting at a one-run start.
2. BeadRotation proves that normalized cuts are precisely block cuts and that proper cuts preserve primitivity. BeadRuns converts cyclic length rows into lists. BeadQuotient constructs the primitive necklace equivalence and computes both color totals and the change count.
3. BeadReverse identifies reversal offsets. BeadAxis proves that the index map is i ↦ n−1−((i+k) mod n), counts its fixed positions and proves uniqueness of shift parity for primitive even-length words.
4. BeadTransport moves a fixed run to the beginning or end. Its length parity then agrees with the reflection offset parity. BeadCounts proves the resulting equivalences of reflection classes and axial classes.
5. BeadPairs reverses Boolean representatives and proves the equivalence of unordered pairs. BeadTheorems states the main formulas directly for the Boolean-list quotients.
