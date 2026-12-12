# Counting primitive necklaces from run lengths

Proof notes for Lean 4.33.1 and Mathlib v4.33.1. The proofs count finite objects. They make no claim about historical priority.

## Main results

For positive `r ≤ a` and `r ≤ b`, each indexed tuple has `r` one-runs of total length `a` and `r` zero-runs of total length `b`. The zero-run at index `i` follows the one-run at index `i`. In the Lean code, a tuple has type `Run.Runs r a b`. Counting functions take arguments in the order `a b r`.

The counting results use the following definitions.

| Name | Meaning |
| --- | --- |
| `Run.M` | Number of primitive classes under rotation |
| `Run.L` | Number of primitive classes admitting a reflection |
| `Run.pairs` | Number of unordered pairs of distinct classes interchanged by reversal |
| `Run.bead`, `Run.gap` | Primitive classes with a reflection of weight +2 or −2 |

`Run.P_eq`, `Run.H_eq` and `Run.difference_eq` give the exact equalities
\[
P=rM,\qquad H=rL,\qquad P-H=2r\,\mathrm{pairs}.
\]
`Run.mirror_counts` derives the integer quotient formulas for \(L\) and \(\mathrm{pairs}\). The preceding equalities establish exact divisibility before division.

`Run.example_sums` and `Run.example_counts` verify the example with eight ones, eight zeros and four runs of each color. The unrestricted counts are \(T=1225\) and \(S=108\). Inversion gives \(P=1216\) and \(H=96\). The 304 primitive classes comprise 24 self-mirror classes and 140 unordered pairs. The 24 split into 16 bead axes and 8 gap axes. Lean's kernel reduces the closed sums. The count identities then determine the cardinalities.

## Proof map

1. **Reflections and starts.** In `RunCore`, the two rows use the involutions \(i\mapsto s-i\) and \(i\mapsto s-1-i\). The shift by one accounts for the intervening zero-run. `Run.reflections_compose` and `Run.reflection_unique` give uniqueness for primitive tuples. In `RunOrbit`, `Run.chooseStart` and `Run.forgetMark` yield `Run.card_primitive` and `Run.card_primitive_marked`, each with a factor of \(r\).
2. **Compositions.** `Run.Row.card` in `RunPositive` counts positive rows. `Run.card_compositions` in `RunFixed` includes the empty row and the value \(C(0,0)=1\). For reflection parameter \(s\), `Run.orbitEquiv` splits a fixed row at the sum \(j\) of the lengths assigned to one representative per two-element orbit. The singleton lengths then sum to \(n-2j\). `Run.card_fixed_row`, `Run.card_marked_explicit` and `Run.card_runs_explicit` identify the sums \(F,S,T\) with the corresponding cardinalities.
3. **Repetition.** In `RunLift`, `Run.repeatEquiv` identifies smaller tuples with larger tuples fixed by a shift of one block. `Run.liftAxis` is the bijection \(\mathrm{Fin}(d)\times\mathrm{Axis}(p)\simeq\mathrm{Axis}(\mathrm{repeatRuns}(d,p))\). It allows the smaller tuple to be periodic. `Run.liftMarked` and `Run.card_repeated_marked` give the factor \(d\) for all marked tuples.
4. **Shortest period and inversion.** In `RunPeriod`, `Run.period_dvd_iff` identifies the stable shifts and `Run.repeats_common` shows that the repeat count divides all three parameters. `Run.period_partition` partitions tuples by shortest period. In `RunRoots`, `Run.rootEquiv` and `Run.markedRootEquiv` lead to the divisor sums `Run.primitive_roots` and `Run.marked_roots`. `RunMoebius` applies Mathlib's Möbius inversion to these two identities.
5. **Unordered pairs.** In `RunPairs`, `Run.mirror` reverses a primitive rotation class. `Run.fixedEquiv` identifies its fixed points. `Run.MirrorPair` uses sets of two distinct classes. `Run.orient` selects either member by a Boolean choice. This proves `Run.mirror_partition` and `Run.indexed_pairs`.
6. **Signed marks.** In `RunWeighted`, each fixed odd-length run contributes +1 and each fixed even-length run contributes −1. `Run.weight_lift` sums over all lifts of the mark. Each fixed index downstairs has \(d\) lifted indices, each fixed for exactly one lifted mark. `Run.weighted_roots` supplies the divisor identity used in `MirrorRun`. At even total length `Run.bead_add_gap` gives \(\mathrm{bead}+\mathrm{gap}=L\).

## Boolean words

`BeadRuns` converts the two finite rows to a list of positive blocks. `Bead.blocks_injective` and `Bead.blocks_surj` prove the bijection with lists of the prescribed size and totals. `Bead.blocks_rotate` identifies simultaneous row translation with a list rotation.

`Bead.reverse_bits` and `Bead.reverse_bits_last` in `BeadReverse` give the precise bead rotations after reversing a list. One cut keeps the original distinguished one-run. The other skips the initial zero-run of the reversed word.

`Bead.necklaceEquiv` in `BeadQuotient` identifies primitive run classes with rotation classes of Boolean lists, counting the closing edge in the number of changes. `BeadPairs` defines `Bead.mirror` by reversing the Boolean list. `Bead.mirror_equiv` proves that the two reversals agree on classes. `Bead.pairEquiv` acts by direct image on sets of classes, and `Bead.card_pairs` transports the cardinality of unordered pairs.
