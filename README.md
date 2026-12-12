# Mathematics in Lean

An archive of results and independent verifications developed with OpenAI Codex for [Gavin Lewis’s math research site](https://math.gavinlewis.us/). Each entry links the original question, a mathematical explanation, the full Lean source and a reproducible check.

| Question | Result | Evidence |
| --- | --- | --- |
| [Math Stack Exchange 5158194](https://math.stackexchange.com/questions/5158194/when-is-it-impossible-to-align-two-rolling-dice) | [When two dice can align, shortest collision-free play, and the sharp extra cost at every displacement.](notes/dice.md) | [Lean solver](lean/MSE5158194.lean) · [Axioms](checks/MSE5158194.txt) · [Examples](checks/DiceExamples.lean) · [Search](checks/dice.py) |
| [A321839](https://oeis.org/A321839) | [A prefix condition on ternary words. The conjectured quartic is exact, has a unique integer series solution and has minimal degree.](notes/ternary.md) | [Lean](lean/TernaryResult.lean) · [Degree four](lean/TernaryDegree.lean) · [Axioms](checks/TernaryResult.txt) · [Enumeration](checks/ternary.py) |
| [A332765](https://oeis.org/A332765) · [A332877](https://oeis.org/A332877) | [The optimal neighboring prime products on a circle of m primes and a line of m + 1 primes agree exactly when m = 3 or m ≥ 5, for m ≥ 2.](notes/prime-circle.md) | [Lean](lean/PrimeSupportCircle.lean) · [Axioms](checks/PrimeSupportCircle.txt) · [Enumeration](checks/prime_support.py) |
| [A400042](https://oeis.org/A400042) | [Exact prime coverage formula, all coincidences with the partition sequence and eventual separation at every fixed offset.](notes/prime-support.md) | [Formula](lean/PrimeSupportExact.lean) · [Comparison](lean/PrimeSupportComparison.lean) · [Axioms](checks/PrimeSupportComparison.txt) · [Independent check](checks/prime_support.py) |
| [A011791](https://oeis.org/A011791) · [A011792](https://oeis.org/A011792) | [Half-plane directed animals on every even-valence lattice of this family. A single equation proves both conjectured counting formulas.](notes/animals.md) | [Theorem](lean/AnimalResults.lean) · [General case](lean/AnimalLimit.lean) · [Iteration](lean/AnimalIteration.lean) · [Axioms](checks/AnimalIteration.txt) · [Enumeration](checks/animals.py) |
| [MathOverflow 512635, multidimensional question](https://mathoverflow.net/questions/512635/sets-of-powers-for-which-a-dynamical-system-is-transitive) | [Classification of all transitive translations in every positive dimension, with a binary realization.](notes/translations.md) [Least realization, finite compatibility and finite witnesses.](notes/translation-completion.md) | [Classification and construction](lean/OracleTest.lean) · [Decision](lean/RankFinite.lean) · [Minimum](lean/RankCompletion.lean) · [Axioms](checks/RankCompletion.txt) · [Enumeration](checks/translations.py) |
| [A137644](https://oeis.org/A137644) · [A137637](https://oeis.org/A137637) | [Two binomial recurrences proved from the sums, shorter formulas, a weighted family and every row of A137634.](notes/mathar.md) | [Recurrences](lean/MatharShorter.lean) · [Differential equations](lean/MatharDFinite.lean) · [Axioms](checks/MatharShorter.txt) · [Integer check](checks/mathar.py) |
| [OEIS A401675](https://oeis.org/A401675) | [Visibility from the moving endpoint of a hexagonal spiral. The fraction tends to $6/\pi^2$, with an explicit error estimate and exact count for every stop.](notes/spiral.md) | [Lean](lean/SpiralVisibility.lean) · [Axioms](checks/SpiralVisibility.txt) · [Lattice check](checks/spiral.py) |
| [A403005](https://oeis.org/A403005) · [A403066](https://oeis.org/A403066) · [A403291](https://oeis.org/A403291) | [An exact formula for stacked diamond at every graph distance, proving three empirical formulas for the 4H and 6H structures.](notes/diamond.md) | [Lean](lean/DiamondResults.lean) · [Axioms](checks/DiamondResults.txt) · [Graph search](checks/diamond.py) · [Inverse problem](lean/DiamondMultiplicity.lean) · [Inverse check](checks/diamond_inverse.py) |
| [OEIS A403092](https://oeis.org/A403092) | [Two growth laws for a hiccup sequence. Exact leading constants for the excess and longest run of unit gaps.](notes/hiccup.md) [Direct lookup](notes/hiccup_fast.md) for both quantities. | [Lean](lean/HiccupGrowth.lean) · [Axioms](checks/HiccupGrowth.txt) · [Recursion check](checks/hiccup.py) · [Term](lean/HiccupLookup.lean) · [Run](lean/HiccupLongest.lean) |
| [OEIS A403329](https://oeis.org/A403329) | [The minimum Hessenberg–Toeplitz permanent. The minimizer is unique from order 3, and the next value is exactly three larger.](notes/minimum-permanent.md) | [Minimum](lean/HessenbergMinimum.lean) · [Next value](lean/HessenbergSecond.lean) · [Axioms](checks/HessenbergSecond.txt) · [Matrix check](checks/minimum.py) |
| [OEIS A403080](https://oeis.org/A403080) | [Independent verification of the factorial count for maximum-diagonal matchings. Earlier proofs are credited in the note.](notes/diagonal-matchings.md) | [Lean](lean/SquareGrid.lean) · [Axioms](checks/SquareGrid.txt) · [Grid enumeration](checks/square.py) |
| [OEIS A403338](https://oeis.org/A403338) | [Exact gcd for every positive even exponent, extending earlier work on the 144 case and family divisibility.](notes/pentagonal.md) | [Lean](lean/PentagonalContent.lean) · [Axioms](checks/PentagonalContent.txt) · [Arithmetic check](checks/pentagonal.py) |

## Reproduce the proofs

Install [Lean via elan](https://lean-lang.org/install/) and Python 3.9 or later, clone the repository, and run the following commands from its root. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get
./verify.sh
```

The script builds the modules, prints the public theorem types, checks their axiom dependencies and the recorded source digests, then runs Lean’s kernel replay tool on the compiled declarations. The reported axioms are limited to `propext`, `Classical.choice` and `Quot.sound`. The numerical checks use Python 3.9 or later and can be run separately.

## Interactive articles

The [interactive collection](https://math.gavinlewis.us/solutions.html) includes the prime circle and line comparison, a rolling dice solver, translation constraints, a lattice counter, a prefix test, recurrence calculators, a spiral, matched pairs and a rotatable diamond network. The files are self-contained apart from links to the source materials. To view them locally, serve the `site` folder over HTTP.

```sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory site
```

Open [the local collection](http://127.0.0.1:8000/solutions.html). The tracker links point to the full website at deployment. Run `node checks/explorers.mjs` with Node 22.7 or newer to test the interactive calculations. Article templates and the optional tracker staging tool are in [web](web/).

## Supplementary proofs

Two independent Lean projects include their own toolchains, source digests, axiom audits and verification commands. Run the commands in each linked directory to check them. The root verification script covers the main collection.

* **[Fixed points and 3-cycles in A403164](supplements/A403164Companion/)**. [BBBOYRE’s earlier work](https://github.com/BBBOYRE/oeis-lean-proofs/tree/7ee52867d635dba5fd353c647720a2553eb3d89f) proves the total count and describes the split by 3-cycles. The [companion note](supplements/A403164Companion/A403164Companion.md) gives the exact joint counts with fixed points and the two limiting distributions. For example, the probability of no fixed points tends to 13/41 at even sizes and 3/10 at odd sizes.
* **[Mirror symmetries of binary necklaces](supplements/NecklaceMirrors/)**. This separately posed problem fixes the number of beads of each color and the number of color changes. The proof counts primitive necklaces by the type of their reflection axis and classifies equality between the two counts.

The assistant machine checked 51 and 36 modules respectively. Each project's numerical checks were rerun independently of Lean. These supplements carry no claim of historical priority.

## Reading the status

“Lean checked” means the displayed mathematical statement has a complete kernel-checked proof. It does not certify historical priority or peer review. Each note records what the source said and what earlier work was found when the problem was selected. Corrections and references to earlier solutions are welcome in [Issues](https://github.com/MoistGavin/open-math-solutions/issues).
