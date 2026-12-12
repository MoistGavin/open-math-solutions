# Solutions to open questions in mathematics

An archive of proofs developed with OpenAI Codex for [Gavin Lewis’s math research site](https://math.gavinlewis.us/). Each entry links the original question, a mathematical explanation, the full Lean source and a reproducible check.

| Question | Result | Evidence |
| --- | --- | --- |
| [OEIS A403338](https://oeis.org/A403338) | [The exact common divisor is 144. A single formula works for every positive even exponent.](notes/pentagonal.md) | [Lean](lean/PentagonalContent.lean) · [Axioms](checks/PentagonalContent.txt) · [Arithmetic check](checks/pentagonal.py) |

## Reproduce the proofs

Install [Lean via elan](https://lean-lang.org/install/), clone the repository, and run the following commands from its root. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get
./verify.sh
```

The script builds the modules, prints the public theorem types and their axiom dependencies, then runs Lean’s kernel replay tool on the compiled declarations. The reported axioms are limited to `propext`, `Classical.choice` and `Quot.sound`. The numerical checks use Python 3.9 or later and can be run separately.

## Reading the status

“Lean checked” means the displayed mathematical statement has a complete kernel-checked proof. It does not certify historical priority or peer review. Each note records what the source said and what earlier work was found when the problem was selected. Corrections and references to earlier solutions are welcome in [Issues](https://github.com/MoistGavin/open-math-solutions/issues).
