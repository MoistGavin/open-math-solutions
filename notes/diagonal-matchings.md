# Counting perfect matchings with the most diagonal edges

**12 December 2026 · Combinatorics · Independent verification in Lean**

**Earlier proofs.** [Aarush Vankadari and Neon](https://github.com/aarushvan/math-conjectures/tree/7b620be8cacd477afa1b02e7af7bcea6ad0e1322/13-oeis-a403080-diagonal-grid) published a bijective proof and [David Ihle](https://github.com/Xaragan/Mathebeweise/tree/2fe05b536b7b8ab257f3522e67293772ca7d3a35/Mathebeweise/A403080) published a Lean proof before this one. This article provides an independent formalization and an interactive construction.

[Original question](https://oeis.org/A403080) · [Final theorem](../lean/SquareGrid.lean) · [Theorems and axioms](../checks/SquareGrid.txt) · [Independent enumeration](../checks/square.py)

Dawid Ryłko asked how many ways a $2n$ by $2n$ square can be paired if we use as many diagonal pairs as possible. Each cell can pair with a horizontal or vertical neighbor, or with a neighbor along the northwest–southeast diagonal. Every cell must occur exactly once. Reflections count separately when they give different edge sets.

## Result

The largest possible number of diagonal pairs is $2n(n-1)$. The number of perfect matchings attaining that maximum, the last entry in each row of [OEIS A403080](https://oeis.org/A403080/internal), is

$$
T(n,n(n-1)) =
\begin{cases}
(n!)^2 & n \text{ even},\\
(n-1)!(n+1)! & n \text{ odd}.
\end{cases}
$$

The count starts $1,2,4,48,576,17280,518400,29030400$. The first term counts the empty matching.

## Why the board splits into triples

Number rows and columns from 0. On the diagonal line $i=2n+c-r$, give cell $(r,c)$ the slot number $x=\min(r,c)$. Nonempty lines run from 1 to $4n-1$ with lengths $\min(i,4n-i)$. A diagonal pair uses two consecutive slots on one line. A horizontal or vertical pair, called a grid edge below, joins neighboring lines.

Ryłko observed that each of the $2n$ odd-length lines must have at least one cell paired off its line. Each grid edge serves just one odd line. This gives the stated upper bound, since a matching has $2n^2$ pairs in total.

Suppose the bound is attained. Each odd line has exactly one slot occupied by a grid edge. Call such a slot a hole. Its number must be even so that the slots on both sides can pair consecutively. Each even line has at most two holes, one from each neighbor, and must have an even number. Thus it either has none or pairs its two odd neighbors together.

The first odd line must pair with the next odd line through line 2. Once these are used, the next two odd lines must pair through line 6, and so on. The only possible triples of lines are

$$
(4s+1,4s+2,4s+3), \qquad 0\le s<n.
$$

Every line divisible by 4 has no holes and fills in just one way. The triples can be chosen independently.

## A rectangle of choices for each triple

The middle line of triple $s$ has length $2m$ with $m=\min(2s+1,2n-1-2s)$. Call its two holes $u$ and $v$, ordered by which neighboring line they meet. Slot $u$ connects to line $4s+1$, and $v$ connects to $4s+3$.

Exactly the following ordered pairs work. The smaller slot is even and the larger one is odd. This condition makes each of the three remaining runs even, and each run fills uniquely from its first slot. It also fixes the holes on both neighboring lines. Indeed, if a neighboring line is shorter by one, the only even slot adjacent to slot $z$ is $z-(z\bmod 2)$. If longer by one, it is $z+(z\bmod 2)$. These formulas work at the endpoints too.

There are $m(m+1)$ choices. For an explicit bijection, take $0\le a<m$ and $0\le b\le m$, then set

$$
(u,v)=
\begin{cases}
(2a,2b-1)&a<b,\\
(2a+1,2b)&a\ge b.
\end{cases}
$$

The inverse is $(\lfloor u/2\rfloor,\lfloor(v+1)/2\rfloor)$. This constructs every extremal matching and recovers its choices uniquely. In particular the upper bound is attained.

For a $6$ by $6$ board the three values of $m$ are $1,3,1$. Hence there are $2\cdot12\cdot2=48$ matchings. In general the values rise through successive odd numbers for the first $\lceil n/2\rceil$ triples, and read the same way from the far end for the remaining $\lfloor n/2\rfloor$. Multiplying the consecutive factors $m(m+1)$ gives

$$
(2\lceil n/2\rceil)!\,(2\lfloor n/2\rfloor)!,
$$

which yields both cases of the conjecture.

## What Lean verifies

The [definition of a matching](../lean/DimerCoordinates.lean) uses ordinary row and column coordinates. It orients each allowed undirected edge once, requires both endpoints on the board, and requires a unique incident edge at every cell. The final theorem counts sets of such edges.

| Step | File |
| --- | --- |
| Paths after removing zero, one or two slots | [DimerPaths](../lean/DimerPaths.lean) |
| Double counting and the forced pattern of crossings | [DimerBoard](../lean/DimerBoard.lean) |
| Construction, recovery and uniqueness for the triples | [DimerBlocks](../lean/DimerBlocks.lean) |
| Slot bijection and factorial product | [DiagonalMatchings](../lean/DiagonalMatchings.lean) |
| Equivalence of board and line coordinates | [DimerCoordinates](../lean/DimerCoordinates.lean) |
| Exact coverage of each vertex | [DimerIncidence](../lean/DimerIncidence.lean) |
| Edge sets, maximum, attainment and final count | [SquareGrid](../lean/SquareGrid.lean) |

The entry point is `DiagonalDimers.Square.a403080_square`. Its companion theorems `upper`, `attained` and `squareEquiv` supply the maximum and the explicit equivalence. [Build instructions](../README.md#reproduce-the-proofs) include a kernel replay.

## Source and checks

Ryłko’s [original note](https://dawidrylko.github.io/lattice-dimers/notes/triangular-lattice/rectangles-by-diagonal-pieces.html) gives the upper bound and computational evidence. The [December snapshot of the question](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403080.seq) lists the factorial count as a conjecture tested through $n=10$. An initial search missed the earlier proofs linked above. On 12 December 2026 a broader search of repository descriptions and READMEs located them. The original claim of a gap in the literature is withdrawn. Both earlier arguments also use the grouping of diagonal lines.

The [independent check](../checks/square.py) enumerates grid matchings directly by scanning the board row by row and keeping the best diagonal total and its multiplicity at each frontier. It agrees through $14$ by $14$. A separate test constructs every choice through $10$ by $10$, checks incidence and compares the number of distinct outputs. All eleven last entries in the published table agree.

```sh
curl -fsSL https://oeis.org/A403080/b403080.txt -o b403080.txt
python3 checks/square.py b403080.txt
```
