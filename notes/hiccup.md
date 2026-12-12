# The two growth constants of a hiccup sequence

**12 December 2026 · Combinatorics · Lean checked**

[OEIS A403092](https://oeis.org/A403092) · [Final theorems](../lean/HiccupGrowth.lean) · [Axiom report](../checks/HiccupGrowth.txt) · [Independent numerical check](../checks/hiccup.py) · [Exact random access](hiccup_fast.md)

Benoît Cloitre's sequence starts $3,5,7,9,10,12,13,15,16,17,18,19,21,\ldots$. It takes steps of one or two. Whether it skips an integer is determined by checking earlier terms. How many omissions accumulate by the $n$th term? How long can a stretch without omissions get?

Write $L(n)$ for the longest run of unit steps among the first $n$ gaps, beginning with the gap from $a(1)$ to $a(2)$. The [OEIS entry](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403092.seq) reports empirical exponents $2/3$ and $1/3$ through ten million gaps. The following limits give both exponents and their leading constants.

$$
\lim_{n\to\infty}\frac{a(n)-n}{n^{2/3}}=\sqrt[3]{9/4},
\qquad
\lim_{n\to\infty}\frac{L(n)}{n^{1/3}}=\sqrt[3]{12}.
$$

## Read the missing integers

Start at $a(1)=3$. For $m\ge2$, test whether $m-5$ belongs to the already generated terms. If it does, check $m$. Otherwise check $m-2$. Add one if that second check succeeds and two if it fails. Since $a(i)\ge i+2$ for positive $i$, a later term cannot change any of these answers.

Call a missing positive integer a hole. The only inputs $m$ that cause a jump of two are those satisfying one of these conditions.

* $m$ is a hole and $m-5$ is present.
* Both $m-5$ and $m-2$ are absent.

Here nonpositive indices in a membership test are always absent. Each jump creates a hole at $a(m)-1$. Two successive jump indices separated by $b$ produce holes a distance $b+1$ apart, since the last step contributes an extra unit.

## The exact spacing rule

Begin at a hole $z$. Write $r+5$ for the distance to the next hole. The rest of the generation has the following spacings, with parameter $d\ge8$.

1. List $d,d-2,d-4,\ldots$ down to the last number at least 10. This part can be empty.
2. Append 5 when $d$ is odd.
3. Append 4 and 3.

Let $w$ be the last hole reached. The sum of the spacings after $r+5$ is $\lfloor(d+1)^2/4\rfloor-13$, by summing alternate integers. Thus

$$
w=z+\left\lfloor\frac{(d+1)^2}{4}\right\rfloor+r-8.
$$

The other part of the rule is the alignment $a(z+2)=w+1$, with a jump at $z+2$. The initial generation is $z=69$, $r=7$, $d=9$. Its holes are $69,81,86,90,93$ and $a(71)=94$. Lean checks the finite start directly from the recurrence.

| Starting hole $z$ | $r$ | $d$ | Spacings | Next hole $w$ |
| ---: | ---: | ---: | --- | ---: |
| 69 | 7 | 9 | 12, 5, 4, 3 | 93 |
| 93 | 6 | 10 | 11, 10, 4, 3 | 121 |
| 121 | 5 | 11 | 10, 11, 5, 4, 3 | 154 |
| 154 | 4 | 12 | 9, 12, 10, 4, 3 | 192 |
| 192 | 3 | 13 | 8, 13, 11, 5, 4, 3 | 236 |
| 236 | 2 | 14 | 7, 14, 12, 10, 4, 3 | 286 |
| 286 | 1 | 15 | 6, 15, 13, 11, 5, 4, 3 | 343 |
| 343 | 0 | 16 | 5, 16, 14, 12, 10, 4, 3 | 407 |
| 407 | 15 | 15 | 20, 15, 13, 11, 5, 4, 3 | 478 |

To pass to the next generation, set $z'=w$ and update the other parameters by

$$
(r',d')=
\begin{cases}
(r-1,d+1) & r>0,\\
(d-1,d-1) & r=0.
\end{cases}
$$

To verify this, process the input positions after $z+2$ through $w+2$. All listed spacings are at least three, and the two positions before $z$ are present. The first jump condition holds at each listed hole except one arriving after a spacing of five. For a spacing of three or four, the required test looks two or one places before the preceding hole. For a larger spacing it looks inside the spacing. A spacing of five hits the preceding hole exactly.

The second jump condition detects holes three apart. Within the input range it acts only at $w+2$, after the final pair $w-3,w$. The position $w+1$ is present by the alignment. This accounts for every jump.

Consequently ordinary spacings gain one in the output. The initial spacing starts two places late, so $r+5$ becomes $r+4$ when $r>0$. When $r=0$, the spacing of five suppresses the first jump and the following spacing $d$ merges with it, giving $d+4$. The inequalities $r\le d$ and $r+d\ge16$ are preserved and ensure $d\ge16$ in this case.

At the other end, a final 4 followed by 3 gives 5, 4, 3, including the extra jump at $w+2$. A final 5, 4, 3 gives 10, 4, 3 because the jump after five is suppressed. These are precisely the two parity cases of the list above. The last output hole comes from $w+2$, giving the new alignment. Induction proves the rule.

## Control the error through the mergers

Each generation advances the starting hole by roughly $d^2/4$. Most transitions increase $d$ by one, but a merger decreases it. To keep the estimate valid across both transitions, put

$$
B(d)=d^3-8d^2,\qquad U(d,r)=d^3+8d^2+8(d+r)^2.
$$

The key estimate is $B(d)\le12z\le U(d,r)$. It holds at the start. For the induction, set $S=w-z$. Then

$$
3d^2+6d+12r-96\le12S\le3d^2+6d+12r-93.
$$

In an ordinary transition the increments of $B$ and $U$ are $3d^2-13d-7$ and $3d^2+19d+9$. They enclose $12S$ because $0\le r\le d$ and $d\ge8$. In a merger the increments become $-3d^2+19d-9$ and $21d^2-77d+39$. These enclose $12S$ for $r=0,d\ge16$. The extra square in $U$ stays constant during ordinary transitions and grows at precisely the mergers.

For an arbitrary $n\ge71$, take the unique generation with $z+2\le n<w+2$. The alignment gives $a(z+2)-(z+2)=S-1$. The excess never decreases, so the corresponding value at $w+2$ provides an upper estimate. Combining this with the cubic estimate yields

$$
d^3-8d^2 \le 12n \le d^3+50d^2,
\qquad
d^2-8d \le 4(a(n)-n) \le d^2+16d.
$$

For the run statistic, when $d\ge10$ the spacing $d$ gives $d-1$ present integers, hence $d-2$ consecutive unit gaps. These occur before $a(z+2)$. For an upper estimate, every integer through $z$ has a hole at most $d+62+\mathbf{1}_{r>0}$ places to its right, including the integer itself. This holds at $z=69$, the allowance never decreases, and every spacing in the generation is at most $d+5$. Apply the observation twice more, since $a(n+1)$ is no larger than one past the next generation's final hole. With the two small values of $d$ included, this gives

$$
d-9\le L(n)\le d+65.
$$

The upper estimate for $n$ forces $d\to\infty$. Dividing the three estimates by their respective powers of $d$ gives $n/d^3\to1/12$, $(a(n)-n)/d^2\to1/4$, and $L(n)/d\to1$. Taking the indicated ratios proves the two limits.

## Verification and provenance

[Example 20 on page 29 of Cloitre, Fokkink, Joshi and Rust](https://arxiv.org/pdf/2612.07657#page=29) announces arbitrarily long runs and describes shrinking and merging blocks. It also announces a non-morphicity result with a forthcoming proof. The argument here independently proves the growth rates and exact constants. Unbounded runs follow as a consequence. Non-morphicity is outside the scope of these theorems. Searches on 12 December 2026 of that paper, the OEIS entry, the Left to Solve catalogue, GitHub repositories, commits, issues, pull requests and Lean sources found no earlier proof of the two growth estimates. Earlier or unpublished work may exist.

| Formal proof step | Lean source |
| --- | --- |
| Original recursion and membership tests | [HiccupSequence](../lean/HiccupSequence.lean) |
| Input gaps and output holes | [HiccupSpacings](../lean/HiccupSpacings.lean) |
| Exact descending tail | [HiccupBlocks](../lean/HiccupBlocks.lean) |
| Initial data and generation transition | [HiccupRounds](../lean/HiccupRounds.lean) |
| Cubic estimate through mergers | [HiccupStages](../lean/HiccupStages.lean) |
| Finite bounds and the longest-run definition | [HiccupEstimates](../lean/HiccupEstimates.lean) |
| Leading constants and limits | [HiccupGrowth](../lean/HiccupGrowth.lean) |

The Lean files use $j=d-8$ as the tail index. The [Python cross-check](../checks/hiccup.py) compares the original recurrence to the predicted omissions. Through ten million gaps it matched all 85 supplied [OEIS terms](https://oeis.org/A403092/b403092.txt), 493 generation anchors and 60,519 omissions from 69 onward. At $n=10^7$ the excess is 60,537 and the longest run is 488.

```sh
curl -fsSL https://oeis.org/A403092/b403092.txt -o b403092.txt
python3 checks/hiccup.py b403092.txt
```
