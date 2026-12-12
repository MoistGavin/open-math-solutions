# Arranging primes in a line and a circle

**12 December 2026 · OEIS A332765 and A332877 · Complete Lean proof**

[Line problem](https://oeis.org/A332765) · [Circle problem](https://oeis.org/A332877) · [Final theorems](../lean/PrimeSupportCircle.lean) · [Exhaustive checks](../checks/prime_support.py)

Put the first five primes around a circle. How small can the largest product of two neighbors be? The order $2,11,3,7,5$ achieves 35. Open the circle at 2 and put 13 in front. The new line $13,2,11,3,7,5$ has the same largest product. Both arrangements are optimal.

Let $C_m$ denote the least possible largest neighboring product on the circle of $m$ primes, including the closing edge. Let $L_t$ be the corresponding minimum on a line of $t$ primes. Elizabeth Axoy [proposed in April 2020](https://oeis.org/history?seq=A332765&start=40) that $C_m=L_{m+1}$ for $m\ge5$. The [circle entry](https://oeis.org/history?seq=A332877&start=10) records the same proposal in May.

**The equality holds for every $m\ge5$.** Among smaller sizes $m\ge2$, it holds precisely at $m=3$. The alternating orders suggested by Ivan N. Ianakiev are optimal at every size for their respective problems.

| $m$ | Circle $C_m$ | Line $L_{m+1}$ |
| ---: | ---: | ---: |
| 2 | 6 | 10 |
| 3 | 15 | 15 |
| 4 | 21 | 22 |
| 5 | 35 | 35 |
| 6 | 55 | 55 |
| 7 | 77 | 77 |
| 8 | 91 | 91 |
| 9 | 143 | 143 |

There is also a link to [A400042](https://oeis.org/A400042), a problem about covering integers by small sets of primes. Each $L_t$ is precisely the first index at which that sequence reaches $t$.

## 1. The best line

Write $p_0=2,p_1=3,p_2=5,\dots$ and define

$$
D_t=\max_{0\le a<b,\ a+b=t-1} p_a p_b\qquad(t\ge2).
$$

In one-based indexing the prime indices sum to $t+1$. This is Gus Wiseman's squarefree-semiprime description in [A332765](https://oeis.org/A332765/internal).

We show $L_t=D_t$. For the upper bound take the alternating index order

$$
t-1,\ 0,\ t-2,\ 1,\ t-3,\ 2,\ \ldots
$$

Every adjacent pair has index sum at most $t-1$. If the sum is smaller, increase the larger index until the sum is $t-1$. The product only increases. This proves that the displayed order costs at most $D_t$.

For the lower bound take any order and fix $a<b$ with $a+b=t-1$. Suppose its largest product were less than $p_a p_b$. Locate the position of $p_a$ in the line. Each prime of index at least $b$ has a neighbor one step closer to $p_a$. That neighbor must have index below $a$, since otherwise the product is too large.

These neighbors are distinct. On one side of $p_a$ the one-step moves all go in the same direction. Moves from opposite sides could meet only at $p_a$, whose index is too large. We would have assigned $t-b=a+1$ distinct primes to just $a$ available indices. This contradiction proves the lower bound for every pair in the maximum.

## 2. Closing and opening

For the circle use the index order

$$
0,\ m-1,\ 1,\ m-2,\ 2,\ m-3,\ \ldots
$$

Adjacent index sums are at most $m$, including the closing pair. Therefore $C_m\le D_{m+1}=L_{m+1}$.

In the other direction, open any circle just before 2, then place the next unused prime $p_m$ at the beginning of the line. All the new line's products except $2p_m$ were present in the circle. Thus

$$
L_{m+1}\le\max(C_m,2p_m).
$$

It remains to show $2p_m<L_{m+1}$ for $m\ge5$. This strict comparison is the part that uses the distribution of primes. Once it holds, the two inequalities force equality.

## 3. Why the added edge is cheaper

At $m=5$ the product $5\cdot7=35$ exceeds $2\cdot13$. At $m=6$ the product $5\cdot11=55$ exceeds $2\cdot17$. In each case these are eligible products for $D_{m+1}$.

For $m\ge7$, put $d=\lfloor\sqrt{2p_m}\rfloor$ and $q=\pi(d)$. We will show $2q<m$. Then the indices $q$ and $m-q$ are distinct and their sum is $m$. Both primes exceed $\sqrt{2p_m}$, so $D_{m+1}>2p_m$.

The first ranges use only small prime counts.

| $p_m$ | Lower bound for $m$ | Upper bound for $d$ | Upper bound for $q$ |
| --- | ---: | ---: | ---: |
| below 25 | 7 | 6 | 3 |
| 25–60 | 9 | 10 | 4 |
| 61–72 | 17 | 12 | 5 |
| 73–360 | 20 | 26 | 9 |

For $p_m\ge361$ let $s=\lfloor\sqrt{p_m}\rfloor\ge19$. We use the [elementary prime estimates](../lean/PrimeSupportDensity.lean) derived in [the companion proof](prime-support.md). Counting modulo 6 gives $3\pi(x)\le x+9$ for integers $x\ge6$, and Chebyshev's lower bound gives $3\pi(s^2)\ge4s+42$.

Since $d\le2s+1$ and $\pi(p_m)=m+1$,

$$
6q\le 6\pi(2s+1)\le4s+20
<4s+39\le 3\pi(s^2)-3\le3m .
$$

This proves the strict inequality for every remaining $m$. The [endpoint lemma](../lean/PrimeSupportEndpoint.lean) verifies the estimates in Lean.

For $m=3,4$ the largest prime has two distinct neighbors, so one is at least 3. The alternating order reaches the resulting lower bound $3p_{m-1}$. At $m=2$ the only product is 6. These cases give exactly the first three rows of the table.

## 4. A generalized inverse

Let $A(n)$ denote the smallest $r$ such that every choice of $\pi(n)+1$ integers from $1,\ldots,n$ has more than $r$ members supported on some set of exactly $r$ primes. This is [A400042](https://oeis.org/A400042). The [prime-pair formula](prime-support.md) gives, for all $t,n\ge2$,

$$
L_t\le n \quad\Longleftrightarrow\quad D_t\le n
\quad\Longleftrightarrow\quad t\le A(n).
$$

In particular $L_t$ is the first index at which $A(n)\ge t$. For $m\ge5$, $C_m$ is the first index at which $A(n)\ge m+1$.

## Sources and checks

Bobby Jacobs introduced the two permutation sequences. The [line history](https://oeis.org/history?seq=A332765&start=40) and [circle history](https://oeis.org/history?seq=A332877&start=10) credit Elizabeth Axoy with the proposed shift. Ivan N. Ianakiev recorded both alternating orders. Gus Wiseman recorded the semiprime description for the line. Related entries [A339114](https://oeis.org/A339114) and [A339115](https://oeis.org/A339115) already group the two sequences together in cross-references. The argument above supplies the proof, specifies the offsets, and handles the exceptional sizes. Public OEIS histories, GitHub, Left to Solve and literature searches on 12 December 2026 revealed no earlier proof of the full shift assertion. Priority remains open.

The [line proof](../lean/PrimeSupportLine.lean) takes the minimum over all permutations, with no assumption on optimal shape. The [circle proof](../lean/PrimeSupportCircle.lean) includes the closing pair and formalizes the cut at the smallest prime for every permutation. The [threshold proof](../lean/PrimeSupportOnsets.lean) and [exact coverage proof](../lean/PrimeSupportExact.lean) establish the inverse statement. The [Python check](../checks/prime_support.py) calculates both optima over all 409,112 permutations of sizes 2 through 9. The formulas also agree with all 52 displayed values in each OEIS entry.
