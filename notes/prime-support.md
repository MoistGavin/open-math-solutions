# An exact prime-pair formula for A400042

**12 December 2026 · Complete Lean proof**

[Problem](https://oeis.org/A400042) · [Exact theorem](../lean/PrimeSupportExact.lean) · [All coincidences](../lean/PrimeSupportComparison.lean) · [Independent calculation](../checks/prime_support.py)

How many primes do we need to account for more integers than primes? Let $K=\pi(n)$. Choose any $K+1$ distinct integers from $1$ through $n$. A set of primes covers an integer if it contains all of that integer's prime divisors. In particular, every set covers 1. Write $a(n)$ for the smallest $r$ for which **every** such choice of integers admits **exactly** $r$ primes covering more than $r$ of the chosen integers.

Index the primes from zero, so $p_0=2$, $p_1=3$, $p_2=5$. The answer is $a(2)=a(3)=0$ and

$$
\boxed{a(n)=\min\{i+j\mid 0\le i<j,\ p_i p_j>n\}\qquad(n\ge4).}
$$

For instance, at $n=30$ the pair $5,7$ has product 35 and index sum 5. Every distinct pair with a smaller index sum has product at most 22. Thus $a(30)=5$.

R. J. Mathar [asked](https://oeis.org/history?seq=A400042) whether this sequence agrees up to an offset with the partition sequence [A227568](https://oeis.org/A227568). Under the alignment suggested by the tables, **the two sequences agree exactly at indices 3 through 29 and 35 through 39**. Elsewhere, for $n\ge3$, the prime count is smaller. Every fixed relative shift eventually gives a strict inequality.

The numerical discrepancy at 30 can already be read off from [Alp Albayrak's November computations through 46](https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/a32a4b8c00a8eede08043f1903322bc317e5ce40/e983/THEORY.md). The results below give a formula and a proof for every index.

## 1. The first forbidden product

Let $r$ be the minimum in the box. It exists because the primes grow without bound. The definition gives two facts.

* If $i<j$ and $i+j<r$, then $p_i p_j\le n$.
* Some $a<b$ satisfy $a+b=r$ and $p_a p_b>n$.

These are used in opposite directions. For $n\ge4$, the first gives a single set of integers defeating every smaller support. The second gives a support of exactly the required size for every input set.

## 2. A set requiring at least r primes

Suppose $r\ge2$. List the first $r$ primes in the alternating order with indices

$$
r-1,\ 0,\ r-2,\ 1,\ r-3,\ 2,\ \ldots
$$

Adjacent indices sum to at most $r-1$, so the adjacent products fit in $[1,n]$. Even the largest prime here satisfies $2p_{r-1}\le n$.

Take the $r-1$ adjacent products, the two endpoint primes themselves, and each prime at most $n$ missing from the list. These are $K+1$ distinct integers. Unique factorization separates the edge products, and the other entries are distinct primes.

If a support $S$ has size less than $r$, at least one listed vertex is missing from $S$. Send each covered edge product to the endpoint **nearer** that missing vertex along the path. Send each covered prime to itself. The selected vertices all lie in $S$. On each side of the gap, distinct edges select distinct endpoints. A selected edge endpoint cannot be a covered endpoint prime because each edge points inward. The only possible collision between the two sides would occur at the missing vertex, which belongs to no covered edge. This gives an injection into $S$, so at most $|S|$ entries are covered.

When $r=1$, take all $K$ primes up to $n$ and the integer 4. This set avoids 1. When $n=2$ or $3$, the only possible input includes 1 and the empty support works.

## 3. Two cuts give exactly r primes

Take a forbidden pair $a<b$ with $a+b=r$. First suppose $K\ge2b$. Define $L$ to be the first $a$ primes, $B$ the first $b$ primes, and $H$ the remaining primes up to $n$. Let $h=|H|=K-b\ge b$.

For an arbitrary input set $A$ of size $K+1$, let $w(p)$ count elements of $A$ divisible by $p\in H$. Any other prime divisor of such an element belongs to $L$. Indeed, two distinct prime divisors with one at least $p_b$ and the other at least $p_a$ would have product greater than $n$. Consequently the sets counted by the $w(p)$ are pairwise disjoint. Write $w(T)=\sum_{p\in T}w(p)$.

Either of the following choices suffices.

| Choice from $H$ | Support | Why it works |
| --- | --- | --- |
| $\lvert U\rvert=a$ and $w(H\setminus U)\le h-a$ | $B\cup U$ | At most $h-a$ integers escape. At least $K+1-h+a=r+1$ remain. |
| $\lvert V\rvert=b$ and $w(V)>a+b$ | $L\cup V$ | All the integers counted by $w(V)$ are covered. |

Both supports have size $a+b$. To prove one of the choices exists, let $G$ consist of the primes in $H$ with weight at least two.

* If $|G|\le a$, extend $G$ to an $a$-set $U$. Every prime left outside contributes at most one.
* If $|G|\ge b$, choose $b$ of them for $V$. They contribute at least $2b>a+b$.
* Otherwise choose $U\subset G\subset V$ of the indicated sizes. If the first choice fails, then $w(H)>h-a+2a=h+a$. Outside $V$ the contribution is at most $h-b$, giving $w(V)>a+b$.

This argument handles the exact-size quantifier directly. Enlarging an arbitrary smaller support could also raise the required number of covered integers.

## 4. Why the cuts fit

Put $s=\lfloor\sqrt n\rfloor$ and $q=\pi(s)$. The pair $p_q,p_{q+1}$ has product greater than $n$, so $r\le2q+1$. For $n\ge61$ we prove

$$
4\pi(s)+2\le \pi(n).
$$

This yields $2b\le2r\le K$. Here are the details of the elementary estimates used in [Lean](../lean/PrimeSupportDensity.lean).

For $s\ge6$, counting the two eligible residue classes modulo 6 above 6 gives $3\pi(s)\le s+9$. For $s\ge19$, Mathlib's Chebyshev estimate gives

$$
\pi(s^2)\ \ge\
\frac{s^2\log 2-\log(s^2+1)}{2\log s}
\ \ge\ \frac{4s}{3}+14.
$$

For the second step use $\log(s/16)\le s/16-1$ and $\log 2\ge1/2$, hence $\log s\le(2+s/8)\log 2$. Also $\log(s^2+1)\le\log 2+2\log s$ and $(4s/3+15)(4+s/4)\le s^2-1$ for $s\ge19$. This proves the desired counting inequality. If $s\le10$, use $\pi(61)=18$ and $\pi(10)=4$. If $11\le s\le18$, use $\pi(121)=30$ and $\pi(18)=7$.

For the short initial range the following witnesses work. Each row gives the first forbidden index sum. At the left endpoint all smaller sums fit.

| $n$ | $(a,b)$ | $r$ |
| --- | --- | ---: |
| 4–5 | $(0,1)$ | 1 |
| 6–9 | $(0,2)$ | 2 |
| 10–14 | $(1,2)$ | 3 |
| 15–20 | $(1,3)$ | 4 |
| 21 | $(0,4)$ | 4 |
| 22–34 | $(2,3)$ | 5 |
| 35–54 | $(2,4)$ | 6 |
| 55–60 | $(3,4)$ | 7 |

Only $n=6$ lacks $2b$ available primes in this table. The primes 2 and 3 cover every integer from 1 through 6 except 5. Thus at least three members of every four-element input are covered. This completes the formula.

## 5. Recovering the whole sequence efficiently

For $t\ge2$, set

$$
D_t=\max_{0\le i<j,\ i+j=t-1}p_i p_j.
$$

The products at any smaller index sum fit whenever those at sum $t-1$ fit, since the larger index can be increased. Therefore $a(n)=t$ exactly when $D_t\le n<D_{t+1}$. In the [companion proof](prime-circle.md), $D_t$ is also the least possible largest adjacent product in a permutation of the first $t$ primes.

There is another finite formula. For each $i$, the first forbidden partner is the larger of $i+1$ and $\pi(\lfloor n/p_i\rfloor)$. A minimizing pair has $i\le q$ because $i<j$ and $i+j\le2q+1$. Thus for $n\ge4$,

$$
a(n)=\min_{0\le i\le q}
\left[i+\max\left(i+1,\pi(\lfloor n/p_i\rfloor)\right)\right].
$$

The [calculation](../checks/prime_support.py) evaluates both methods. At $n=10^{12}$ it gives **156,993**. The two adjacent thresholds are 999,987,992,467 and 1,000,005,990,793.

## 6. Every equality with the partition sequence

Let $b(m)$ denote the largest boundary size of a partition of $m$ into distinct positive parts. A part is on the boundary if at least one of its two numerical neighbors is absent. The [known formula](https://oeis.org/A227568) is $b(m)=\lfloor\sqrt{4m/3}\rfloor$. We include a [proof from the definition](../lean/PrimeSupportBoundary.lean).

Three consecutive values cannot all be boundary parts. The sorted boundary values, indexed from zero, must therefore be at least $1,2,4,5,7,8,\dots$ coordinate by coordinate. The first $k$ such values sum to $\lceil3k^2/4\rceil$. Conversely take those $k$ values and add any excess to the largest part. All remain on the boundary. The empty partition handles $m=0$. Consequently $k\le b(m)$ exactly when $3k^2\le4m$.

The short table now proves the claimed coincidences through $n=60$, with $n=3$ immediate. At the first mismatch, $b(27)=6$ is realized by $1+2+4+5+7+8=27$. For $61\le n<77$ the product $7\cdot11$ gives $a(n)\le7$. For $77\le n<91$ use $7\cdot13$ to get $a(n)\le8$. For $n\ge91$ with $s\le16$, split at $s=10,12,16$ and use $\pi(s)\le4,5,6$ respectively. In each case $3(a(n)+1)^2\le4(n-3)$.

For $s\ge17$, $3(a(n)+1)\le2s+24$ and $(2s+24)^2\le12(s^2-3)$. This gives $a(n)<b(n-3)$ at every remaining index. Finally, for any fixed nonnegative $i,j$ and $n\ge(24+i)^2$, let $u=\lfloor\sqrt{n+i}\rfloor$. The same prime bound gives $a(n+i)+1\le u$. Since $4i\le u^2\le n+i$, we have $3u^2\le4(n+j)$. Thus $a(n+i)<b(n+j)$, ruling out identical tails for every offset.

## Sources and checks

The sequence is Alp Albayrak's $f(\pi(n)+1,n)$. [Erdős's 1970 paper, pp. 138–140](https://www.renyi.hu/~p_erdos/1970-20.pdf#page=3) reports joint results with Straus, including the square-root cut and a strong asymptotic. The asymptotic already separates the eventual growth rates from A227568. The exact question studied here fixes $k=\pi(n)+1$. The broader estimation problem for other $k$ in [Erdős problem 983](https://www.erdosproblems.com/983) lies outside this result.

The path with endpoint primes comes from [Liam Price and GPT-5.5 Pro](https://www.erdosproblems.com/forum/thread/983#post-6104) and [Nat Sothanaphan's exposition](https://www.erdosproblems.com/forum/thread/983#post-6525). Earlier Lean work includes [the path argument](https://github.com/lefttosolve2/open-math-agents/pull/2121) and [the complementary-pair construction and square-root bound](https://github.com/lefttosolve2/open-math-agents/pull/3434). A separate [multi-problem submission](https://github.com/lefttosolve2/open-math-agents/pull/262041) considers a general inclusion–exclusion table for $f(k,n)$. The argument above uses asymmetric cuts to make the complementary-product test necessary as well as sufficient at this particular $k$. The [related partition existence result](https://lefttosolve.com/p/oeis-a227345) already has a checked proof.

The formal development includes the [definitions](../lean/PrimeSupport.lean), [path](../lean/PrimeSupportPath.lean), [two cuts](../lean/PrimeSupportUpper.lean), [prime count](../lean/PrimeSupportDensity.lean), [answer](../lean/PrimeSupportExact.lean), [thresholds](../lean/PrimeSupportOnsets.lean), [partitions](../lean/PrimeSupportBoundary.lean) and [comparison](../lean/PrimeSupportComparison.lean). The independent checker searches over all multiplicities of identical prime supports and enumerates distinct-part partitions for the comparison through $n=39$. The formula also agrees with all 45 values of Albayrak's [independent data](https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/a32a4b8c00a8eede08043f1903322bc317e5ce40/e983/e983_exact_46.json).

The public OEIS history, GitHub, Left to Solve and literature searches on 12 December 2026 did not reveal an earlier proof of this all-index prime-pair formula or the complete coincidence classification. That search cannot establish priority.
