# Half-plane directed animals on the lattices $L_{2k}$

**12 December 2026 · Enumerative combinatorics · Lean checked**

[OEIS A011791](https://oeis.org/A011791) · [OEIS A011792](https://oeis.org/A011792) · [The general theorem](../lean/AnimalLimit.lean) · [Exact counts in Python](../checks/animals.py)

A directed animal starts at $(0,0)$. Every site in the animal must be reachable from this source along a path inside the animal. In $L_{d+1}$, each step from $(i,h)$ goes to $(i+k,h+1)$ for $0\le k\le d$. We impose the wall $2i\le dh$ at every site.

Let $a_d(n)$ count these finite sets of $n+1$ sites. Put

$$
A_d(x)=\sum_{n\ge0}a_d(n)x^n,\qquad P_d(x)=1+xA_d(x).
$$

**Theorem.** For every positive odd $d$, the series $P=P_d$ is the unique series in $\mathbb Z[[x]]$ with constant term $1$ satisfying

$$
\boxed{P^2=1+x+xP^{d+2}.}
$$

In particular, both conjectures recorded by Jeff Sponaugle in December 2026 hold for every $n\ge0$.

| Lattice | Animal count | Equal sequence | First seven counts |
| --- | --- | --- | --- |
| $L_4$ | [A011791](https://oeis.org/A011791)$(n)$ | [A259757](https://oeis.org/A259757)$(n+1)$ | 1, 2, 8, 35, 169, 862, 4575 |
| $L_6$ | [A011792](https://oeis.org/A011792)$(n)$ | [A295537](https://oeis.org/A295537)$(n+1)$ | 1, 3, 18, 121, 896, 7028, 57406 |

For instance, on $L_4$ the source has two allowed children, at columns 0 and 1. A three-site animal can take both, giving one choice. If it takes just one, it has respectively four or three choices on the next row. This gives $1+4+3=8$.

The proof uses a finite interval of integers to count what happens at the wall. Adding a site at the left tells us the animal generating function. Adding two sites at the right gives a short recurrence. Combining these identities eliminates the interval length.

## From sites to rows

A finite set satisfying the wall and containing the source is an animal exactly when each site above row 0 has a parent in the preceding row. Following parents down reaches $(0,0)$ because it is the only allowed site at height 0. Consequently each new row is an arbitrary subset of the available children. A row with no sites ends the construction. This counts sets, even when a site has several possible parents.

Record a site $(i,h)$ by its position $r=dh-2i$. A step changes $r$ by $d-2k$. Since $d$ is odd, the allowed differences are precisely the odd integers from $-d$ to $d$. Write $r\sim s$ if their parities differ and $|r-s|\le d$. For a finite set $S$ of nonnegative positions, write $N(S)$ for the union of its neighbors in the nonnegative integers.

All positions on one row have the same parity. Given a row $S$, any neighbor $s$ belongs to the next row's allowed positions. Indeed $s\le dh+d$ and $s$ has the correct parity, so $(d(h+1)-s)/2$ is a nonnegative integer.

Write $F_h(S)$ for the series counting continuations starting with that row, including the sites in $S$. We have $F_h(\varnothing)=1$ and, for $S\ne\varnothing$,

$$
F_h(S)=x^{|S|}\sum_{T\subseteq N(S)}F_{h+1}(T),
\qquad P=1+F_0(\{0\}).
$$

[AnimalSites](../lean/AnimalSites.lean) starts with paths in the actual set of lattice sites. [AnimalEnumeration](../lean/AnimalEnumeration.lean) proves that the row decomposition enumerates exactly those sets with no repetitions. [AnimalGeometry](../lean/AnimalGeometry.lean) and [AnimalSeries](../lean/AnimalSeries.lean) justify the position change and the series identity.

## A matching sum on a finite interval

Write $V_M=\{0,\ldots,M-1\}$ and $U=1+x$. For $I\subseteq V_M$ with no pair of adjacent positions under $\sim$, give each occupied site weight $-x$ and each vacant site weight $U$. Let

$$
w_M(I)=(-x)^{|I|}U^{M-|I|},\qquad
Z_M=\sum_I w_M(I),\qquad
D_M(S)=(-1)^{|S|}\sum_{I\supseteq S} w_M(I).
$$

All sums over $I$ use only these independent sets. Thus $D_M(\varnothing)=Z_M$, and $D_M(S)=0$ if $S$ extends beyond the interval. Each $Z_M$ has constant term $1$.

Suppose $S\subseteq V_M$ is a row. Requiring $S$ occupied forces every neighbor vacant. Once those neighbors are vacant the states on $S$ can be chosen freely. The two site weights sum to $1$, so fixing $S$ occupied multiplies the sum with vacant neighbors by $(-x)^{|S|}$. Inclusion-exclusion on the neighbors now gives

$$
D_M(S)=x^{|S|}\sum_{T\subseteq N(S)}D_M(T).
$$

This is the row recursion again. More precisely, if $r+dn<M$ for each $r\in S$, then

$$
[x^n]D_M(S)=[x^n]\bigl(Z_M F_h(S)\bigr).
$$

Prove this by induction on $n$. For an empty row it is immediate. Otherwise both sides vanish when $n<|S|$. In the remaining case the two recursions reduce the degree to $n-|S|$. Every new position satisfies $s\le r+d$ for some old $r$, hence $s+d(n-|S|)\le r+dn<M$. This proves the comparison.

Take $M=N+1$ and $S=\{0\}$. The sum $Z_{N+1}+D_{N+1}(\{0\})$ counts only configurations with position zero vacant, of weight $U$. Shift the remaining interval down by one. Writing $\equiv_n$ for agreement through degree $n$, we obtain

$$
\boxed{Z_{N+1}P\equiv_n UZ_N\quad\text{whenever } N\ge dn.}
$$

The finite sums and inclusion-exclusion are checked in [AnimalPartition](../lean/AnimalPartition.lean) and [AnimalExclusion](../lean/AnimalExclusion.lean). The shift and the coefficient argument appear in [AnimalTranslate](../lean/AnimalTranslate.lean) and [AnimalStationary](../lean/AnimalStationary.lean).

## What two new sites at the right contribute

Start with $V_M$, where $M\ge d$, and append sites $M$ and $M+1$. They are adjacent, so at most one is occupied. Denote their respective sets of old neighbors by $B$ and $C$. Let $W(E)$ denote the sum in $V_M$ with $E$ vacant. The three choices for the appended pair give

$$
Z_{M+2}=U^2 Z_M-xU\bigl(W(B)+W(C)\bigr).
$$

The key observation is that $B$ and $C$ are the two parity classes of the final $d$ old positions. The leftmost of these, $M-d$, belongs to $B$ because $d$ is odd. For $d=3$, for instance, $B=\{M-3,M-1\}$ and $C=\{M-2\}$. Every member of one class is adjacent to every member of the other. An independent set must therefore leave at least one entire class vacant. It is counted twice precisely when both classes are vacant. Thus

$$
W(B)+W(C)=Z_M+W(B\cup C)=Z_M+U^d Z_{M-d}.
$$

Using $U-x=1$, we obtain the exact recurrence proved in [AnimalInterval](../lean/AnimalInterval.lean),

$$
\boxed{Z_{M+2}=U Z_M-xU^{d+1}Z_{M-d}.}
$$

## Eliminating the interval length

Fix $n$ and choose $N\ge dn$. Iterating the left-end identity gives $Z_{N+k}P^k\equiv_n U^kZ_N$. Put $M=N+d$. Using first two steps and then $d+2$ steps, we get

$$
\begin{aligned}
 Z_{M+2}P^2
 &\equiv_n U^2 Z_M\\
 &= U Z_{M+2}+xU^{d+2}Z_N\\
 &\equiv_n Z_{M+2}(1+x+xP^{d+2}).
\end{aligned}
$$

Since $Z_{M+2}$ has constant term $1$, it has a multiplicative inverse over the integers. Cancel it and let $n$ range over all degrees. This proves the theorem's equation.

If $Q$ is another solution with constant term 1, subtraction gives

$$
(P-Q)\left(P+Q-x\sum_{j=0}^{d+1}P^jQ^{d+1-j}\right)=0.
$$

The expression in parentheses has constant term $2$. The integer power series ring has no zero divisors, so $P=Q$. This identifies every coefficient of the two target series with the corresponding animal count.

The [general equation](../lean/AnimalLimit.lean) and [uniqueness and both OEIS specializations](../lean/AnimalResults.lean) use formal power series throughout.

## A positive recurrence for computing the numbers

Let $d=2m+1$. The identity

$$
(P^2-1)\sum_{j=0}^{m}P^{2j+1}=P^{d+2}-P
$$

turns the equation into

$$
A_d=1+xA_d\sum_{j=0}^{m}(1+xA_d)^{2j+1}.
$$

Indeed, substitute $P-1=xA_d$ and multiply this last equation by $x(P+1)$ to recover the original one. The factor is nonzero, so the step is reversible. With $z=xA_d$ the two conjectured formulas are

$$
\begin{aligned}
d=3\quad & A_3=1+2z+4z^2+3z^3+z^4,\\
d=5\quad & A_5=1+3z+9z^2+13z^3+11z^4+5z^5+z^6.
\end{aligned}
$$

Starting at $A=1$, each substitution on the right fixes one more coefficient. After $n$ substitutions, the coefficient of $x^n$ is exactly $a_d(n)$. For a table of terms, the more efficient approach is to store the powers of $P$ by degree and apply

$$
a_d(0)=1,\qquad
a_d(n+1)=\sum_{i+k=n}a_d(i)\sum_{j=0}^m[x^k]P^{2j+1}.
$$

[AnimalIteration](../lean/AnimalIteration.lean) proves both the finite iteration and this coefficient recurrence. The [Python implementation](../checks/animals.py) uses $O(dn^2)$ integer operations for the table through $n\ge1$.

## Checks and background

A second Python implementation counts directly on the lattice, grouping row subsets by their available children. Both computations agree on $L_2,L_4,L_6,L_8,L_{10}$ through $n=20,18,15,11,10$ respectively. The algebraic method reproduces all [531 entries for A259757](https://oeis.org/A259757/b259757.txt) and all [501 for A295537](https://oeis.org/A295537/b295537.txt), including each initial 1.

~~~sh
curl -fsSL https://oeis.org/A259757/b259757.txt -o b259757.txt
curl -fsSL https://oeis.org/A295537/b295537.txt -o b295537.txt
python3 checks/animals.py b259757.txt b295537.txt
~~~

The sequences originated with Alain Denise. After [Sean A. Irvine's SeqFan request](https://groups.google.com/g/seqfan/c/ROEjQiYFC7c), Jeff Sponaugle clarified the lattice definitions, extended the data and recorded the conjectures in the histories of [A011791](https://oeis.org/history?seq=A011791) and [A011792](https://oeis.org/history?seq=A011792). The links to the algebraic series had been noticed earlier, including Omar E. Pol's finite comparison for A011792 in 2017.

The proof builds on the connection between directed animals and lattice gases. See [Bousquet-Mélou and Conway](https://doi.org/10.1088/0305-4470/29/13/011) on this lattice family, [Corteel, Denise and Gouyou-Beauchamps](https://doi.org/10.1007/PL00001281) for a bijective treatment, and [Le Borgne and Marckert](https://arxiv.org/abs/math/0611194) and [Albenque](https://arxiv.org/abs/0805.1349) for gas methods. Here the interval has two ends, and the vacant site at the left gives the series at the wall.

A search on 12 December 2026 of the public OEIS histories, the SeqFan discussion, Left to Solve, GitHub, Zenodo, and the accessible literature found no earlier proof or pending answer for these two half-plane identities. Access to some older papers was limited to abstracts and indexed material. This search cannot establish priority.
