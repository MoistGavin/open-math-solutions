# Counting atoms at every graph distance in stacked diamond

**12 December 2026 · OEIS A403005, A403066 and A403291 · Complete Lean proofs**

[Final statements](../lean/DiamondResults.lean) · [General formula](../lean/DiamondCoordination.lean) · [Independent check](../checks/diamond.py) · [Axiom report](../checks/DiamondResults.txt)

Starting at one atom, how many distinct atoms can we first reach after $n$ bonds? In the 6H stacking the answer at distance 3 is 24 for a hexagonal site and 25 for a cubic site bonded to a hexagonal layer. The difference persists in a predictable way at arbitrarily large distances.

**Two counts of changes between layers determine the answer at every distance.** The formula works even if the stacking never repeats. For the 4H and 6H stacks it proves all three formulas recorded as empirical by James Baker.

| Sequence | Repeated layers | Site | Representative in Baker's program | Exact increment for $n\ge1$ |
| --- | --- | --- | --- | --- |
| [A403005](https://oeis.org/A403005) | ABAC | Hexagonal | Lower atom in layer 1 | $a(n+8)-a(n)=42(n+4)$ |
| [A403066](https://oeis.org/A403066) | ABCACB | Hexagonal | Lower atom in layer 0 | $a(n+12)-a(n)=63(n+6)$ |
| [A403291](https://oeis.org/A403291) | ABCACB | Cubic, with its three oblique bonds going to a hexagonal layer | Lower atom in layer 1 | $a(n+12)-a(n)=63(n+6)$ |

The layers are numbered from zero. For the first two rows, putting $P=8$ and $12$ respectively gives the conjectured recurrence

$$
a(n)=2a(n-1)-a(n-2)+a(n-P)-2a(n-P-1)+a(n-P-2),\qquad n\ge P+3.
$$

For the third row the conjectured ordinary generating function is

$$
\sum_{n\ge0}a(n)x^n =
\frac{1+2x+5x^2+5x^3+5x^4+5x^5+7x^6+3x^7+7x^8+5x^9+5x^{10}+5x^{11}+5x^{12}+2x^{13}+x^{14}}
{(1-x)^2(1-x^{12})}.
$$

## 1. Count transitions on the two sides of the root

Write A, B, C as $0,1,2$. A bilayer contains a lower and an upper atom at each of its planar positions. These two atoms share a vertical bond. The upper atom also has three bonds to lower atoms in the next bilayer. Call a transition positive if the letter advances cyclically from A to B, B to C or C to A. Otherwise the transition is negative. Consecutive letters always differ.

Starting at a lower atom in bilayer $k_0$, read $d$ transitions upwards and $d$ downwards from $k_0$. In either direction count the positive and negative transitions **in the direction of travel**, calling the counts $p,q$. Let $U(d)$ and $D(d)$ be the respective products $pq$ for the two directions. In particular, $U(0)=D(0)=0$. For an upper starting atom exchange the directions. The answer is

$$
\begin{aligned}
a(0)&=1,\\
a(2m)&=10m^2+2+U(m)+D(m) &&(m\ge1),\\
a(2m+1)&=10m^2+10m+4+U(m)+D(m+1) &&(m\ge0).
\end{aligned}
$$

For example, at the specified 4H root the first two upward signs are $-,-$ and the first three downward signs are $-,-,+$. Thus $a(5)=64+0+2=66$. At the 6H hexagonal root the corresponding strings have constant signs, giving 64.

## 2. Prove exactly which positions a walk reaches

Use triangular basis vectors of length one at $60^\circ$ and measure coordinates in thirds of these vectors. In bilayer $k$, both coordinates are congruent to its letter modulo 3. If a displacement has integer coordinates $(x,y)$, nine times its squared length is $x^2+xy+y^2$. The shortest projections of bonds crossing a positive transition are

$$
(1,1),\quad (-2,1),\quad (1,-2).
$$

A negative transition uses their negatives. Indeed, squared length at most $3$ in these scaled coordinates forces $|x|,|y|\le2$. The two residue conditions then leave just the three displayed possibilities or their negatives, each of squared length $3$. This gives precisely the neighbor rule in [Baker's program](https://oeis.org/A403005/internal). The formal proof checks both that every step stays on the occupied lattice and that every shortest oblique bond occurs.

For integers $A,B\ge0$ make a planar set $H(A,B)$ by taking the following offsets from the starting position,

$$
(A-B-3i,\ A-B-3j),\qquad
-B\le i,\ j,\ i+j\le A.
$$

Here each of $i,j,i+j$ lies between the same two bounds. A positive step from all of $H(A,B)$ reaches exactly $H(A+1,B)$. Indeed the three offsets send $(i,j)$ to $(i,j)$, $(i+1,j)$ or $(i,j+1)$ in the new indexing. Conversely, a point of the new hexagon already satisfies the old bounds unless one of the three upper bounds is exceeded. If $i=A+1$ subtract one from $i$, and likewise for $j$. If only $i+j=A+1$ is too large, subtract one from a positive coordinate. The negative step follows by reflection and gives $H(A,B+1)$. Increasing both parameters by one keeps all old points.

Let $R_n$ be the atoms reached by walks of **exactly** $n$ steps, allowing repeated vertices. At offset $d$ bilayers in either direction, take $p,q$ from the first $d$ transitions that way. With parameter $M$ the section is empty for $d>M$, and otherwise is

$$
H(p+M-d,\ q+M-d).
$$

The following table gives the exact sections. Count the middle bilayer on the upward side only.

| Walk length | Atoms reached | $M$ on the upward side, $d\ge0$ | $M$ on the downward side, $d\ge1$ |
| --- | --- | --- | --- |
| $2m$ | Lower | $m$ | $m$ |
| $2m+1$ | Upper | $m$ | $m+1$ |

At length zero this is the single starting point. From an even length, a step to an upper atom either goes vertically or comes down from the next bilayer. Below the middle, that descent extends the outward sign string by one, producing the whole new section and containing the old vertical contribution. At or above the middle, descent reverses the last outward sign. The two opposite signs add one to each parameter, so the descent stays inside the section supplied vertically. From an odd length the same argument with upward crossings enlarges the upward side and leaves the downward side unchanged. At the middle the crossing from below completes the enlarged central hexagon. This proves the table by induction.

## 3. Subtract walks of the same parity

The graph alternates lower and upper atoms at every step. Every walk can also be extended by two steps at its endpoint by traversing a vertical bond and returning. Consequently for $n\ge2$ the desired sphere is exactly $R_n\setminus R_{n-2}$.

Counting integer pairs in a square and removing the two triangular corners gives

$$
|H(A,B)|=(A+B+1)^2-\frac{A(A+1)+B(B+1)}2
=\frac{(A+B+1)(A+B+2)}2+AB.
$$

When $M$ increases from $m$ to $m+1$, a pre-existing section at distance $d$ gains $3(2m+2-d)$ points by this formula. The new section at $d=m+1$ contributes $(m+2)(m+3)/2+pq$. Summing over the old sections gives the upward increase $5m^2+13m+9+U(m+1)$. The downward side omits the central section, reducing the polynomial part by $6(m+1)$ and giving $5m^2+7m+3+D(m+1)$. Using the two rows of the table yields the formulas in Section 1, with $a(0)=1$ and $a(1)=4$ directly.

## 4. Specialize to the named sites and sum the series

A layer is hexagonal if its two neighboring letters agree. Otherwise it is cubic. An upper atom has its oblique bonds to the next layer, a lower atom to the preceding one. Reversing the vertical coordinate and exchanging upper and lower atoms brings any upper root to a lower root. Reversing all signs exchanges $p$ and $q$ everywhere and preserves the products.

In ABAC the hexagonal residues are 1 and 3 modulo 4. In ABCACB they are 0 and 3 modulo 6. The specified cubic sites in ABCACB are lower atoms at residues 1 and 4 and upper atoms at residues 2 and 5. In each of these three classes the sign strings after reorientation agree up to a simultaneous reversal of signs, as can be checked in one period. Lean verifies this for every bilayer index, both orientations and all starting coordinates.

In a balanced period of $2b$ transitions there are $b$ signs of each kind. Extending a prefix by that period increases its product by $(p+b)(q+b)-pq=bd+b^2$, since $d=p+q$. Substituting in the even and odd formulas gives

$$
a(n+4b)-a(n)=21b(n+2b)\qquad(n\ge1).
$$

The stacks in the table have $b=2,3,3$. The second difference of this linear increment vanishes, giving exactly the recurrence with $P=4b$. Equivalently, multiplying the series by $(1-x)^2(1-x^P)$ leaves only degrees 0 through $P+2$. Direct substitution in the proved formula gives their coefficients in increasing degree.

| Sequence | Numerator coefficients |
| --- | --- |
| A403005 | 1, 2, 5, 4, 6, 6, 6, 4, 5, 2, 1 |
| A403066 | 1, 2, 5, 4, 6, 4, 6, 7, 6, 4, 6, 4, 5, 2, 1 |
| A403291 | 1, 2, 5, 5, 5, 5, 7, 3, 7, 5, 5, 5, 5, 2, 1 |

The denominator has constant coefficient one. Lean verifies these identities as formal power series over the integers, including all numerator coefficients.

## Sources and verification

James Baker supplied the three empirical formulas and the graph programs. The source versions are [A403005](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403005.seq), [A403066](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403066.seq) and [A403291](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403291.seq). The [first](https://oeis.org/history?seq=A403005), [second](https://oeis.org/history?seq=A403066) and [third](https://oeis.org/history?seq=A403291) public revision histories showed no pending proof when checked on 12 December 2026.

A close precedent is Conway and Sloane's [1997 paper, §4, equation (4.3)](https://neilsloane.com/doc/Me220.pdf#page=20). Joining two distinct lower atoms when they are two bonds apart produces the twelve-neighbor Barlow packing graph. In the same bilayer, differences of distinct oblique displacements give its six horizontal edges. In the two adjacent bilayers, a vertical step and an oblique step give three edges each. Hence the even shells are exactly the Barlow shells. Their formula accounts for this part of the count, including the hexagon sizes and perimeter increments. The odd shells require the unequal depths in Section 2. The proof here establishes both parities directly from the four-neighbor graph.

The coordinate convention also agrees with §2 of DICTO's [loop equality paper](https://doi.org/10.5281/zenodo.24037664). That paper and [Spin Ice and Kagome Magnets on Every Stacking](https://doi.org/10.5281/zenodo.23730421) discuss closed walks and compare several early neighbor counts. [O'Keeffe's 1991 paper](https://doi.org/10.1021/cm00014a025), cited by A403291, concerns site classification. Only its abstract and bibliographic information were available for this check. Searches of the public OEIS records, GitHub and the literature found no earlier proof of the three displayed empirical claims. This is a search result and leaves priority open.

The Lean argument runs from [planar steps](../lean/DiamondSlices.lean) and [walks](../lean/DiamondWalks.lean) through [hexagon counts](../lean/DiamondTally.lean), [finite shells](../lean/DiamondShells.lean), the [direct formula](../lean/DiamondCoordination.lean), [periodicity](../lean/DiamondPeriodic.lean) and [formal series](../lean/DiamondSeries.lean). The [site classification](../lean/DiamondSites.lean) and [occupied crystal graph](../lean/DiamondCrystal.lean) give the [final statements](../lean/DiamondResults.lean) for every specified atom.

The [independent Python check](../checks/diamond.py) enumerates shortest planar offsets and performs breadth-first search. It matches all 154 published terms and every distance through 64 for the three roots. It also checks all 20 positions and orientations in the two periods through distance 24, 32 random finite stacking windows through distance 22, and the shift and generating function identities through index 10,000.

## Inverting a single shell profile

[Recovery theorem](../lean/DiamondInverse.lean) · [Exact multiplicity](../lean/DiamondMultiplicity.lean) · [Dependency audit](../checks/DiamondMultiplicity.txt) · [Enumeration](../checks/diamond_inverse.py)

For a marked lower atom, suppose we know the counts through radius $N$, in order. The formulas in Section 1 let us recover $D(1)$, then $U(1)$, then $D(2)$, then $U(2)$ and so on. Each time the new shell contains just one unknown product. This gives the upper products through $u=\lfloor N/2\rfloor$ signs and the lower products through $d=\lceil N/2\rceil$ signs.

How much of the actual sign pattern has been lost? On either side, call a cut *balanced* if the signs before the cut contain as many positives as negatives. Include the empty prefix if that side is nonempty, and exclude the cut after the last available sign. Let $b_+$ and $b_-$ be the numbers of such cuts above and below the root. Exactly

$$
2^{b_++b_-}
$$

oriented sign windows give the same profile. The count distinguishes the two signs, fixes the marked atom and ignores signs outside the observed window. We take no quotient by relabelings or symmetries.

Indeed, a prefix of length $k$ with counts $p,q$ supplies the sum $k$ and the product $pq$. These determine the unordered pair. After a balanced prefix either next sign gives the same product. At an unbalanced cut, a positive next step increases the product by $q$ and a negative step increases it by $p$. Those alternatives differ. Thus each stretch from a balanced cut to the next one can independently retain or reverse all its signs. This is a bijection, valid even when the last stretch ends early. The two sides are independent.

For example, the four upper signs $+,-,+,-$ have free cuts at 0 and 2. There are four words with the same upper products. Each is a concatenation of two opposite-sign pairs. The Python checker grouped all 131,071 oriented windows at radii 0 through 16 by shell profile and verified the predicted multiplicity of every group.
