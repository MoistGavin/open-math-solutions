# Exact random access to A403092

**12 December 2026 · Integer sequences · Lean checked**

[Growth and the spacing rule](hiccup.md) · [Term theorem](../lean/HiccupLookup.lean) · [Run theorem](../lean/HiccupLongest.lean) · [Python implementation](../checks/hiccup_fast.py) · [Independent checks](../checks/test_hiccup_fast.py) · [Term audit](../checks/HiccupLookup.txt) · [Run audit](../checks/HiccupLongest.txt)

Three short searches suffice to read any term of [Benoît Cloitre's sequence](https://oeis.org/A403092). Two of them suffice to find the longest run of unit steps through any given gap. At $n=10^{18}$ the exact answers are

$$
a(n)=1\,000\,001\,310\,369\,410\,492,\qquad L(n)=2\,289\,424.
$$

Here $a(1)=3$. For $i\ge2$, choose $i$ if $i-5$ occurs among earlier terms, or $i-2$ otherwise. Add one to the previous term when the chosen integer occurs, and two when it does not. The first $n$ gaps end at term $n+1$.

## Finding a generation

The [spacing rule](hiccup.md) starts at a missing integer $z$ and describes the spacings between successive omissions through the next starting point $w$. The first spacing is $r+5$. What follows is $d,d-2,\ldots$ as long as the entries are at least 10, then a 5 when $d$ is odd, then 4 and 3. The alignment between the index and the next starting hole gives

$$
w=z+\left\lfloor\frac{(d+1)^2}{4}\right\rfloor+r-8,\qquad a(z+2)=w+1.
$$

Initially $(z,r,d)=(69,7,9)$. At $w$ the next parameters $(r',d')$ are $(r-1,d+1)$ if $r>0$ and $(d-1,d-1)$ if $r=0$.

Group generations into eras, advancing to a new era just after each $r=0$ generation. Within era $s\ge0$ put $q=7\cdot2^s$. Then $d$ increases through the integers from $\max(9,q+1)$ to $2q+2$, with $r=2q+2-d$. The starting hole is given exactly by

$$
\begin{aligned}
24z={}&2d^3+3d^2+32q^2+192q\\
 &-3(d\bmod 2)-12r(r+1)-194d-288s-536.
\end{aligned}
$$

For verification, the formula gives $z=69$ at the start. Replacing $(r,d)$ by $(r-1,d+1)$ increases the right side by $6(d+1)^2-6((d+1)\bmod 2)+24r-192$, exactly $24(w-z)$. When $r=0$, substitute $d=2q+2$ and replace $(s,q,r,d)$ by $(s+1,2q,2q+1,2q+1)$. The increase is again $24(w-z)$. This proves the identity through all transitions.

Given a term index $i\ge71$, double $q$ until the next era starts too late. Then bisect the range of $d$ to find the unique generation with $z+2\le i<w+2$. For smaller indices the original recursion suffices.

## Reading the term

Write $k=i-(z+2)$. Since $a(z+2)=w+1$, the next generation supplies the desired term. If $k<r'+4$, the answer is $w+1+k$. Otherwise set $x=w+r'+5$ and $u=k-(r'+4)$.

A spacing of $b$ contains $b-1$ present integers. The first $m$ descending spacings therefore contain exactly

$$
C(m)=\sum_{t=0}^{m-1}(d'-2t-1)=m(d'-m)
$$

present integers. Find the greatest $m\le\lfloor(d'-8)/2\rfloor$ with $C(m)\le u$ by bisection. Set $v=u-C(m)$ and $b=d'-2m$. The answer is

$$
a(i)=x+1+u+m+c,
\qquad
c=
\begin{cases}
\mathbf{1}_{v\ge3} & b=8,\\
\mathbf{1}_{v\ge4}+\mathbf{1}_{v\ge7} & b=9,\\
0 & b\ge10.
\end{cases}
$$

Each completed spacing accounts for one skipped integer. The small correction handles the final spacings $4,3$ or $5,4,3$.

## Reading the longest run

A spacing of $b$ gives a run of $b-2$ unit gaps. At term $z+2$, just past the last omission of the selected generation, the record is

$$
M=\max\left(d-2,\begin{cases}10&q=7,\\q+4&q>7.\end{cases}\right)
$$

Indeed the first generation gives a run of 10, and direct computation bounds all earlier runs by 10. Later in the first era the initial spacing decreases while the largest tail spacing increases. In each subsequent era the initial spacing of the first generation gives a run of $q+4$, exceeding the previous era's final record $q$. The first spacing can only shrink over the era, and $d$ increases by one each time. This proves the formula by induction.

For $L(n)$ select the generation at $i=n+1$ and again set $k=i-(z+2)$. Only the next generation's first two spacings can improve $M$, since every later spacing is shorter than the second. The record through the requested gap is

$$
L(n)=\max\left(M,\ \min(k,r'+3),\ \min\big(\max(0,k-r'-4),d'-2\big)\right).
$$

The gap crossing an omission separates neighboring runs. This accounts for the difference of one between $r'+3$ and $r'+4$ in the formula.

For example, the generation with $z=343$ has $(q,r,d)=(7,0,16)$, giving $M=14$. At term 345 the sequence has just reached 408. The next generation begins with a spacing of 20. Its first run overtakes 14 at gap 359 and reaches 18 at gap 362.

## Cost and verification

Doubling $q$ and both bisections each use $O(\log n)$ integer operations on $O(\log n)$-bit operands. The Python code keeps a constant number of integer registers outside the fixed initial segment. The complexity counts integer operations. The Lean theorems certify correctness for every index, with the operation count justified here by the search structure.

| Step | Lean source |
| --- | --- |
| Cubic formula and era transitions | [HiccupEras](../lean/HiccupEras.lean) |
| Doubling and bisection | [HiccupSelect](../lean/HiccupSelect.lean) |
| Count of present integers after each spacing | [HiccupTailIndex](../lean/HiccupTailIndex.lean) |
| Exact term at every index | [HiccupLookup](../lean/HiccupLookup.lean) |
| Partial runs and sharp upper bounds | [HiccupRunPrefix](../lean/HiccupRunPrefix.lean) |
| Record at each boundary | [HiccupRecords](../lean/HiccupRecords.lean) |
| Exact longest run in every prefix | [HiccupLongest](../lean/HiccupLongest.lean) |

Run the following commands from the repository root.

~~~sh
python3 checks/hiccup_fast.py 71 10000000 1000000000000000000
python3 checks/test_hiccup_fast.py
~~~

The columns are $n$, $a(n)$ and $L(n)$. Independent direct generation through ten million gaps passed 113,049 comparisons of term and record, including every record change, every index through 100,000 and neighborhoods of generation boundaries. A further 25 tests checked the local recurrence at large indices around powers of ten through $10^{100}$ by binary search for earlier terms.
