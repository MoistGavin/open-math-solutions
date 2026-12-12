# Visibility from the moving endpoint of a hexagonal spiral

**12 December 2026 · OEIS A401675 · Complete Lean proof**

[Original question](https://oeis.org/A401675) · [Final statements](../lean/SpiralVisibility.lean) · [Exact finite sum](../lean/SpiralExact.lean) · [Independent check](../checks/spiral.py)

Walk outwards along the hexagonal spiral on the Eisenstein lattice. From your current point, count the earlier points with a clear line of sight. At index 9 you see seven of the nine earlier points. At index 10,000 you see 6,098.

**The visible fraction converges to $6/\pi^2$, about 60.79%.** This proves the limit proposed by Karan Sharma. The observation point moves at every step, often stopping partway along a side. The following bound holds for each individual index $n\ge1$, including all the partial rings,

$$
\left|a(n)-\frac{6n}{\pi^2}\right|\le r\left(47+18\log(2r)\right),
\qquad 3r(r-1)<n\le3r(r+1).
$$

There is also an exact formula with only $2r$ terms. For example, at $n=10^{10}$ it gives $a(n)=6{,}079{,}278{,}325$ using 115,470 terms. The key is that two consecutive members of a cycle of six linear forms encode both the ring and the position on a side.

## 1. Reconstruct the spiral and line of sight

Let $\omega=e^{2\pi i/3}$. Use the same coordinates as [Sharma's program](https://oeis.org/A401675/internal), so $(x,y)$ means $x+y(1+\omega)$. Its coordinates in the basis $1,\omega$ are $(x+y,y)$. Start at $P(0)=(0,0)$. Number the six sides from 0 to 5. With $1\le t\le s$, the $t$th point on each side of ring $s$ is as follows.

| Side | Coordinates $(x,y)$ | Pair of forms giving $(s,t)$ |
| ---: | --- | --- |
| 0 | $(s,t-s)$ | $(x,x+y)$ |
| 1 | $(s-t,t)$ | $(x+y,y)$ |
| 2 | $(-t,s)$ | $(y,-x)$ |
| 3 | $(-s,s-t)$ | $(-x,-x-y)$ |
| 4 | $(t-s,-t)$ | $(-x-y,-y)$ |
| 5 | $(t,-s)$ | $(-y,x)$ |

In particular the first point of ring $s$ is $1-(s-1)\omega$. Each side excludes its starting corner and includes its ending corner. The maximum of $|x|,|y|,|x+y|$ is exactly $s$ on these six sides. Thus the rings are disjoint, there are no repetitions, and the final index of ring $s$ is $3s(s+1)$.

Two distinct lattice points are mutually visible exactly when the gcd of their coordinate differences is one. A common divisor $g>1$ puts a lattice point a fraction $1/g$ along the segment. Conversely, if the differences are coprime, an integer linear combination of them is one. If a fraction $u$ of the displacement has integer coordinates, the same combination shows $u$ is an integer, ruling out $0<u<1$. Adding the second coordinate to the first preserves the gcd. Lean proves the equivalence starting from the open segment in the basis $1,\omega$.

## 2. Count all earlier points in the endpoint's residue class

Fix $n\ge1$, let $r$ be its ring, and write $P(n)=(x,y)$ in the program's coordinates. There are $J=n-3r(r-1)-1$ earlier points of ring $r$. Put

$$
(v_0,v_1,\ldots,v_6)=(x,x+y,y,-x,-x-y,-y,x).
$$

For every positive integer $d$, define $M_d$ to count the earlier points congruent coordinatewise to $P(n)$ modulo $d$. Each linear map in the last column of the table has determinant one. Thus on side $k$ the two congruences to check are just $s\equiv v_k$ and $t\equiv v_{k+1}$ modulo $d$. This remains true for composite $d$.

Write $[E]$ for one when $E$ is true and zero otherwise. Define the nonnegative remainder $\delta(a)=(-a)\bmod d$ and the count

$$
C(a,L)=\left\lfloor\frac{L+\delta(a)}d\right\rfloor .
$$

This counts the integers from $1$ through $L$ congruent to $a$, since their first positive representative is $d-\delta(a)$. For the complete rings set

$$
c=C(a,r-1),\qquad
T(a,b)=\binom c2+[\delta(a)\le\delta(b)]\,c.
$$

Indeed the admissible radii $s$ form a progression with step $d$. At the first radius, the number of admissible positions $t$ is one if the first positive representative of $b$ is at most that of $a$, and zero otherwise. Each subsequent radius adds one to that count. Summing gives $T$.

For the unfinished ring take $L_k=\min(r,\max(0,J-kr))$. Including the center once gives the complete expression

$$
M_d=[d\mid x\ \text{and}\ d\mid y]
+\sum_{k=0}^{5}\left(T(v_k,v_{k+1})+
[r\equiv v_k\pmod d]C(v_{k+1},L_k)\right).
$$

Each earlier point has a nonzero displacement from the endpoint and both coordinates of that displacement have magnitude at most $2r$. Its gcd therefore lies between 1 and $2r$. The divisor sum of the Möbius function $\mu$ is one at gcd one and zero at every larger gcd. Interchanging the finite sums proves

$$
\boxed{\displaystyle a(n)=\sum_{d=1}^{2r}\mu(d)M_d.}
$$

The empty sum gives $a(0)=0$. As a small check, at index 9 the endpoint is $(1,1)$ in the program's coordinates, $r=2$ and $J=2$. The residue counts are $9,2,0,0$, giving $9-2=7$.

## 3. Bound the discrepancy uniformly

Write $u=r/d$. The floor in $c=C(a,r-1)$ gives $|c-u|\le1$. The count $T$ is either $c(c-1)/2$ or $c(c+1)/2$, so

$$
|T-u^2/2|\le (|c-u|(c+u)+c)/2 \le 3u/2+1.
$$

Each partial side contributes at most $u+1$. Summing over the six sides with the possible central point gives $|M_d-3u^2|\le15u+13$. The ring endpoints imply $|3r^2-n|\le3r$, hence

$$
\left|M_d-\frac{n}{d^2}\right|\le18\frac rd+13.
$$

Write $H_N=\sum_{d=1}^N1/d$. Since $|\mu(d)|\le1$, the finite sum differs from $n\sum_{d\le2r}\mu(d)/d^2$ by at most $18rH_{2r}+26r$. The absolutely convergent sum over all $d$ is $1/\zeta(2)=6/\pi^2$. The omitted tail, after multiplication by $n$, is at most $n/(2r)\le3r$, by telescoping $1/d^2\le1/(d-1)-1/d$.

Using $H_{2r}\le1+\log(2r)$ yields the stated bound. Since $n\ge r^2$ and $r$ tends to infinity, division by $n$ proves

$$
\lim_{n\to\infty}\frac{a(n)}n=\frac6{\pi^2}.
$$

## Scope, sources and checks

The density $6/\pi^2$ is classical. For context, Baake, Grimm and Warrington discuss [visible points of a lattice](https://arxiv.org/abs/math-ph/9903046). Bárány, Martin, Naslund and Robins study [primitive points in dilations of rational polygons](https://doi.org/10.4153/S0008439520000090). The counting formula here follows the actual endpoint around the hexagon and includes the precise part of the last ring already visited.

The [OEIS source snapshot](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A401/A401675.seq) credits Karan Sharma. Its [public revision history](https://oeis.org/history?seq=A401675) still described the limit as an observation when checked on 12 December 2026. Searches of public OEIS records, GitHub including Left to Solve submissions, Zenodo and the literature found no earlier proof or pending answer for this spiral. [A401897](https://oeis.org/A401897) is a related Gaussian disk question with separate proof work. These checks leave priority open.

The Lean proof starts with [spiral coordinates](../lean/SpiralGeometry.lean), [residue classes](../lean/SpiralResidues.lean) and [partial sides](../lean/SpiralArcs.lean). It proves the [exact sum](../lean/SpiralExact.lean), the [uniform residue estimate](../lean/SpiralError.lean), the [Möbius series and tail bound](../lean/SpiralDensity.lean), and the [discrepancy and limit](../lean/SpiralLimit.lean). The [final theorems](../lean/SpiralVisibility.lean) use the open-segment definition of visibility.

The [independent check](../checks/spiral.py) walks the spiral in the basis $1,\omega$ and computes coordinate gcds against every earlier point. It verifies all 10,001 entries of [Sharma's table](https://oeis.org/A401675/b401675.txt) and compares 769,892 individual residue counts against the closed expression. The much larger example above uses the proved formula.
