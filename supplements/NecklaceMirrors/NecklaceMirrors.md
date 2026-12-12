# Mirrors of binary necklaces with prescribed runs

A supplementary counting problem. No historical priority is claimed.

Fix $a,b>0$ and $1\le r\le\min(a,b)$. Arrange $a$ ones and $b$ zeros on a circle with exactly $2r$ color changes. Identify rotations. Call a necklace **primitive** if no nonidentity rotation fixes it. We count classes equal to their own mirror images and pairs of distinct mirror images. Pages 4–6 compare the two types of reflection axis after doubling the parameters.

## A formula using positive compositions

Write $C(n,k)=\binom{n-1}{k-1}$ for $n\ge k\ge1$, with $C(0,0)=1$ and all other cases zero. For an integer $s$, let $f$ count the solutions of $2i=s$ modulo $r$ and put $p=(r-f)/2$. Define
$$
F(n,r,s)=\sum_{j=0}^{\lfloor n/2\rfloor} C(j,p) C(n-2j,f).
$$
Use the two quantities
$$
T(a,b,r)=C(a,r)C(b,r),\qquad
S(a,b,r)=\sum_{s=0}^{r-1} F(a,r,s)F(b,r,s-1).
$$
For $g=\gcd(a,b,r)$ and the Möbius function $\mu$, set
$$
P=\sum_{d\mid g}\mu(d)T(a/d,b/d,r/d),\qquad
H=\sum_{d\mid g}\mu(d)d\,S(a/d,b/d,r/d).
$$
**Theorem.** The self-mirror count is $H/r$. The number of distinct mirror pairs is $(P-H)/(2r)$.

## Proof

Choose a starting one-run and read clockwise. Record its length $x_0$, the following zero-run length $y_0$, and so on. Thus $T$ counts indexed pairs of positive compositions. Choosing another starting run cyclically shifts both lists together. Any rotation preserving the word sends a one-run start to a one-run start. Conversely, a common cyclic shift preserving both lists produces a rotation preserving the word. Hence primitive necklaces correspond exactly to orbits of size $r$ on the indexed pairs.

A reflection sending one-run $0$ to one-run $s$ sends one-run $i$ to $s-i$. Zero-run $i$ sits between one-runs $i$ and $i+1$, so its image is zero-run $s-i-1$. Conversely, if both sets of lengths agree under these maps, reverse the order of the beads within each corresponding run. The maps agree at every boundary and give a reflection of the circle. This explains the offset in $S$.

For the first list the involution has $f$ singleton indices and $p$ pairs. If the lengths assigned to the pairs sum to $j$ before doubling, the singletons must sum to $a-2j$. This gives $F(a,r,s)$, and the second list gives $F(b,r,s-1)$. Thus $S$ counts indexed tuples together with a reflection parameter.

\newpage

## Why the factor of $d$ is necessary

Every indexed tuple is a repetition of a unique shortest block. If it has $e$ repeats, then $e\mid g$. For each $d\mid g$, repeating a smaller tuple $d$ times enumerates exactly those tuples for which $d\mid e$, each once. Weighting by $\mu(d)$ leaves precisely the primitive tuples because $\sum_{d\mid e}\mu(d)$ is one for $e=1$ and zero otherwise. This proves the formula for $P$.

For a repeated tuple, the two reflection equations depend only on $s$ modulo $r/d$. Each valid parameter for the shorter tuple therefore has exactly $d$ lifts modulo $r$. Consequently the count of tuples marked with a valid parameter and restricted to $d\mid e$ is $d\,S(a/d,b/d,r/d)$. Applying the same divisor sum proves the formula for $H$.

Two distinct parameters would compose to a nonzero common shift, impossible for a primitive tuple. Thus $H$ counts exactly the primitive indexed tuples that admit a mirror symmetry, each once. Dividing by $r$ forgets the starting run. Reflection pairs the remaining necklaces without fixed points, proving the second count. $\square$

## Example and a check on the offset

For $(a,b,r)=(8,8,4)$ the unrestricted count is $35^2=1225$. At $r=4$ an even parameter fixes two indices and swaps the other two, giving $5+3+1=9$ possibilities for a list of sum eight. An odd parameter swaps two pairs, giving three possibilities. The two lists always have opposite parameter parity, so $S=4\cdot9\cdot3=108$.

The only nonzero correction comes from $d=2$. At $(4,4,2)$ one list is unrestricted and the other must be constant, giving $T=9$ and $S=6$. Therefore
$$
P=1225-9=1216,\qquad H=108-2\cdot6=96.
$$
There are **24 self-mirror necklaces and 140 distinct mirror pairs**. Omitting the lift factor would give $102/4$ self-mirror necklaces, an immediate contradiction.

## Independent finite check

Run `python3 check.py` with assertions enabled. The checker enumerates all binary words of lengths 2 through 16. It retains a word only when strictly smaller than every nontrivial rotation, then compares it with the least rotation of its reversal. It tests all 372 feasible triples, including cases with no primitive words. The argument above covers arbitrary lengths.

\newpage

# Which axes pass through beads?

For a primitive self-mirror necklace the reflection is unique. Let $N_h$ count those whose axis fixes $h$ beads. At odd length $n=a+b$ only $h=1$ occurs. At even length $h=0$ means two gaps and $h=2$ means two beads. Regard beads as indexed modulo $n$, so the convention also covers $n=2$.

**Half-path count.** For a length $m$ and an allowed $j$ form a path with $(m-j)/2$ vertices of weight two. Add a weight-one vertex at the left end if $j\ge1$ and another at the right end if $j=2$. Let $Q(m,j,A,R)$ count binary labels of this path with total weight $A$ on ones and $R$ changes between consecutive labels.

Set $c_n=1$ for odd $n$ and $c_n=2$ otherwise. For each divisor $d$ of $g$ put $m=n/d$ and let $j_d=1$ for odd $m$ and $j_d=h$ otherwise. Then
$$
N_h=\frac{1}{c_n}\sum_{d\mid g}\mu(d)\,
 Q(n/d,j_d,a/d,r/d).
$$

**Proof.** Fix the reflection $i\mapsto s-i$ on labeled positions. Its fixed beads solve $2i=s$ modulo $n$. For odd $n$ there is one solution for every $s$. For even $n$ there are two for even $s$ and none for odd $s$. Hence exactly $n/c_n$ parameters give each allowed type.

A word formed by repeating a length-$m$ block $d$ times is fixed precisely when its block is fixed by the same reflection modulo $m$. If $m$ is even the parity of $s$ survives reduction. If $m$ is odd both types reduce to a one-bead axis. This last case matters even when neither end of the original axis passes through a bead.

Fold the block along that axis. Fixed beads become endpoints of weight one and all paired beads become vertices of weight two. Edges across a gap on the axis join equal colors and contribute no changes. All other edges occur in reflected pairs. Thus the path records exactly $a/d$ ones by weight and $r/d$ changes. Unfolding gives the inverse, proving the count $Q$.

For the chosen $s$, Möbius inversion removes proper repetitions just as in the indexed proof. Summing over the $n/c_n$ choices of $s$ now counts each qualifying primitive necklace exactly $n$ times, once for each labeled rotation with its unique reflection. Division by $n$ proves the formula. $\square$

**Example.** Of the 24 self-mirror necklaces with eight ones, eight zeros and eight changes, eight have axes through gaps and sixteen have axes through beads.

**Verification.** Run `python3 axes.py` alongside `check.py`. The program builds path counts by appending either bit while tracking the last bit, weight of ones and number of changes. Direct reflection tests agree for all 372 triples through length 16. Summing the axis counts also reproduces the composition formula for all 5,530 triples through length 40.

\newpage

# Comparing the two mirror axes of binary necklaces

Let $M(a,b,r)$ be the number of primitive necklaces with the specified counts and $L(a,b,r)$ the number admitting a reflection. When $n=a+b$ is even, write $N_2$ and $N_0$ for the numbers with a reflection through two beads or two gaps, respectively. Each reflective primitive necklace has a unique reflection, since two different reflections compose to a nonidentity rotation. Put $\Delta=N_2-N_0$.

## A halving identity

At doubled parameters there is an exact expression in terms of ordinary counts at half size,
$$
\boxed{\Delta(2A,2B,2R)=R\,M(A,B,R)+\epsilon\,L(A,B,R)}
$$
where $\epsilon=1$ if $R$ is odd and $A,B$ are both even, $\epsilon=-1$ if $A,B,R$ are all odd, and $\epsilon=0$ in all other cases.

Thus at doubled parameters axes through beads occur at least as often as axes through gaps. Equality holds **exactly** if $A=B=R$ or if $R=1$ and $A,B$ are both odd. For instance, among necklaces with $(a,b,r)=(8,8,4)$ the difference is $2M(4,4,2)=8$.

The other even-length cases are simple. When $r$ is odd, every reflective necklace has its axis through beads if $a,b$ are odd and through gaps if $a,b$ are even. When $r$ is even and $a,b$ odd, there is no reflection.

## Fixed words before excluding periods

For one fixed axis of type $h$, let $Q_h(a,b,r)$ count labeled words fixed by that reflection, including periodic words. All axes of a common type are conjugate by rotation. Write $D=(Q_2-Q_0)/2$ for even $n$ and set $D=0$ for odd $n$. Put $U=(Q_2+Q_0)/2$ for even $n$ and $U=Q_1$ for odd $n$.

Folding the word at its axis gives a path of paired beads, with a single bead at each endpoint on the axis. A gap on the axis connects identical colors. Every other edge on the circle lies in a reflected pair, so the folded path has $r$ changes. Its endpoints have opposite colors precisely when $r$ is odd. The gap type requires even multiplicities of both colors. The bead type requires odd multiplicities when $r$ is odd and even multiplicities when $r$ is even. This proves the parity assertions. In particular, at even length with $r$ odd,
$$
D(a,b,r)=(-1)^{a+1} U(a,b,r).
$$

\newpage

Let $C(t,k)=\binom{t-1}{k-1}$ for $t\ge k\ge1$ and zero when $t<k$, and put $T(A,B,R)=C(A,R)C(B,R)$. At doubled parameters the endpoints of the folded path agree in color. Starting and ending in ones gives $R+1$ one-runs and $R$ zero-runs. For the gap type there are $A$ ones and $B$ zeros on the path. For the bead type there are $A+1$ ones and $B$ zeros, since both endpoints have weight one. Including the two possible endpoint colors gives
$$
\begin{aligned}
 Q_0(2A,2B,2R)&=C(A,R+1)C(B,R)+C(A,R)C(B,R+1),\\
 Q_2(2A,2B,2R)&=C(A+1,R+1)C(B,R)+C(A,R)C(B+1,R+1).
\end{aligned}
$$
Pascal's identity now gives $D(2A,2B,2R)=T(A,B,R)$.

## Removing repetitions

For $x=(A,B,R)$ use componentwise division and put $g=\gcd(A,B,R)$. The run encoding by two indexed positive compositions and the reflection counts give
$$
R M(x)=\sum_{d\mid g}\mu(d)T(x/d),\qquad
L(x)=\sum_{d\mid g}\mu(d)U(x/d).
$$
Indeed, each primitive necklace gives $R$ distinct indexed pairs by choosing its initial one-run. Divisor inversion removes repetitions since each $d$-fold repeat is determined by its block of size $x/d$. Each fixed reflection $i\mapsto s-i$ on a repeated word reduces to the same parameter modulo the block length, preserving its type if the block length is even and becoming the unique type if it is odd. Averaging over the parameters counts each primitive reflective necklace once. The same argument with the difference of the two axis counts gives
$$
\Delta(2x)=\sum_{d\mid 2g}\mu(d)D(2x/d)
 =\sum_{\substack{d\mid g\\d\text{ odd}}}\mu(d)\bigl(T(x/d)-D(x/d)\bigr).
$$
Here odd block lengths contribute zero to the difference. The second equality pairs $d$ with $2d$ for odd $d$, since all multiples of four have zero Möbius weight.

If $g$ is even, $D(x/d)=T(x/(2d))$ for every odd $d\mid g$. Pairing those terms back gives $R M(x)$. If $g$ is odd, all divisors preserve the parity of each coordinate. The cases above give $D(x/d)=-\epsilon U(x/d)$, proving the claimed formula.

Finally, $0\le L\le M$, so the difference is at least $(R-1)M$, and $M>0$ except when $A=B=R>1$. Indeed, if either color has surplus beads, put all of that surplus in a single run of its color. Its unique longer run prevents any nonidentity rotational symmetry. If $R=1$, then $M=L=1$. These facts prove the equality criterion. In the tied case $R=1$ with both $A,B$ odd, the two counts each equal $(A+B-2)/2$ by the gap formula above and the absence of gap symmetry at half size. $\square$

\newpage

# A second identity determines both counts

Let $\omega=0$ when $A,B,R$ are all even and $\omega=1$ otherwise. The number of reflective classes at doubled size satisfies
$$
\boxed{L(2A,2B,2R)=(A+B-R)M(A,B,R)-\omega L(A,B,R).}
$$
This admits a direct proof without using the signed difference. The two identities together give
$$
\begin{aligned}
2N_2(2A,2B,2R)&=(A+B)M+(\epsilon-\omega)L,\\
2N_0(2A,2B,2R)&=(A+B-2R)M-(\epsilon+\omega)L,
\end{aligned}
$$
where $M,L$ on the right are taken at $(A,B,R)$. For $(4,4,2)$ the half-size counts are $M=4$ and $L=2$. Both correction coefficients vanish. The doubled size has $16$ bead-axis and $8$ gap-axis classes.

## Proof using shortest blocks

The two fixed-word counts for doubled parameters give
$$
U(2A,2B,2R)=T(A,B,R)+C(A,R+1)C(B,R)+C(A,R)C(B,R+1).
$$
Using $R\,C(A,R+1)=(A-R)C(A,R)$ and the same identity for $B$ gives
$$
R\,U(2A,2B,2R)=(A+B-R)T(A,B,R).
$$

Fix a feasible triple $y=(a,b,r)$ with $\gcd(a,b,r)=1$ and write $x=ky$. For each $k\ge1$ partition by shortest block. In an indexed pair with primitive block of size $dy$, the start has exactly $dr$ distinct choices. In the average over reflection parameters, each reflective primitive class contributes one at every admissible repetition. Indeed, if the word has $e$ repeats, it has $n/e$ distinct rotations and $e$ valid axes per rotation, giving $n$ marked words before dividing by $n$. Thus
$$
T(ky)=\sum_{d\mid k} dr\, M(dy),\qquad
U(2ky)=\sum_{j\mid 2k}L(jy).
$$

Apply the preceding formula for $R\,U$ at $x=ky$ and cancel $kr$. Every even divisor of $2k$ is twice a divisor of $k$, and its odd divisors are precisely the odd divisors of $k$. Hence
$$
\sum_{d\mid k}\left(L(2dy)+\mathbf1_{d\text{ odd}} L(dy)\right)
  =\sum_{d\mid k}d(a+b-r)M(dy).
$$
Equality of divisor sums at every $k$ implies equality of the terms at $k$ by induction, subtracting the contributions of proper divisors. Since at least one coordinate of $y$ is odd, $k$ is odd exactly when $\omega=1$. This proves the second identity. $\square$

\newpage

# Review and reproducibility

The run-composition and half-path calculations agree. The offset $s-1$ on zero-runs follows from the reversal of consecutive one-runs. For indexed pairs there are $d$ lifts of a reflection parameter from a $d$-fold repeated block, matching the factor of $d$ in the marked count. For a particular labeled axis the folded path argument holds its parameter fixed, so no extra lift factor enters its inversion. At length two the two circular edges join the same positions and must be counted with multiplicity.

## Direct word checks

The standalone Python script `mirror_check.py` enumerates mixed binary words at lengths 2 through 22. It keeps strict minima under nontrivial rotations, identifies reflection by locating the original word in the doubled reversed word, and reads off the axis type from the parity of that shift. This check needs no formulas for unrestricted words or divisors.

It verified the parity cases for all 506 even-length parameter triples, including 125 doubled triples. For the latter it checks both halving identities, the two individual axis formulas, the lower bound $N_2-N_0\ge (R-1)M$, and every equality case.

Running `python3 mirror_check.py --compare .` alongside the two other scripts also compares the independent half-path and composition formulas for all 5,530 triples of half length at most 40. All checks passed with Python 3.9-compatible code and assertions enabled.

## Lean scope

The formalization starts from Boolean lists modulo rotation. It counts color changes including the closing edge and excludes nontrivial rotational symmetries. Choosing the start just before a one-run produces a list of positive one-run and zero-run lengths. A rotation between two such normalized words must cut at a block boundary. This yields the equivalence of primitive classes in `Bead.necklaceEquiv`.

Reversal followed by a left shift of $k$ positions acts on indices by $i\mapsto n-1-((i+k)\bmod n)$. At even length this fixes two beads for odd $k$ and none for even $k$. Each reflection-fixed run contributes a bead midpoint if its length is odd and a gap midpoint if its length is even. Moving a fixed run to the beginning or end identifies its midpoint type with the shift parity. The proof `Bead.encoded_axis` connects the run statistic to the actual fixed bead positions.

The principal statements are `Bead.halving`, `Bead.unsigned_halving`, `Bead.axis_formulas`, `Bead.lower_bound`, `Bead.tie_iff` and `Bead.tie_one_counts`. The formulas for reflective classes and unordered mirror pairs are checked in `Bead.mirror_counts`. The manifest `sources.json` lists the compilation order. From the package root, run `lake env python3 verify.py` with the pinned Lean and Mathlib versions. Historical priority remains open.
