# A quartic for ternary words with a prefix constraint

**12 December 2026 · Enumerative combinatorics · Lean checked**

[OEIS A321839](https://oeis.org/A321839) · [Smirnov's conjecture](https://oeis.org/A321839/a321839_1.txt) · [Lean theorem](../lean/TernaryResult.lean) · [Exact degree](../lean/TernaryDegree.lean) · [Python computation](../checks/ternary.py)

Take words over the ordered alphabet $a,b,c$ that contain all three letters. At every prefix, each letter that has appeared must occur at least as often as every later letter in the alphabet. Let $a_n$ count the words of length $n$ and put $A=\sum_{n\ge0}a_nx^n$. All six permutations work at length 3. The series begins

$$
A=6x^3+12x^4+35x^5+87x^6+232x^7+599x^8+\cdots.
$$

**Theorem.** The quartic proposed by Mikhail Smirnov on 23 November 2026 holds for $A$. It determines a unique integer power series, and the algebraic degree of $A$ over $\mathbb Q(x)$ is exactly four.

## A short formula

Let $t$ and $s$ be the zero-constant-term solutions of

$$
t=x(1+t+t^2),\qquad s=x(1+s^2).
$$

Then $DA=pt+qs+r$ with

$$
\begin{aligned}
D&=x(1-x)^2(1+x)(1-2x),\\
p&=(1-2x)(1+x-3x^2+3x^3-x^4-2x^5+2x^6),\\
q&=x(1-x)^2(1+x)(1+x^2),\\
r&=x(-1-x+5x^2-x^3-2x^4+x^5).
\end{aligned}
$$

The key is that the continuation count once all letters have occurred factors into two functions of a single gap each.

## Counting suffixes

Write $(a,b,c)$ also for the three current letter counts. Every prefix of a valid word satisfies

$$
b\le\max(1,a),\qquad c\le\max(1,b).
$$

For instance, two copies of $b$ before the first $a$ would make that first $a$ impossible. These two inequalities imply the required prefix condition. Imposing them at every step and requiring positive final counts thus gives exactly the original words.

In an ordered state $a\ge b\ge c$, first allow the word to stop at any time. The series for these suffixes is

$$
F(a,b,c)=\frac{(1-t^{a+1-b})(1-t^{b+1-c})}{1-3x}.
$$

To check this, set the value to zero on any forbidden step. The displayed formula already vanishes on each adjacent forbidden state. Substitute it in

$$
F(a,b,c)=1+x\bigl(F(a+1,b,c)+F(a,b+1,c)+F(a,b,c+1)\bigr).
$$

Writing $u=t^{a-b}$ and $v=t^{b-c}$, the residual after multiplication by $1-3x$ is $-(u+v-tuv)(t-x(1+t+t^2))=0$. The factor $x$ in the recurrence determines each coefficient from earlier ones. Likewise $B(a,b)=(1-s^{a+1-b})/(1-2x)$ counts ordered two-letter suffixes, by the corresponding two-step equation.

For $a\ge b>0$ and $c=0$ we need a $c$ eventually. Put $E(a,b)=F(a,b,0)-B(a,b)$. This also counts the ordered continuations from $(a,0,0)$ in which $b$ comes before $c$.

For $(j+1,0,1)$ let $W_j$ count the completions. For $(j+1,0,0)$ let $H_j$ count the extra completions in which $c$ precedes $b$. The first step gives

$$
W_j=x(W_{j+1}+F(j+1,1,1)),\qquad H_j=x(H_{j+1}+W_j).
$$

With $R=1/(1-x)$ and $L=1/(1-xt)$, direct substitution gives

$$
W_j=\frac{x(1-t)}{1-3x}(R-t^{j+1}L),\qquad
H_j=\frac{x^2(1-t)}{1-3x}(R^2-t^{j+1}L^2).
$$

Now split the original word by its first letter. The possible continuations starting with $a$, $b$ or $c$, respectively, give

$$
A=x\left(E(1,0)+H_0+x(E(1,1)+xF(1,1,1))+x(W_0+xF(1,1,1))\right).
$$

For example, after $b$ the next letter must be $a$ or $c$. After $bc$ it must be $a$. This accounts for the middle term. Simplifying with the two quadratic equations gives the short formula above.

The formal proof starts with [literal words and prefix counts](../lean/TernaryWords.lean), [finite enumeration](../lean/TernaryEnumeration.lean) and [the suffix equations](../lean/TernarySeries.lean). It constructs the [quadratic series](../lean/TernaryRoots.lean), checks [both gaps](../lean/TernarySuffix.lean) and [every boundary state](../lean/TernaryFormula.lean), then proves the [short formula](../lean/TernaryLinear.lean).

## The quartic and its exact degree

Set $u=2xt-(1-x)$ and $v=2xs-1$. Their squares are $\delta=(1+x)(1-3x)$ and $\epsilon=1-4x^2$. Define

$$
Y=2xDA-2xr-p(1-x)-q=pu+qv.
$$

Squaring twice gives

$$
(Y^2-p^2\delta-q^2\epsilon)^2-4p^2q^2\delta\epsilon=0.
$$

The left side is precisely $16x^3(1-2x)^2$ times [Smirnov's polynomial](https://oeis.org/A321839/a321839_1.txt). The [radical identity](../lean/TernaryRadicals.lean) and [coefficient expansion](../lean/TernaryPolynomial.lean) verify every term. Cancel the nonzero factor. Subtracting the polynomial evaluated at two solutions leaves their difference times a series with constant term $-1$, proving uniqueness.

For exact degree, $\delta$, $\epsilon$ and $\delta\epsilon$ each have a simple rational root at $-1$ or $1/2$. None is a rational square. Thus $1,u,v,uv$ are independent over $\mathbb Q(x)$. In a relation of degree at most three in $Y$, the $uv$ term forces the quadratic coefficient to vanish. The $u$ and $v$ terms then force the cubic coefficient to vanish because $p^2\delta$ and $q^2\epsilon$ differ already at zero. The remaining coefficients vanish as well. Since $Y$ is an affine expression in $A$ with nonzero slope, this proves exact degree four.

Lean verifies the [root multiplicities](../lean/TernarySquares.lean), [independence](../lean/TernaryBasis.lean), [cubic exclusion](../lean/TernaryCubic.lean) and [exact degree](../lean/TernaryDegree.lean) after clearing denominators.

## Computing a table

The [Python check](../checks/ternary.py) uses a linear number of integer operations. Differentiating the two quadratic equations gives the following coefficient rules, with $t_0=s_0=0$ and $t_1=s_1=1$.

$$
(n+3)t_{n+2}=(2n+3)t_{n+1}+3nt_n,\qquad
(n+3)s_{n+2}=4ns_n.
$$

Read degree $n+1$ of $DA=pt+qs+r$ to get $a_n$. The Python implementation agrees with direct prefix counting through length 100 and all 2,100 [OEIS table entries](https://oeis.org/A321839/b321839.txt). It also evaluates the full quartic through degree 2,102. These computational checks supplement the formal proof.

~~~sh
curl -fsSL https://oeis.org/A321839/b321839.txt -o b321839.txt
python3 checks/ternary.py b321839.txt
~~~

Alois P. Heinz introduced the sequence and Václav Kotešovec supplied an order-seven recurrence. Smirnov's [OEIS submission](https://oeis.org/history?seq=A321839) and [research log](https://github.com/mindscanlabs/NAI-track-record/blob/761f927485e6c8999f2c965123c39dc5dcd3127b/oeis-findings/README.md) describe the proposed algebraic equation. [Banderier and Wallner](https://dmg.tuwien.ac.at/mwallner/Jenga/BanderierWallnerFPSAC2021.pdf) study a related prefix condition with a varying alphabet and exactly three copies of each letter. A search of the public OEIS histories, GitHub, Zenodo, Left to Solve, SeqFan and accessible literature on 12 December 2026 found no prior proof or pending answer to the ternary quartic conjecture. This search cannot establish priority.
