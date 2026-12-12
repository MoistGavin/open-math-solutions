# Fixed points and 3-cycles in A403164

This companion uses the decomposition and series from [Increasing cycles in permutations avoiding 123](A403164.md). [BBBOYRE’s earlier proof](https://github.com/BBBOYRE/oeis-lean-proofs/tree/7ee52867d635dba5fd353c647720a2553eb3d89f) establishes the original total count. We make no priority claim for the joint distribution.

Choose a permutation of size $n$ uniformly among those in [OEIS A403164](https://oeis.org/A403164). Its values have no increasing subsequence of length three. Each cycle, when started at its smallest entry, has increasing entries up to the return. Let $J$ be the number of 3-cycles and $K$ the number of fixed points.

**Theorem.** Both statistics take values in $\{0,1,2\}$, and $J+K\equiv n\pmod 2$. With rows indexed by $J=0,1,2$ and columns by $K=0,1,2$, the limiting probability matrices are

$$
\boxed{\qquad
\begin{array}{c@{\qquad\quad}c}
n\ \text{even}&n\ \text{odd}\\[4pt]
\displaystyle\frac1{41}
\begin{pmatrix}9&0&9\\0&18&0\\4&0&1\end{pmatrix}
&
\displaystyle\frac1{20}
\begin{pmatrix}0&9&0\\6&0&3\\0&2&0\end{pmatrix}
\end{array}\qquad}
$$

In particular, the probability of no fixed points tends to $13/41$ for even sizes and $3/10$ for odd sizes. Among permutations with two 3-cycles, the chance of no fixed points tends to $4/5$ along even sizes. For a positive even size, conditional on no 3-cycles, that chance is exactly $1/2$.

## Exact counts come first

Write $N_n(j,k)$ for the number of permutations with $(J,K)=(j,k)$, $f_j(n)$ for the sum of row $j$ and $a_n$ for the total. The bound on $J$ follows from the main proof. Three fixed points would themselves give a forbidden subsequence. All remaining cycles have length two, so $n=3J+K+2r$ for some $r\ge0$. This explains every forced zero.

For example, the counts at sizes seven and eight are
$$
N_7=\begin{pmatrix}0&35&0\\21&0&7\\0&2&0\end{pmatrix},
\qquad
N_8=\begin{pmatrix}35&0&35\\0&54&0\\7&0&1\end{pmatrix}.
$$
The totals are 65 and 132. The difference between the two types of row split comes from two simple operations. In the involution class we toggle a central mark. In each of the other classes we lengthen a diagonal reversal.

The next two pages give recurrences using a fixed number of integer registers. The final page obtains the two limits directly from those recurrences.

\newpage

## 1. Second differences by parity

Let $b_m=\binom{2m}{m}$ and $c_m=b_m/(m+1)$. Write
$\nabla^2 g(n)=g(n)-2g(n-1)+g(n-2)$.
The initial values are $(a_0,a_1,a_2)=(1,1,2)$ and $f_1(n)=f_2(n)=0$ for $n<3$. The recurrence for the three sequences is

$$
\begin{array}{c|ccc}
n&\nabla^2 a(n)&\nabla^2 f_1(n)&\nabla^2 f_2(n)\\ \hline
\rule{0pt}{3.5ex}2m,\ m\ge2 &\dfrac{5m-6}{2}c_{m-1}&(m-2)c_{m-1}&\dfrac{m-2}{2}c_{m-1}\\[4pt]
2m+1,\ m\ge1 & m c_m & b_m/2 & 0
\end{array}
$$

Thus $\nabla^2 a(n)>0$ at every $n\ge2$, including $n=2$ by inspection. The remaining row is $f_0(n)=a_n-f_1(n)-f_2(n)=\binom n{\lfloor n/2\rfloor}$.

**Derivation.** Use $A_j(x)=\sum_n f_j(n)x^n$ and $A=A_0+A_1+A_2$. Put $D=\sqrt{1-4x^2}$ with constant term one, $R=1/D=\sum_m b_m x^{2m}$ and $T=(1-D)/2$. The main proof gives
$$
\begin{aligned}
(1-x)^2(1-x-T)A_1 &= xT(1-x+T),\\
(1-x)^2 D A_2 &= T^3,\\
2x(1-x)^2 A &=(1+3x-2x^2-7x^3)R-(1+x+2x^2-3x^3).
\end{aligned}
$$
Using $D=1-2T$ and $T^2=T-x^2$ gives
$$
\begin{aligned}
2(1-x)^2 A_1 &=(2+x-6x^2)R-(2+x-2x^2),\\
2(1-x)^2 A_2 &=(1-3x^2)R-(1-x^2).
\end{aligned}
$$
To check the first identity, multiply by $D(1-x-T)$ and replace $T^2$ by $T-x^2$. Both sides reduce to $2xT(1-x+T)D$. In the second identity multiplication by $D$ gives $2T^3$ on each side.

For $n\ge3$ the polynomial corrections contribute nothing at degree $n$ in the last two identities or at degree $n+1$ in the formula for $A$. At $n=2m$ the doubled second differences for $a,f_1,f_2$ are therefore
$$
3b_m-7b_{m-1},\qquad 2b_m-6b_{m-1},\qquad b_m-3b_{m-1}.
$$
At $n=2m+1$ they are $b_{m+1}-2b_m,\ b_m,\ 0$. The displayed recurrence follows from $b_{m+1}=2(2m+1)c_m$ and $b_m=(m+1)c_m$. These identities also update the required binomial and Catalan numbers by exact divisions.

\newpage

## 2. Splitting each row by fixed points

A reversal on a finite ordered set of size $s$ has $s\bmod 2$ fixed points. We use this observation twice.

### Involutions

For $j=0$ the main proof identifies the permutations with admissible markings of the positions $0,\ldots,n-1$. Each permutation reverses the marked positions and the unmarked positions separately. If $u$ positions are marked, the fixed-point count is
$$
(u\bmod 2)+((n-u)\bmod 2).
$$
For odd $n$ this always equals one. For $n=2m>0$ the two summands agree. To see why the two possibilities have equal counts, let $P_i$ and $L_i$ count marks among the first and last $i$ positions. Admissibility means $P_{i+1}\le L_i$ for $0\le i<n$.

The inequality at $i$ is equivalent to that at $n-1-i$, since $P_{n-i}=u-L_i$ and $L_{n-1-i}=u-P_{i+1}$. It suffices to check $i<m$. None of these inequalities sees position $m$. Toggling that position is an involution on admissible markings, switching the parity of $u$. Consequently
$$
N_{2m}(0,0)=N_{2m}(0,2)=\tfrac12 b_m\quad(m>0).
$$
The empty permutation contributes $N_0(0,0)=1$.

### One or two 3-cycles

Use the gap decomposition from the main proof. Only the two diagonal cells can contribute fixed points. Both are reversals, of sizes $h,k$, so the count is $(h\bmod 2)+(k\bmod 2)$. Choose one of these two sizes, denoted by $s$, as follows.

* For one 3-cycle the only factors involving $h,k$ in the weight of a shape are $\binom{q+h}{h}\binom{p+k}{k}$, with $pq=0$. Take $s=h$ if $q=0$ and $s=k$ otherwise. The factor involving $s$ is one.
* For two 3-cycles the weight is independent of both diagonal sizes. Take $s=h$.

Write $F_j(n)$ for the count with $s$ even. Increasing $s$ by one preserves the weight and gives a bijection of shapes from even $s$ at size $n$ to odd $s$ at size $n+1$. The inverse always exists because odd $s$ is positive. The rule choosing $s$ is unchanged. Hence
$$
F_j(0)=0,\qquad F_j(n+1)+F_j(n)=f_j(n+1),\qquad j=1,2.
$$
Equivalently, $\sum_n F_j(n)x^n=A_j(x)/(1+x)$. When $n\equiv j\pmod 2$ the two diagonal sizes have equal parity, giving row $(F_j(n),0,f_j(n)-F_j(n))$. Otherwise their parities differ, giving row $(0,f_j(n),0)$. This completes the exact computation.

**Example.** Two 3-cycles first occur at size six. The row totals at sizes six, seven and eight are $1,2,8$. The recurrence gives $F_2(6)=1$, $F_2(7)=2-1=1$ and $F_2(8)=8-1=7$. Thus seven of the eight size-eight permutations in this row have no fixed points. The eighth has two.

\newpage

## 3. Proof of the limiting probabilities

For any count sequence $g$, set $E_m=g(2m)/b_m$, $O_m=g(2m+1)/b_m$ and $\delta_m=O_m-E_m$. The factor
$$
\rho_m=\frac{b_m}{b_{m+1}}=\frac{m+1}{2(2m+1)}
$$
is at most $1/2$ and tends to $1/4$.

**Convergence step.** If $y_{m+1}=\rho_m y_m+w_m$ and $w_m\to w$, then $y_m\to L=4w/3$. Indeed, given $\varepsilon>0$, take $M$ so that $|\rho_m L+w_m-L|<\varepsilon/4$ for $m\ge M$. Iteration gives
$$
|y_{M+r}-L|\le 2^{-r}|y_M-L|+\varepsilon/2,
$$
which is less than $\varepsilon$ for all sufficiently large $r$.

**Row totals.** Divide $\nabla^2g(2m+2)$ and $\nabla^2g(2m+3)$ by $b_{m+1}$, calling the results $U_m,V_m$. The definitions give
$$
\delta_{m+1}=\rho_m\delta_m+U_m+V_m,\qquad
E_{m+1}=\rho_m E_m+2\rho_m\delta_m+U_m.
$$
If $U_m\to u$ and $V_m\to v$, apply the convergence step in this order. It gives $\delta_m\to4(u+v)/3$ and
$$
E_m\to (20u+8v)/9,\qquad O_m\to (32u+20v)/9.
$$
For $g=f_1$ we have $U_m=\rho_m(m-1)/(m+1)$ for $m>0$ and $V_m=1/2$. For $f_2$ the first is halved and the second is zero. The binomial formula gives the limits for $f_0$ directly. This yields
$$
\begin{array}{c|rrrr}
g&f_0&f_1&f_2&a\\ \hline
\lim E_m&1&1&5/18&41/18\\
\lim O_m&2&2&4/9&40/9
\end{array}
$$

**Fixed points.** Write $E_m(g),O_m(g)$ to specify the sequence. For $j=1,2$, use the recurrence for $F_j$ twice to get
$$
\begin{aligned}
O_{m+1}(F_j)&=\rho_m O_m(F_j)+O_{m+1}(f_j)-E_{m+1}(f_j),\\
E_{m+1}(F_j)&=E_{m+1}(f_j)-\rho_m O_m(F_j).
\end{aligned}
$$
If the even and odd limits for $f_j$ are $e,o$, the odd limit for $F_j$ is $4(o-e)/3$ and the even limit is $e-(o-e)/3$. Thus $O_m(F_1)\to4/3$ and $E_m(F_2)\to2/9$. Insert these values into the row splits on page 3 and divide by the corresponding total in the table. This gives both matrices on page 1. $\square$

The Lean proofs use the original permutation counts throughout. The main results are `even_step`, `odd_step`, `strictly_convex`, `free_step`, `joint_support`, `even_law` and `odd_law`. The archive includes separate finite checks by enumeration.
