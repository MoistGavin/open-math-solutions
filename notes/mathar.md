# Two binomial recurrences and shorter formulas for both

**12 December 2026 · Combinatorics · Lean checked**

[OEIS A137644](https://oeis.org/A137644) · [OEIS A137637](https://oeis.org/A137637) · [Row family A137634](https://oeis.org/A137634) · [Exact numerical checks](../checks/mathar.py)

On 11 December 2026, R. J. Mathar proposed polynomial recurrences for two binomial sums. Both hold from the first index at which every term is defined. Each sequence also satisfies a recurrence that needs one fewer previous term.

| Sequence | First values | Proposed order | Shorter order |
| --- | --- | ---: | ---: |
| $A_n=\sum_{k=0}^n \binom{n+k}{k}\binom{n+k}{n-k}$ | 1, 3, 16, 95, 591 | 4 | 3 |
| $B_n=\sum_{k=0}^n \binom{2k+2}{k}\binom{2k+2}{n-k}$ | 1, 6, 32, 170, 899 | 5 | 4 |

The proof for $B$ has an extra step. A short polynomial identity makes a certain combination of two successive errors vanish. Checking that the initial error is zero then settles the recurrence at every index.

## The two conjectures

For coefficients $c=(c_0,\ldots,c_g)$ depending on $n$, write

$$
R_c(X,n)=\sum_{i=0}^g c_i(n)X_{n-i}.
$$

[Mathar's formula for A137644](https://oeis.org/history?seq=A137644) is $R_a(A,n)=0$ for $n\ge4$, where

$$
\begin{aligned}
a_0&=45n(n-1),\\
a_1&=-2(157n-66)(n-1),\\
a_2&=12(-3n^2+21n-26),\\
a_3&=-2(14n+3)(n-2),\\
a_4&=-4(2n-5)(n-3).
\end{aligned}
$$

[Mathar's formula for A137637](https://oeis.org/history?seq=A137637) is $R_b(B,n)=0$ for $n\ge5$, where

$$
\begin{aligned}
b_0&=-(n+2)(73n-24),\\
b_1&=2(70n^2+184n+211),\\
b_2&=1113n^2+126n+604,\\
b_3&=4(456n^2-525n+122),\\
b_4&=4(310n^2-696n+291),\\
b_5&=2(79n-63)(2n-5).
\end{aligned}
$$

## How to check the certificates

Put $(x)_{\underline j}=x(x-1)\cdots(x-j+1)$, with empty product 1. In every factorial denominator, take $1/m!$ to be zero for a negative integer $m$. The identity $1/(m-1)!=m/m!$ then holds even at the boundary.

The same principle works for both sums. Fix $n$ and write every shifted summand as $T_kW_i(k)$, extending the sums through $k=n$ by zeros. Suppose

$$
D(k+1)T_{k+1}=N(k)T_k,\qquad D(0)=0,\qquad T_{n+1}=0.
$$

To prove $R_c(X,n)=0$, it is enough to exhibit a polynomial $P(k)$ satisfying

$$
\sum_i c_i(n)W_i(k)=N(k)P(k+1)-D(k)P(k).
$$

After multiplying by $T_k$ this is the difference of consecutive terms of $D(k)T_kP(k)$. Summing cancels the interior contributions and both endpoints are zero. No division by a possibly vanishing summand is needed.

## A137644 in three previous terms

For $n\ge3$ take

$$
\begin{aligned}
T_k&=\frac{(n+k-3)!^2}{k!(2k)!\,n!(n-k)!},\\
W_i(k)&=(n)_{\underline i}(n-k)_{\underline i}(n+k-i)_{\underline{3-i}}^2,\\
N(k)&=(n+k-2)^2(n-k),\qquad D(k)=2k^2(2k-1).
\end{aligned}
$$

Factorial cancellation gives the required shift identities. The shorter recurrence $R_c(A,n)=0$ has coefficients

$$
\begin{aligned}
c_0&=-5n(n-1)(70n-113),\\
c_1&=24(n-1)(105n^2-222n+86),\\
c_2&=4(n-1)(-70n^2+183n-122),\\
c_3&=2(n-2)(2n-3)(70n-43).
\end{aligned}
$$

For instance, $n=3$ gives $-2910 A_3+17520 A_2-1624 A_1+1002 A_0=0$, recovering 95. For the general identity use $P(k)=n(n-1)\sum_{j=0}^3 p_j k^j$, with

$$
\begin{aligned}
p_0&=(n-2)(2170n^3-7353n^2+7641n-2260),\\
p_1&=2450n^3-9135n^2+10430n-3338,\\
p_2&=910n^2-2099n+1023,\\
p_3&=70n-113.
\end{aligned}
$$

Expansion gives the certificate identity above. For $n\ge4$, collecting coefficients of the five terms gives

$$
(70n-113)R_a(A,n)=-9R_c(A,n)-2R_c(A,n-1).
$$

Thus Mathar's first recurrence follows. The [Lean proof of the original formula](../lean/A137644Proof.lean) also checks an independent direct certificate of order four.

The same three-term history works for the weighted sum $A_n(v)$ obtained by multiplying each summand by $v^k$. This replaces $N(k)$ by $vN(k)$. The [weighted theorem](../lean/A137644Weighted.lean) gives explicit coefficients and a cubic certificate for every rational $v$. Its leading coefficient

$$
-n(n-1)(v+4)\big((54+16v)n-(87+26v)\big)
$$

is nonzero for $v\ge0$ and $n\ge3$.

## A137637 by propagation of the error

Work more generally with row $d\ge0$ of A137634,

$$
B_n(d)=\sum_{k=0}^n \binom{2k+d}{k}\binom{2k+d}{n-k}.
$$

Here $B_n=B_n(2)$. For $n\ge g$ the data for a recurrence of order $g$ are

$$
\begin{aligned}
T_k&=\frac{(2k+d)!^2}{k!(k+d)!(n-k)!(3k+d+g-n)!},\\
W_i(k)&=(n-k)_{\underline i}(3k+d+g-n)_{\underline{g-i}},\\
N(k)&=(2k+d+1)^2(2k+d+2)^2(n-k),\\
D(k)&=k(k+d)(3k+d+g-n)_{\underline 3}.
\end{aligned}
$$

Let $E_n=R_b(B,n)$. With $d=2$, $g=6$ and $n\ge6$, set $b_{-1}=b_6=0$ and

$$
e_i(n)=n b_i(n)+(n-2)b_{i-1}(n-1).
$$

The linear certificate for $e$ is

$$
\begin{aligned}
P(k)={}&24n^4+124n^3+3648n^2+3272n-1440\\
 &+(560n^3+3188n^2+2062n-1148)k.
\end{aligned}
$$

Expanding in $k$ gives $\sum_{i=0}^6 e_iW_i=N(k)P(k+1)-D(k)P(k)$. Thus $nE_n+(n-2)E_{n-1}=0$. Substitution of $1,6,32,170,899,4764$ gives $E_5=0$. Induction proves the [second conjecture](../lean/A137637Proof.lean).

## One recurrence for every row

Set $g=5$, $t=2n+d$ and $m=n(n+d)$. A constant certificate $P(k)=(t+2)(t+1)(t-1)$ gives $R_q(B(d),n)=0$ for every $d\ge0$ and $n\ge5$, with

$$
\begin{aligned}
q_0&=-(t-1)m,\\
q_1&=2(t^3-1)-6tm,\\
q_2&=6t^3-12t^2+10t+8-9(t+1)m,\\
q_3&=6t^3-36t^2+38t+52,\\
q_4&=4t^3-32t^2+44t+68,\\
q_5&=(t+1)(t-4)(t-7).
\end{aligned}
$$

The [all-row proof](../lean/A137634Rows.lean) checks the polynomial identity and verifies that $q_0\ne0$ throughout this range.

For $d=2$ eliminate $B_{n-5}$ using

$$
24R_s(B,n)=2(79n-63)R_q(B,n)-(2n+3)(2n-2)R_b(B,n).
$$

The resulting [fourth-order formula](../lean/MatharShorter.lean) has coefficients

$$
\begin{aligned}
s_0&=-(n+2)(n^3-6n^2+15n-6),\\
s_1&=3n^4-15n^3+29n^2+23n+32,\\
s_2&=12n^4-54n^3+86n^2+92n+4,\\
s_3&=12n^4-54n^3+102n^2+2n-46,\\
s_4&=2(2n-3)(n^3-3n^2+6n+4).
\end{aligned}
$$

The elimination proves $R_s(B,n)=0$ for $n\ge5$. Direct substitution verifies $n=4$. The leading coefficient is nonzero for $n\ge4$ since $n^3-6n^2+15n-6=(n-2)^3+3(n-2)+8$.

## Homogeneous differential equations

The two ordinary generating functions satisfy explicit linear differential equations with polynomial coefficients. We can prove this directly at every degree, including the low indices where a recurrence has missing terms.

Let $F$ be one of the two generating functions and let $c_i(n)$ be the coefficient of lag $i$ in Mathar's proposed recurrence. Set $j=n-i$. Write $c_i(j+i)=u_i j(j-1)+v_i j+w_i$. The coefficient of $x^n$ in

$
x^i\big(u_i x^2 F''+v_i xF'+w_i F\big)
$

is exactly that lag's contribution, with zero below degree $i$. Sum over $i$ and write $p=x^2\sum_i u_i x^i$, $q=x\sum_i v_i x^i$, $r=\sum_i w_i x^i$. The [coefficient proof](../lean/MatharDifferential.lean) gives

$
pF''+qF'+rF =
\begin{cases}
0 & \text{for } A,\\
48(1+x) & \text{for } B.
\end{cases}
$

For $A$ this is already homogeneous. For $B$ apply $(1+x)\frac{d}{dx}-1$ to both sides. The right hand side vanishes and the coefficient of $F'''$ is $(1+x)p$. In the two cases $p$ begins with $45x^2$ and $-73x^2$, respectively, so neither leading polynomial vanishes. This proves D-finiteness directly. The [formal equations](../lean/MatharDFinite.lean) and [dependency check](../checks/MatharDFinite.txt) give all the coefficients and the two homogeneous statements.

## Verification and provenance

The [common factorial library](../lean/BinomialSupport.lean) and the formalizations of the sums for [A137644](../lean/A137644Core.lean) and [A137637](../lean/A137637Core.lean) handle zero terms, summation limits and the endpoint cancellations. Lean checks the recurrences from the original binomial sums, the initial coefficients and the differential equations. The [recurrence audit](../checks/MatharShorter.txt) includes both families.

The [Python check](../checks/mathar.py) compares all four recurrences against direct sums through $n=100$. It checks the differential equations in degrees 0 through 100 and tests eight rational weights and rows 0 through 16 independently. Both versions of each recurrence reproduce every term in the corresponding OEIS table, all [501 values for A137644](https://oeis.org/A137644/b137644.txt) and [1,001 values for A137637](https://oeis.org/A137637/b137637.txt).

~~~sh
curl -fsSL https://oeis.org/A137644/b137644.txt -o b137644.txt
curl -fsSL https://oeis.org/A137637/b137637.txt -o b137637.txt
python3 checks/mathar.py b137644.txt b137637.txt
~~~

Paul D. Hanna submitted both sequences. The earlier [A137644 entry](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A137/A137644.seq) includes Vladimir Kruchinin’s generating function in terms of an algebraic series. The [A137637 entry](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A137/A137637.seq) already has a generating function with a square root. D-finiteness is therefore expected independently of the particular recurrences. The results here include the exact proposed coefficients, the shorter recurrences and the family identities, with proofs from the finite sums.

The conjectures are credited to R. J. Mathar in [revision 44 of A137644](https://oeis.org/history?seq=A137644) and [revision 7 of A137637](https://oeis.org/history?seq=A137637). Lin Yang and Sheng-Liang Yang's [2020 article](https://doi.org/10.1016/j.disc.2020.111826) studies related path counts and is indexed for A137644. Its full text could only be searched through the OpenAlex index. A search on 12 December 2026 of the two revision histories, Left to Solve, GitHub, Zenodo, OpenAlex and the public web found no earlier proof or pending answer for the two specific recurrences. This search cannot establish priority.
