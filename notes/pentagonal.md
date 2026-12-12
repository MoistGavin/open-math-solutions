# Why 144 is the exact common divisor

**12 December 2026 · Number theory · Exactness for every positive even exponent · Lean checked**

**Earlier work and scope.** The [11 December proof by joaquinkeonimenendez-ops](https://github.com/joaquinkeonimenendez-ops/oeis-conjecture-proofs/blob/fffebe412b790c1975aedbf43c5109d9279bb3b0/writeups/A403338.md) gives the exact gcd 144 for exponent 12 and a common divisor for every positive even exponent. Section 5 reports numerical evidence for general exactness and explicitly leaves it unproved. Here we prove that exactness statement for every exponent in the family.
[Source question](https://oeis.org/A403338) · [Complete proof](../lean/PentagonalContent.lean) · [Theorems and axioms](../checks/PentagonalContent.txt)

Karan Sharma’s [A403338](https://oeis.org/A403338/internal) records a divisibility pattern tested through index 10,000. Every term after the initial 1 is a multiple of 144. The first few terms actually suggest a larger common divisor. The gcd through index 6 is 1,872. Including index 7 removes the extra factor of 13.

## Result

For a positive integer $r$, define $F_r$ by the formal identity

$$
F_r(q)\prod_{m\ge1}(1-q^m)
=\sum_{k\in\mathbb Z}(-1)^k(6k+1)^{2r}q^{k(3k+1)/2}.
$$

The greatest common divisor of the coefficients of $q^n$ for **all** $n\ge1$ in $F_r$ is

$$
2^{3+v_2(r)}3^{1+v_3(r)}.
$$

Here $v_p(r)$ counts the factors of $p$ in $r$. Equivalently, start with $24r$ and discard every prime other than 2 and 3. For $r=6$, the exponent is 12 and this gives exactly $144$.

| Exponent $2r$ | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Gcd | 24 | 48 | 72 | 96 | 24 | 144 | 24 | 192 | 216 |

## Proof

Write $P$ for the product and $T$ for the sum. Euler’s pentagonal number theorem gives the same sum for $P$ with the weights $(6k+1)^{2r}$ replaced by 1. The constant coefficient of $P$ is 1, so $P$ and its inverse have integer coefficients. Multiplication by either preserves coefficient-wise divisibility. Consequently $F_r-1$ and $T-P$ have the same common divisors.

The exponents $k(3k+1)/2$ are distinct as $k$ ranges over the integers. Indeed equality for $k$ and $j$ would give $(k-j)(3k+3j+1)=0$, and the second factor cannot vanish. We are left with the gcd of

$$
((6k+1)^2)^r-1 \qquad(k\in\mathbb Z).
$$

For any prime $p>3$ we can choose $k$ with $6k+1\equiv0\pmod p$. The corresponding difference is $-1$ modulo $p$. This rules out every prime except 2 and 3.

Now $x=(6k+1)^2$ satisfies $24\mid x-1$, since $x-1=24\cdot k(3k+1)/2$. For $k\ne0$, lifting the exponent at $p=2,3$ gives

$$
v_p(x^r-1)=v_p(x-1)+v_p(r).
$$

The condition at 2 holds because $x\equiv1\pmod4$. At $k=-1$ we have $x=25$, so $x-1=24$ attains both minima at once. The term with $k=0$ is zero and puts no restriction on divisibility. This proves the formula.

## Proof coverage and provenance

The theorem `PentagonalContent.a403338_literal` states the result using the actual infinite product and the two-sided sum. The file constructs the quotient over the integers, proves uniqueness and establishes both directions of the common-divisor criterion. `PentagonalContent.exact_content` is the general theorem.

The weighted series go back to Ramanujan. Berndt and Yee’s [paper on page 188 of the lost notebook](https://doi.org/10.1017/S0017089502001076) supplies context for the Eisenstein-series identities. The argument above works directly with the generating function and does not need those identities. The [OEIS snapshot](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403338.seq) described the 144 observation as empirical. A search of GitHub repository descriptions and READMEs on 12 December 2026 located the earlier [Lean development](https://github.com/joaquinkeonimenendez-ops/oeis-conjecture-proofs/blob/fffebe412b790c1975aedbf43c5109d9279bb3b0/Oeisproofs/A403338.lean) after the initial publication of this note. Its theorem `family` gives divisibility for every exponent and `gcd_a` gives a sharp witness for exponent 12. The distinction here is the proof of sharpness for every positive even exponent. Historical priority for that extension remains open to correction.

## Independent arithmetic check

[The short Python program](../checks/pentagonal.py) divides the two series using integer arithmetic. It matched all 10,001 entries of [Sharma’s table](https://oeis.org/A403338/b403338.txt), including the constant term.

```sh
curl -fsSL https://oeis.org/A403338/b403338.txt -o b403338.txt
python3 checks/pentagonal.py b403338.txt
```

A caution about finite samples comes from exponent 78. Through index 256 the gcd is 5,688. At index 260 it drops to 72. Before then all the nonzero bases in the relevant weighted differences are coprime to 79, so Fermat’s little theorem inserts a spurious factor of 79. At $k=13$, the base is 79 itself and the index is 260.
