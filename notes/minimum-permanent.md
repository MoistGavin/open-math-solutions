# The minimum Hessenberg–Toeplitz permanent, and the next possible value

**12 December 2026 · OEIS A403329 · Complete Lean proof**

[Original sequence](https://oeis.org/A403329) · [Conjecture in the revision history](https://oeis.org/history?seq=A403329) · [Minimum](../lean/HessenbergMinimum.lean) · [Uniqueness and second value](../lean/HessenbergSecond.lean) · [Independent check](../checks/minimum.py)

Assign the integers $1,\ldots,n+1$ to the subdiagonal $b$ and the first row $a_1,\ldots,a_n$ in some order. Copy each entry down its diagonal and put zeros below the subdiagonal. The permanent sums the products obtained by choosing one entry from each row and each column. All signs are positive.

**For every $n\ge 2$, a minimum is attained at $b=1$, $a_i=i+1$. For every $n\ge 3$ this assignment is unique, and the next distinct permanent is exactly three larger.** Interchanging the last two entries of the first row gives that second value.

Writing $m_n$ for the minimum, we obtain the recurrence proposed by Fatih Sik for Stefano Spezia’s sequence,

$$
m_0=1,\quad m_1=1,\quad m_2=7,\quad m_3=24,\qquad
m_n=4m_{n-1}-2m_{n-2}\ \ (n\ge4).
$$

At order 1 the subdiagonal is unused, and we put 1 on the diagonal. At order 2 there are four minimizers. At order 3 the change is visible in one pair of matrices.

$$
\operatorname{per}\begin{pmatrix}2&3&4\\1&2&3\\0&1&2\end{pmatrix}=24,
\qquad
\operatorname{per}\begin{pmatrix}2&4&3\\1&2&4\\0&1&2\end{pmatrix}=27.
$$

## 1. Compare two rows exactly

For fixed $b,a$ write $P_j$ for the permanent of the leading $j$ by $j$ block, $P_0=1$. If the first row takes column $i$, then columns $1,\ldots,i-1$ must use rows $2,\ldots,i$ respectively. Thus

$$
P_k=\sum_{i=1}^k b^{i-1}a_i P_{k-i}.
$$

Call $u_i=b^{i-1}a_i$ the block weights. Write $Q$ for the sequence from another assignment with weights $v_i$, and put $T_j=\sum_{\ell=0}^j P_\ell Q_{j-\ell}$. We have the exact comparison

$$
P_n-Q_n=\sum_{i=1}^n(u_i-v_i)T_{n-i}.
$$

Indeed $P(x)=1+U(x)P(x)$ for $U(x)=\sum_{i\ge1}u_i x^i$, and similarly for $Q$. Subtract the two expressions for $P(x)Q(x)$ to get the formula. Only coefficients through degree $n$ matter. Increasing any block weights cannot decrease the permanent.

## 2. Only two candidates remain

If $a_1\ne 1$, exchange $b$ with 1. This can only decrease the block weights, in the weak sense. For the one entry $a_i=1$ moved into the subdiagonal we have $i\ge2$, so the old weight $b^{i-1}$ is at least its replacement $b$. If $a_1=1$, exchange $b$ with 2 instead. Again the affected index is at least 2 and $2b^{i-1}\ge b\,2^{i-1}$. An exchange with the current value does nothing.

We now minimize with $b=1$ or $b=2$. In each case let $Q$ use the remaining entries in increasing order. To prove $P_n\ge Q_n$ for every rearrangement $P$, it suffices that the multipliers $b^{i-1}T_{n-i}$ decrease weakly with $i$. The rearrangement inequality then puts the smallest entries opposite the largest multipliers. The same $T$ occurs on both sides.

For $b=1$, $Q_{j+1}\ge2Q_j$ and $P_{j+1}\ge P_j$. For $b=2$, the increasing row is $1,3,4,\ldots$. Here $Q_1=1$ and $Q_{j+1}\ge2Q_j$ for $j\ge1$, since each block weight after the first is at least twice its predecessor. In either case

$$
T_{j+1}=P_{j+1}+\sum_{\ell=0}^{j}Q_{\ell+1}P_{j-\ell}\ \ge\ bT_j.
$$

In the second case, the only deficit is $P_j$ at $\ell=0$ and $P_{j+1}$ covers it. This proves the ordering claim.

## 3. Compare the candidates

Let $M$ have $b=1$ and row $2,3,4,\ldots$, and let $B$ have $b=2$ and row $1,3,4,\ldots$. Shifting the block-weight recurrence for $M$ gives

$$
M_{j+2}=3M_{j+1}+\sum_{\ell=0}^{j} M_\ell,
\qquad
M_{j+3}+2M_{j+1}=4M_{j+2}\quad(j\ge0).
$$

In particular $M_{j+1}\le4M_j$, including the first two steps by direct calculation. The weights for $B$ start $1,6,16,40,\ldots$. Each is at least twice the previous one, with a surplus of 4 at the first step. Thus

$$
B_{j+2}\ge3B_{j+1}+4B_j.
$$

We have $M_2=B_2=7$, $M_3=24$ and $B_3=29$. For $j\ge2$,

$$
M_{j+2}=4M_{j+1}-2M_j\le 3M_{j+1}+2M_j.
$$

Induction gives $B_n\ge M_n+3$ for all $n\ge3$, as $2M_j\ge 3$ for $j\ge2$. This proves the minimum and its recurrence. The separate value $m_1=1$ explains the threshold $n=4$ in the sequence recurrence.

## 4. Prove the gap of three

Fix $n\ge3$. We show that every other assignment costs at least three more.

* **$b=1$.** Take $Q=M$. Since $P_{j+1}\ge 2P_j$, we have $T_{j+1}\ge 2T_j+P_{j+1}\ge T_j+3$. Subtract $3(n-i)$ from each multiplier $T_{n-i}$. The residual multipliers remain nonnegative and weakly decreasing, so the rearrangement inequality still applies. For the strictly decreasing integer multipliers $n-i$, any unsorted row increases the sum by at least 1. Restoring the factor 3 gives the required gap.
* **$a_1=1$.** The second candidate $B_n$ is already at least $M_n+3$.
* **$b=2$, $a_1\ne 1$.** Exchanging $b$ with 1 produces a row starting at 3 or more. This row differs from the increasing row for $b=1$, so the first case applies.
* **$b\ge3$, $a_1\ge2$.** For $i\ge2$, the block weights are at least $3^{i-1}\ge i+1$. At $i=3$ they are at least 9 instead of 4. All leading permanents dominate $M$, and the third block alone supplies a gain of at least 5.

Finally, swap just $a_{n-1}$ and $a_n$ in the minimizing row. The comparison identity gives a change of $T_1-T_0=4-1=3$, since the first entries are both 2. This proves attainability of the next distinct value.

## Verification and earlier work

[Spezia’s entry](https://oeis.org/A403329) defines the minimization. [Sik’s proposed OEIS revision](https://oeis.org/history?seq=A403329) states the recurrence, and [his computations](https://github.com/FatihSik/oeis/tree/181240b8e73071fd8c23434b31df49b85bf0dd4b/A403325-hessenberg-toeplitz) check through order 15. Malcolm McBratney’s [numerical extension](https://zenodo.org/records/25084620) gives orders 16 through 21. On 12 December 2026 we checked the revision history, GitHub repositories, README files, issues, commits and Lean code, the Left to Solve catalogue, Zenodo, OpenAlex and web searches. These turned up computations for the minimum. We found no prior proof of the all-order minimum or the gap theorem. Priority remains open to correction.

The **maximum** problem A403328 has earlier solutions by [McBratney](https://doi.org/10.5281/zenodo.25092096) and [Bunel Horriere](https://github.com/isaack31/oeis-lean-proofs). The comparison above uses ideas related to that problem. Our result here concerns the minimum.

The [permutation expansion](../lean/HessenbergExpansion.lean) starts with Mathlib’s matrix permanent. [Comparison](../lean/HessenbergComparison.lean), [valid assignments](../lean/HessenbergLabels.lean), [sorting](../lean/HessenbergOrder.lean) and [candidate reduction](../lean/HessenbergCandidates.lean) lead to the [minimum theorem](../lean/HessenbergMinimum.lean). A [strict rearrangement argument](../lean/HessenbergGap.lean) yields [uniqueness and the next value](../lean/HessenbergSecond.lean). See the [minimum audit](../checks/HessenbergMinimum.txt) and [gap audit](../checks/HessenbergSecond.txt).

`python3 checks/minimum.py` checks all 46,233 assignments through order 7 by an independent subset algorithm on the literal matrices. The recurrence agrees with all reported terms through order 21. For a proof replay, see the [build instructions](../README.md#reproduce-the-proofs).
