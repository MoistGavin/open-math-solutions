# Which other translations are forced?

**12 December 2026 · Symbolic dynamics · Lean checked**

[Question and classification](translations.md) · [Decision procedure](../lean/RankFinite.lean) · [Constructive solution](../lean/RankCompletion.lean) · [Independent enumeration](../checks/translations.py)

A binary configuration is an assignment of zero or one to each point of the integer lattice. A nonempty closed translation-invariant collection of configurations is a subshift. A vector $v$ is transitive for the subshift if for every two nonempty relatively open sets $U,V$ there is some $n>0$ and some point of $U$ that is moved into $V$ by translation through $nv$.

Suppose the moves $(1,0)$ and $(0,1)$ must be transitive. The move $(2,0)$ can fail. If we add the requirement that $(1,1)$ be transitive, then $(2,0)$ **has to work**. Yet $(3,0)$ can still fail. The same system can also exclude $(0,6)$ and $(3,3)$.

Here is a way to answer every such question. It also handles arbitrary positive dimension, gives a realizing subshift when possible, and shows that every inconsistent infinite specification contains a finite contradiction.

## The least set of consequences

Write $T(X)$ for the set of transitive vectors of a subshift $X$ over a finite alphabet. For a set $S$ of required vectors in $\mathbb Z^r$, write

$$
F(S)=\bigcap_{X:\,S\subseteq T(X)}T(X).
$$

The family being intersected is always nonempty since a singleton realizes every translation. The key fact is that **the intersection is itself realized by a single binary subshift**. Thus a set $N$ of negatives can be avoided simultaneously precisely when $F(S)\cap N$ is empty.

If $0\in S$, then $F(S)=\mathbb Z^r$. Indeed the identity can be transitive only when the subshift has a single point. Otherwise $0\notin F(S)$, and for any $v\ne 0$ the following two tests together are necessary and sufficient for $v\in F(S)$.

1. At least one $w\in S$ is parallel to $v$. Check whether every two-by-two minor $v_iw_j-v_jw_i$ vanishes.
2. For each prime $p$ dividing every coordinate of $v$, **every** linear form $c\cdot z$ modulo $p$ vanishes on at least one $w\in S$. The witness $w$ may depend on the form.

No other primes need to be checked. For finite inputs the test terminates. It suffices to try primes up to the largest coordinate magnitude and, for each relevant prime, the $p^r$ coefficient vectors with entries from $0$ to $p-1$.

In the plane the second test has a short interpretation. If some required vector is zero modulo $p$, the test passes. Otherwise the reductions of the required vectors must meet every line through the origin in $\mathbb F_p^2$. There are $p+1$ such lines.

For the example, the two axes miss the kernel of $x+y$ modulo 2. Adding the diagonal meets all three lines modulo 2, so doubling either axis is forced. Modulo 3, $x+y$ still avoids zero on all three required vectors. That one form rules out all three proposed negative moves at once.

## Proof of the rule

The [classification](translations.md) permits excluding any lines disjoint from $S$. It also permits one nonzero character $\chi_p$ at each prime, provided $\chi_p(w)\ne0$ for every $w\in S$. Call such a character separating. Its kernel can be excluded without sacrificing any required vector.

A missing line can therefore be removed. A failed second test gives a separating character at a prime dividing all coordinates of $v$. This character sends $v$ to zero, so $v$ can be removed too. These arguments prove necessity.

For sufficiency fix a parallel $w\in S$ and any separating character $\chi_p$. The relation $v_i w=w_i v$ holds for every coordinate $i$. If $\chi_p(v)=0$, applying $\chi_p$ gives

$$
v_i\chi_p(w)=w_i\chi_p(v)=0\qquad\text{in }\mathbb F_p.
$$

Since $\chi_p(w)\ne0$, every $v_i$ is divisible by $p$. This is exactly the situation ruled out by the second test. Thus no allowed kernel can remove $v$, and no allowed line can remove it either.

Moreover, on each line meeting $S$, all separating characters for a fixed prime give **the same exclusion**. They remove precisely the vectors whose coordinates are all divisible by that prime. We may therefore exclude all missing lines and choose one separating character at each prime admitting one. The [binary realization theorem](../lean/RankRealize.lean) constructs a single system with exactly $F(S)$ as its spectrum. This proves the minimum claim and the simultaneous test. It also shows that the family of spectra is closed under arbitrary intersections.

## A finite certificate for every inconsistency

Assume $v\in F(S)$. If $0\in S$, one witness suffices. Otherwise keep one parallel vector. There are only finitely many primes dividing the coordinates of the nonzero $v$. For each such prime and each of its finitely many coefficient vectors, keep one required vector on which the form vanishes. The resulting finite subset $S_0\subseteq S$ already forces $v$.

In particular, if a set $S$ is not itself realizable, then $F(S)\setminus S$ contains some $v$ forced by finitely many members of $S$. Requiring just these members and forbidding $v$ gives the promised contradiction. In the product topology on Boolean membership functions, each contradiction specifies an open cylinder. The space of all realizable spectra is closed.

## Constructing a witness without guessing a character

The [uniform construction](translations.md) originally takes an oracle for membership in a proposed spectrum. Give it the set $S$ of required translations, whether or not that set is realizable. It constructs a subshift $Y$ allowing all of $S$, so $F(S)\subseteq T(Y)$.

Conversely a transitive $v$ in $Y$ must be on a line meeting $S$. Whenever a separating character exists, the first one in the construction’s enumeration imposes its marker rule at every distance. Thus $v$ avoids its kernel. By the same parallel-vector calculation this suffices for both tests. Hence $T(Y)=F(S)$. The singleton case is handled separately when $0$ is required.

The proof of [uniform minimality](../lean/RankCompletion.lean) also supplies a finite-pattern decision algorithm for this particular subshift. For finite $S$, the input oracle simply checks membership in a finite list. The construction is intended for correctness. The coding of distances can make its finite searches large.

## Reproducing the checks

* [Intersection and minimum](../lean/RankClosure.lean) and [the common-prime criterion](../lean/RankImplication.lean)
* [Executable decisions](../lean/RankFinite.lean), [finite witnesses](../lean/RankWitness.lean) and [their dependency audit](../checks/RankWitness.txt)
* [Uniform construction of the minimum and topological closedness](../lean/RankCompletion.lean) and [their audit](../checks/RankCompletion.txt)

After building the Lean project, run the examples and independent Python enumeration.

~~~sh
lake env lean checks/TranslationExamples.lean
lake env lean checks/UniformExamples.lean
python3 checks/translations.py
~~~

The [twelve Lean examples](../checks/TranslationExamples.lean) cover simultaneous constraints, the exceptional origin, three-dimensional inputs and the effect of adding one direction. The Python check separately enumerates all restrictions of the classified spectra to three test windows, then intersects the ones that contain the required points. Every minimum agreed with the decision procedure and appeared among the realizable restrictions.

| Rank | Vectors in window | Distinct restrictions | Required subsets checked |
| ---: | ---: | ---: | ---: |
| 1 | 13 | 18 | 8,192 |
| 2 | 14 | 172 | 16,384 |
| 3 | 12 | 484 | 4,096 |

Primes larger than the largest coordinate magnitude in a window need no separate enumeration. On such a window each nonzero point is a multiple of its primitive generator by an integer invertible modulo the prime. The character can therefore only remove whole lines, already among the choices in this enumeration.
