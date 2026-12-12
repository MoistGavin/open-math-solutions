# Which translations of a multidimensional subshift are transitive?

**12 December 2026 · Symbolic dynamics · Lean checked**

[Classification](../lean/RankRealize.lean) · [Uniform construction](../lean/OracleTest.lean) · [Finite decisions and least realizations](translation-completion.md) · [Planar proof](../lean/DirectionRealize.lean)

This addresses the multidimensional question in [Numbra’s MathOverflow 512635](https://mathoverflow.net/questions/512635/sets-of-powers-for-which-a-dynamical-system-is-transitive), with the proposed definition using individual integer vectors. The [Left to Solve entry](https://lefttosolve.com/p/mo-512635) groups several questions under one identifier. The statements in [#168836](https://github.com/lefttosolve2/open-math-agents/pull/168836) and [#255176](https://github.com/lefttosolve2/open-math-agents/pull/255176) concern one-dimensional shifts, with a computability assertion in the latter. The theorem below treats all positive ranks and gives a uniform construction from the requested spectrum. Its proof is independent of both submissions and imports only mathlib.

## The answer

Fix any positive integer $r$. Let $G=\mathbb Z^r$, let $X$ be a nonempty subshift over a finite discrete alphabet, and write $\sigma^v x(t)=x(t+v)$. Define $T(X)$ as the set of $v\in G$ for which every two nonempty relatively open sets $U,V\subseteq X$ admit a positive integer $n$ and $x\in U$ with $\sigma^{nv}x\in V$.

For vectors $u,v$, write $\Delta(u,v)$ for the array of all minors $u_i v_j-u_j v_i$. For $u\ne0$ this array vanishes precisely when $v$ lies on the rational line through $u$. In the original question's rank two this is the usual determinant test.

A set $S\subseteq G$ is some $T(X)$ if and only if either $S=G$, or it has the form

$$
 S=\{v\ne0:\ \Delta(u,v)\ne0\text{ for every }u\in D,\quad
              \chi_p(v)\ne0\text{ for every }p\in P\},
$$

where $D$ is a collection of nonzero lattice vectors, $P$ is any set of primes, and for each $p\in P$ there is one nonzero homomorphism $\chi_p:G\to\mathbb F_p$. In words, remove the origin, any collection of rational lines, and at most one congruence kernel per prime. Every possibility has a **binary realization**. Moreover, a single algorithm takes a membership oracle for $S$ and decides the entire finite-pattern language of a binary realization. It needs no presentation of the excluded lines or characters.

The singleton shift realizes $G$. Excluding every rational line gives the empty spectrum. With no exclusions beyond zero, the binary full shift works. In Lean, a zero character disables the corresponding prime. Allowing $0\in D$ is an equivalent shortcut for the empty spectrum.

In the plane, for **any** $E\subseteq\mathbb Z$, one can realize exactly $\{\pm(k,1):k\in E\}$. Keep just those lines and use the second coordinate modulo every prime. Avoiding every prime forces the second coordinate to be $1$ or $-1$. Thus finite nonempty spectra and infinite spectra with arbitrarily large gaps both occur. There are also syndetic spectra, for instance the full lattice with the origin removed.

## Why every subshift has this form

Write $R(U)$ for the displacements $z$ with $x,\sigma^z x\in U$ for some $x$. If $v\in T(X)$, then for every $z$ there is an integer $a>0$ with $av-z\in R(U)$, by transitivity from $U$ to $\sigma^z U$.

A second consequence will let us combine returns. For $u,w\in R(U)$, transitivity from $U\cap\sigma^u U$ to $U\cap\sigma^{-w}U$ gives some $k>0$ for which both $kv$ and $u+w+kv$ belong to $R(U)$.

### Detecting a failed prime multiple

Suppose $v$ is transitive and $pv$ is not, with $p$ prime. Pick nonempty relatively open $B,C$ with no positive $pv$-iterate taking a point of $B$ into $C$. Choose $m>0$ for which $W=B\cap\sigma^{-mv}C$ is nonempty. No positive return $kv$ to $W$ can have $k\equiv-m\pmod p$, since $m+k$ would supply the missing iterate.

Among nonempty relatively open $U\subseteq W$ minimize the number of residues modulo $p$ of positive $v$-return times. Every smaller nonempty relatively open subset has exactly the same residue set. If $a$ represents one such residue, shrink to $U\cap\sigma^{-av}U$. A return to this smaller patch in any represented residue $b$ yields a return to $U$ in residue $a+b$. Thus the residue set is additively closed. A nonzero residue would generate the entire field, including the forbidden residue. Consequently every return $kv$ to $U$ has $p\mid k$, also for negative $k$ by reversing the return.

Define $\chi(z)=a\bmod p$ using any $av-z\in R(U)$. If $bv-z$ also works, combine the first return with the reverse of the second. Both $kv$ and $(a-b+k)v$ return for some $k$, proving $a\equiv b$. Combining returns for two different displacements proves additivity by the same argument. We have $\chi(v)=1$, and $\chi$ vanishes on $R(U)$.

### Why one kernel per prime suffices

For each prime admitting a nonzero character vanishing on the returns of some nonempty open patch, choose one such character. Every transitive $w$ avoids every chosen kernel. Indeed, for each $z$ some $aw-z$ returns to the relevant patch, so $\chi(z)=a\chi(w)$.

If zero is transitive, any two nonempty relatively open sets meet, so applying this to $U$ and $\sigma^{-v}V$ proves every $v$ transitive. Otherwise exclude precisely the rational lines devoid of transitive vectors. Take a nonzero vector $v$ on a remaining line, avoiding all chosen kernels. There are $w\in T(X)$, $a>0$ and $b\in\mathbb Z$ with $aw=bv$. Induct on $a$.

For $a=1$, a nonzero multiple of $v$ is transitive, so $v$ is transitive, reversing the order of the two sets if the multiple is negative. For $a=pc$ with $p$ prime, if $pw$ is transitive, use $c(pw)=bv$. Otherwise the preceding argument guarantees a character was chosen at $p$. Applying it to $aw=bv$ gives $b\chi_p(v)=0$, hence $p\mid b$. Cancel $p$ and use induction. This proves necessity even when infinitely many primes are active.

## Constructing the binary subshift

Give each line label $u$ and each prime label $p$ a distinct positive integer length $\ell_i$. A marker of label $i$ starting at $z$ consists of ones at

$$
 z,\qquad z+\ell_i\mathbf 1,\qquad z+2\ell_i\mathbf 1,
$$

where $\mathbf 1=(1,\ldots,1)$. Impose two types of conditions on every pair of starts $z,t$ carrying the same label.

* For a forbidden line $u$, equal arrays of minors $\Delta(u,z)=\Delta(u,t)$ force $z=t$.
* For an active prime $p$, require $\chi_p(z)=\chi_p(t)$.

Each violation has a finite witness, and translating both starts preserves every rule. This gives a closed invariant subshift. Deleting any ones preserves membership. The zero configuration and each isolated marked triple belong, since three points can carry no two triples with distinct starts.

Translation by zero fails transitivity by disjoint cylinders. A nonzero vector parallel to $u$ cannot give a positive return to the cylinder requiring marker $u$ at zero. If $\chi_p(v)=0$, no positive iterate can connect a prime marker at zero to one at a start with nonzero character. Thus all excluded directions fail.

### Gluing arbitrary finite windows

Fix an allowed vector $v$. Take two cylinder patterns that occur in the subshift and trim the configurations to their respective finite windows. Their supports $A,B$ remain legal. We seek a large $n>0$ such that $A\cup(B+nv)$ is legal and the two windows do not overlap.

Choose a coordinate nonzero on $v$. Initially the supports project into $[-R,R]$. Once their projected centers differ by more than $4R$, a three-term arithmetic progression cannot meet both pieces. Indeed the projected relation $x_0+x_2=2x_1$ would give a nonzero integer multiple of the center difference bounded by $4R$. Thus there are no new mixed markers.

Only finitely many labels occur in either finite support, since two consecutive points of a marker determine its length. For each common line label and pair of starts $z,t$, equality
$$
 \Delta(u,z)=\Delta(u,t)+n\Delta(u,v)
$$
rules out at most one $n$. All such collisions disappear for sufficiently large $n$.

For each common prime label, legality within each piece gives a single character value per piece. Cross-pairs therefore impose the single congruence
$$
 n\equiv\frac{\chi_p(z)-\chi_p(t)}{\chi_p(v)}\pmod p.
$$
The denominator is nonzero because $v$ is allowed. Distinct primes are coprime, so the Chinese remainder theorem supplies arbitrarily large simultaneous solutions. The resulting union realizes both windows at the required positions. Every nonempty open set contains a cylinder, so this proves transitivity and completes the classification.

## A uniform algorithm using just the requested spectrum

The preceding construction uses line and character data. To obtain a subshift directly from a membership oracle for $S$, we must deal with a quantifier over the whole lattice. For example, knowing whether a line contains any point of $S$ can require an unbounded search. The following modification limits the searches made on each finite pattern.

First query $0$. If it belongs to $S$, realizability implies $S=G$, and we use the all-zero singleton. Otherwise use the same markers and the following rules.

Fix a computable surjection $k\mapsto q_k$ from the natural numbers onto $G$, obtained by decoding a vector and returning zero for invalid codes. For starts $z,t$, let
$$
 B(z,t)=\operatorname{encode}(z-t)+\operatorname{encode}(t-z).
$$
This is symmetric and unchanged by translation. If $v\ne0$ then $B(z,t+nv)$ tends to infinity, since the differences are distinct as $n$ varies and the encoding is injective.

* For the line label $u$, apply its old rule to this pair only if none of $q_0,\ldots,q_{B(z,t)}$ is an input point on the line. Here an input point means an element of $S$.
* For each prime $p$, enumerate the characters as $\psi_{p,c}(x)=q_c\cdot x\bmod p$. All characters occur because their values on the coordinate basis determine them. Call index $k$ a rejection of candidate $c$ if $q_k\in S$ and $\psi_{p,c}(q_k)=0$.
* Give each triple $(p,c,b)$ a distinct marker. It is eligible if $b$ is the **first** stage by which every candidate $j<c$ has a rejection among indices $0,\ldots,b$. Eligibility is a finite check. For an eligible label require $\psi_{p,c}(z)=\psi_{p,c}(t)$ only when there is no rejection of $c$ among indices through $B(z,t)$.

These are again closed, translation-invariant, hereditary rules. A rejection permanently disables a candidate for all sufficiently distant pairs. At a fixed prime, the least candidate with no rejection, if one exists, has a unique eligible stage because there are only finitely many earlier candidates. Its rule holds at **every** distance. All earlier candidates are eventually disabled and no later one becomes eligible. Giving the first eligible stage its own label ensures that even short distances between starts of the surviving label obey the same congruence.

### Verifying the resulting spectrum

For $v\in S$, the previous gluing proof works. A line parallel to $v$ is eventually disabled for every cross-pair because $v$ itself is a witness. Other lines cause at most one collision per pair. Each rejected candidate disappears from the finitely many cross-pairs for sufficiently large time. The surviving candidate at a prime is nonzero on $v$ and its rule already holds within both pieces, so it gives at most one congruence. Apply the Chinese remainder theorem as before.

Conversely let $v$ be transitive in this new shift. It is nonzero and its line must meet $S$, since otherwise the corresponding line rule would hold at all distances. Choose any subshift $X$ realizing the input spectrum, solely for this proof. Whenever a prime occurs as a character obstruction for $X$, that character has no rejection, so a surviving label exists at this prime. Its character is nonzero on every input point. It must also be nonzero on $v$, by testing two marker cylinders whose starts differ by an input point. The induction on $aw=bv$ above now applies to $X$. In the cancellation step use the surviving character at that prime. Thus $v\in S$.

### Deciding finite patterns

Specify the required ones and zeros by finite sets $A,B$. Check that they are disjoint. By heredity the pattern occurs exactly when the configuration with support **equal to** $A$ obeys all the rules. Enumerate triples $z,w,t\in A$, decode the only possible marker label having first two points $z,w$, and check the pair rule if that marker occurs at both $z$ and $t$. Every actual pair is inspected. All loops and oracle searches in this procedure have explicit finite bounds. The encoding favors a short correctness proof and can yield large search bounds.

## What if only some translations are specified?

The same construction also works with **no promise** that the requested set is realizable. Its transitive vectors form the smallest realizable set containing the input. In particular, a finite list of required translations and a finite list of forbidden translations admit an exact decision procedure. There is even a finite witness to every inconsistency. The [companion proof](translation-completion.md) gives the rule, its implementation and the proofs of these statements.

## Formal verification and scope

The [rank-independent result](../lean/OracleTest.lean) is `LatticeTransitivity.classification_and_algorithm`. The Lean parameter $d$ indexes rank $d+1$, so $d=1$ gives the plane. The separate [planar classification](../lean/DirectionRealize.lean) uses pairs of integers throughout. The discrete topology is built into `Realizable`. The necessity proof works for general topological alphabets.

The proof starts from [subshifts and returns](../lean/RankBase.lean), isolates [prime obstructions](../lean/RankPrime.lean) and proves [necessity](../lean/RankNec.lean). The [binary markers](../lean/RankMarker.lean), [separation](../lean/RankGeometry.lean) and [congruences](../lean/RankAlign.lean) lead to [realization](../lean/RankRealize.lean). The uniform version adds [finite searches](../lean/OracleBase.lean), [local rules](../lean/OracleSpace.lean), [alignment of markers](../lean/OracleAlign.lean) and [the finite pattern test](../lean/OracleTest.lean).

The executable function `Oracle.accepts` takes one Boolean membership function and two finite sets. Its theorem equates the answer with actual occurrence in the constructed subshift. The construction uses only a finite number of input queries on each instance. It does not require the set of translations to have a computable presentation. If its membership function is computable, then the constructed subshift has a computable language. No conclusion about the converse for an arbitrary realization is needed.

Run `lake env lean checks/UniformExamples.lean` after building the project for nine [worked inputs](../checks/UniformExamples.lean). The [planar](../checks/DirectionRealize.txt), [general](../checks/RankRealize.txt) and [algorithm](../checks/OracleTest.txt) audits report only `propext`, `Classical.choice` and `Quot.sound`.

The third part of the MathOverflow post asks about individual translations in higher dimension. This is the question answered here, without assuming the subshift is sofic. As of 12 December 2026, the post showed no answers. The earlier one-dimensional submissions linked above are relevant to the same post. A search for the higher-dimensional classification in the accessible literature, public code and submission records did not locate an earlier proof or a pending answer for this part. This search does not settle priority.
