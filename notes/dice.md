# How many rolls does it take to align two dice?

[Egg Tarts’s question on Mathematics Stack Exchange](https://math.stackexchange.com/questions/5158194/when-is-it-impossible-to-align-two-rolling-dice) asks when two dice on the infinite square grid can be brought side by side with all matching faces pointing in the same directions. One turn tips one die over an edge. The two dice may never occupy the same square.

There is a quick impossibility test. There is also an exact shortest-play algorithm. **Every solvable position costs at most six extra turns beyond the distance needed just to bring the dice together.** The worst case really requires all six, and the maximum extra cost falls to zero once both coordinate separations reach four.

## The test

Write $(x,y)$ for the displacement from the first die to the second and put $D=|x|+|y|$. Assume $D>0$.

1. Check that the two face arrangements agree up to a rotation of the cube. Dice of opposite handedness cannot be aligned by rolling.
2. Match the three opposite-face pairs across the two dice. This gives a permutation of the three **unsigned** axes. Let $e=0$ for an even permutation and $e=1$ for an odd one.
3. The position is solvable exactly when $D+e$ is odd.

For example, if the faces already point in corresponding directions, the starting separation must be odd. For standard dice with matching handedness, the second and third steps alone suffice.

A quarter-turn interchanges two unsigned axes. Meanwhile one unit move changes $D$ by one. Hence the parity of $D+e$ is invariant, and in a winning position it is odd. The analogous one-die parity property is classical. See Section 2 of Buchin et al., [*On Rolling Cube Puzzles*](https://erikdemaine.org/papers/DiceRolling_CCCG2007/short.pdf). The argument below proves sufficiency with collision avoidance and certifies the minimum number of turns.

## A short proof that the test suffices

In fact one die may stay fixed throughout. Move the first die along a shortest grid path toward the second and stop when the separation reaches one. No collision occurs. Now the relative permutation of the unsigned axes is even. Choose compass directions so the second die lies one cell east of the first.

Write E, W, N, S, U and D for the directions east, west, north, south, up and down. Label the faces of the first die by their **current** directions and give each matching face of the second die the same label. Read the labels on the east, north and up faces of the second die, in that order. The following table lists all twelve possible triples and a way to finish by rolling the first die alone.

| Triple | Rolls | Triple | Rolls |
| --- | --- | --- | --- |
| ENU | Already aligned | WND | SSWNNE |
| DWN | SSEN | ESD | SWWNEE |
| DES | NNES | NDW | SE |
| SDE | WNES | NUE | WSEN |
| SUW | NE | UWS | NWSE |
| WSU | SEEN | UEN | SWNE |

Each row can be checked by following the three labeled faces and the position of the first die. For instance, from SUW roll north, then east. The first die ends just north of the second with east, north and up faces labeled S, U and W. The table proves the six-extra-turn upper bound by hand. Allowing the second die to move as well can shorten the route.

## Sharp worst cases at each displacement

Put $a=\max(|x|,|y|)$ and $b=\min(|x|,|y|)$. Over all solvable initial orientations at that displacement, the maximum shortest length is $D-1$ plus the following correction. Every listed maximum is attained.

| Coordinate separations | Maximum extra turns |
| --- | ---: |
| $a=1, b=0$ | 6 |
| $a\ge 2, b=0$ | 4 |
| $b=1, a\le 2$ | 4 |
| $b=1, a\ge 3$ | 2 |
| $b=2$ | 2 |
| $b=3, a\le 6$ | 2 |
| $b=3, a\ge 7$ | 0 |
| $b\ge 4$ | 0 |

The six-turn example starts with adjacent dice whose orientations differ by half a turn about the line joining their centers. In particular they agree on the two faces perpendicular to that line, but top and bottom are exchanged, as are the other two side faces.

## The exact certificate

Let $F,G$ be the two bijections from world directions to face labels. When they differ by a rotation there is a relative rotation $R$ satisfying $G(d)=F(Rd)$ for all six directions $d$. There are 24 choices of $R$. The relative state is then $(x,y,R)$.

Consider two ways to change the displacement by one unit in a given direction. The first die can advance one way, or the second can advance the opposite way. If $Q$ takes a face’s new direction to its old direction for the first move, the new relative rotations are respectively $Q^{-1}R$ and $RQ^{-1}$. The Lean proof checks these updates on all six faces under each of the eight moves. It also checks the inverse moves. Thus a position that fails the rotation test cannot enter the set of positions that pass.

For each solvable state the certificate proposes a length
$$
 L(x,y,R)=D-1+2k(x,y,R),\qquad k\in\{0,1,2,3\}.
$$
To obtain $k$, fold each coordinate independently by retaining values of magnitude at most six. For larger values keep the sign and replace the magnitude $u$ by $7+((u-7)\bmod 4)$. The resulting pair lies in $[-10,10]^2$. For each pair the file stores a single integer. Its two bits starting at bit $2R$, with rotations indexed from zero, give the proposed $k$.

The entries were found by breadth-first search outwards from the four winning relative positions. The proof verifies the table from its defining conditions, independently of how it was found.

For every noncolliding state satisfying the parity test, the following properties hold.

* At a win, $L=0$.
* For every legal turn leading to state $s'$, $L(s)\le 1+L(s')$.
* At every other state there is a legal turn with $L(s)=1+L(s')$.

The inequality proves that every winning play from $s$ has length at least $L(s)$, by summing it along that play. Conversely, the equality provides a turn decreasing the nonnegative integer $L$ by one. Iterating must reach a win after exactly $L(s)$ turns. This proves sufficiency of the test as well as optimality.

### Why a finite check covers the entire plane

The proof checks the local conditions on $[-11,11]^2$, one layer beyond the table. Given any coordinate, form a sample by retaining magnitudes at most seven and replacing larger magnitudes $u$ by $8+((u-8)\bmod4)$, with the original sign.

The original coordinate and its sample fold to the same table index. The same is true after any of the changes $-1,0,1$ to both. When a coordinate is changed by sampling, both it and its sample have magnitude at least eight, so even their neighbors are within the periodic region. Their absolute values change by the same amount under each turn. Sampling also preserves parity, the distinction between separation one and larger separations, and whether a proposed move causes a collision.

Consequently the score difference for each possible move equals the difference at the sampled position. This transfers all three local conditions from the finite window to the infinite board. It also transfers the maximum over the twelve compatible rotations at each displacement, giving the table of sharp worst cases above.

The periodic threshold is sharp. For the rotation with index 18, the respective delays $k$ at $(6,2)$ and $(10,2)$ are one and zero, although both pass the parity test. Thus the period-four rule cannot be extended down to magnitude six for all states.

## Reproducing the result

The [standalone Lean file](../lean/MSE5158194.lean) contains the complete proof. Its main results are `Dice.can_align_iff`, `Dice.one_die_iff`, `Dice.optimum`, `Dice.worst_case`, `Dice.period`, and `Dice.threshold_sharp`. The executable function `Dice.solve` returns either an impossibility result or an actual shortest list of turns. The theorem `Dice.solve_spec` certifies both outcomes for every starting position on distinct squares.

The examples in [DiceExamples.lean](../checks/DiceExamples.lean) use turn numbers 0 through 3 for the first die moving east, west, north and south, respectively. Numbers 4 through 7 move the second die west, east, south and north, respectively. [DiceAudit.lean](../checks/DiceAudit.lean) reports the axioms of the principal results. The finite checks use Lean’s kernel. The proof was checked with Lean 4.33.1, and the dependency audit found only `propext`, `Classical.choice` and `Quot.sound`.
Run `lake env lean checks/DiceExamples.lean` after building the project to try seven example positions. The [independent search](../checks/dice.py) starts from the four winning relative positions and works backwards by physical rolls. It agrees on all 5,280 compatible entries of the table, and checks all twelve routes in the short proof.

The public Mathematics Stack Exchange post had no posted answers when checked on 12 December 2026. The comments, GitHub searches and earlier rolling-cube literature we checked did not turn up this complete shortest-play solution. This is a limited search, and we welcome earlier references.
