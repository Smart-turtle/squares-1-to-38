# What changes when the bottom chain is released?

The [standalone Lean file](lean/Delay38.lean) proves these lemmas about schedules in a hypothetical packing in 138. The argument sharpens the cases to be checked. The computation that covers all initial sets remains external. In particular, the last theorem, `Border38.optimum`, takes two explicit assumptions.

## A direct test for an advance

Remove the unit square. A job of side $s$ occupies $s$ units of height in each of $s$ consecutive columns. All intervals are half-open and the first column has index 0. Write $g_x(j)$ for residual capacity in column $j$ and $D_x(k)$ for its sum through column $k-1$. A schedule has $D_x(138)=26$. The chosen orientation has $D_x(69)\le13$. Let $A$ be the set of jobs starting at zero and $a=\min A$.

A schedule in `Desk38.fits` meets the capacity and endpoint conditions of the [projection argument](PROOF.md). For $a\le13$ every job is blocked against a move to an earlier start. For $a\ge14$ there is a set $B$ of jobs with sides greater than $a$ whose intervals tile the bottom edge. Jobs outside $B$ are blocked. In either case only a positive start needs testing.

To start job $s$ a column earlier requires $g_x(x_s-1)\ge s$. Any earlier start still overlapping the original interval would also require this. A disjoint earlier start needs at least $s^2$ unused cells, so only sides 2 through 5 require such tests. This proves `Local38.test`.

If a job can move then it belongs to $B$ and $s>a\ge14$. Its immediate predecessor column consumes at least 15 of the 26 unused cells. Hence there is at most one such column and the chain has only one job starting immediately after it. Any allowed advance of that job is by one column. Its original start is at least 70 and $D_x(69)+s\le26$.

## Two wall sums

For $a\ge14$ the first 14 columns have the same jobs, by the endpoint condition. A missing unit of height would cost 14 cells. Thus $A$ and $B$ each sum to 138, and their intersection consists of exactly one member $b>a$ because exactly one bottom interval covers column 0. Consequently
$$\sum_{i\in A\cup B}i=276-b.$$

- If $a\ge31$, the available sides 31 through 38 sum to 276. The missing sides sum to $b\le38$. Only one could be missing, and its size would be $b$, which is already in the intersection.
- A set of sum 138 containing a side at most 26 must have at least five members, since the largest three sum to 111. If $a=26$, five sides at least 26 already sum to at least 140.
- If some member of $B$ has side at most 26, both walls need at least five members. For $a\ge24$ their union has sum at least $24+\cdots+32=252$, while $276-b\le251$.

Thus $a\le30$, $a\ne26$, and an advance of a chain job requires $14\le a\le23$ and $D_x(69)\le25-a$. See `Border38.high`, `not26`, `low` and `rareOfLoose`.

## Moving several jobs at once

Take any feasible $z$ with $z_i\le x_i$ for every job. Write $[u]_0^s=\min(s,\max(0,u))$. Comparing the area in the first $k$ columns gives
$$D_x(k)=D_z(k)+\sum_i i\bigl([k-z_i]_0^i-[k-x_i]_0^i\bigr).$$
Every term is nonnegative. At $k=x_i$, a changed job with $i\ge14$ must move just one column, from $x_i$ to $z_i\ge69$. Its interval in $z$ is contained in $[69,137)$. It contributes $i$ for every $z_i<k\le z_i+i$. Two such intervals cannot overlap, because their combined cost would exceed 26. Their lengths sum to at most 68 and there are at most four. These are `Delay38.ledger`, `unit`, `noOverlap`, `length` and `four`.

Suppose something changes. If a changed job $t$ was blocked in $x$, trying to advance it alone to $z_t$ gives an overloaded column $j<\min(z_t+t,x_t)$. Some old job $i$ covering that column has now left it, since $z$ respects capacity. As all starts moved weakly left, $z_i+i\le j$. Hence a changed job with earliest new end must be unblocked in $x$. The direct test proved there is just one such job $s$. Put $e=z_s+s\ge84$. Every other changed job $t$ satisfies
$$e<\min(z_t+t,x_t),\qquad D_z(e)+s+t\max(0,e-z_t)\le26.$$
If $e-z_t\ge3$ then $t\ge4$, costing at least $12+15>26$. Thus $z_t\ge e-2\ge82$. An overlap of two columns allows only $t=3,4,5$. In particular the first 69 columns agree exactly. See `Delay38.earlier`, `firstEnd`, `structureOf`, `atHalf` and `Border38.costOfChange`. Here $x$ is the compressed schedule with the chain fixed. The original planar coordinates need not coincide with either schedule.

## Exactly which check remains?

`Border38.criterion` splits coverage of the original schedules into two statements.

1. No schedule satisfying the original conditions has $14\le a\le23$ and $D_x(69)\le25-a$.
2. Every remaining schedule with $2\le a\le30$, $a\ne26$ and **all** jobs blocked is one of the ten listed vectors.

The ten listed vectors all satisfy $D_x(69)+a\ge26$. If statement 1 holds, every remaining original schedule has all jobs blocked. This gives both directions of the equivalence. The separate sufficient hypothesis `Delay38.FreeCover` allows a corrected chain. The original rigid search does not enumerate that larger class.

Run the following checks from the repository root. The first reads the saved axiom reports, recomputes the local tests, restores the ten vectors by single-job moves, enumerates wall sets, and tests small instances. The second checks the recursion on small boards by direct integer coordinates, including examples with movable chain members. Neither repeats global coverage.

~~~sh
python -I -S -B -X utf8 checkDelay.py
python -I -S -B -X utf8 checkRecursion38.py
~~~

Compile the Lean file in the versioned Mathlib environment described in the [README](README.md). The [compilation record](records/Delay38.check.json) and [axiom outputs](records/Delay38.log) refer to the single source file. [Local checks](records/checkDelay.log) and [small-board recursion tests](records/recursion.log) are separate experiments. The two variable-capacity examples concern the numerical bounds alone. Their background capacity varies by column and they are not 138-by-138 packings.
