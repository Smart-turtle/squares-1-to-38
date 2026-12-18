# Why the search excludes 138

Here is the short argument and the exact scope of the computational step. Side lengths identify squares uniquely. Unit columns are numbered from 0. Boundaries are treated as half-open when counting area.

### The upper bound and the grid

The [coordinate list](example139.txt) puts all 38 squares in 139. For each of the 703 pairs, one endpoint on at least one axis is at or before the other start. There are 19,019 occupied cells and 302 empty cells.

For integer $s$, $x+s\le y$ implies $\lfloor x\rfloor+s\le\lfloor y\rfloor$. Flooring lower-left coordinates preserves pairwise separation. If the container side is less than 139, the resulting integer endpoints are at most 138. Remove side 1. The remaining area is $19018=138^2-26$. Reflect horizontally and vertically to put at most 13 holes in each of the first 69 columns taken together and the first 69 rows taken together. These two choices do not interfere.

### A necessary one-dimensional schedule

Let $x_s$ be a true horizontal coordinate. A job of size $s$ uses height $s$ for $s$ consecutive columns. Minimize the sum of integral starts $z_s$ over feasible schedules with $0\le z_s\le x_s$ and load at most 138. The true schedule is feasible. Write $g(j)$ for unused height and $D(k)$ for its sum over $0\le j<k$. Moving left can only increase area in each prefix, so $D(69)\le13$ and $D(138)=26$.

A movable job cannot start at $t>0$ with $g(t-1)\ge s$, since it could start one column earlier. Nor can it leave any earlier run of $s$ columns with gaps at least $s$ throughout. A positive start must coincide with an earlier job ending there, as otherwise capacity cannot increase.

Compress both axes independently and exchange axes if needed. Let $A$ be the set starting at zero on the horizontal axis, let $a=\min A$, and let $b\ge a$ be the corresponding vertical minimum. Before the first ending the gap is constant, so $a(138-\sum_{s\in A}s)\le13$. The vertical analogue also holds.

For $a\le13$ keep the horizontal schedule. If $a\ge14$, both initial loads equal 138. Each initial job must actually start at zero, since losing one from the first column or row would cost at least 14 holes. The left and bottom walls are full. If $a=b$, the common smallest square would be at the corner. Its upper and right neighbors, both larger, would overlap just beyond $(a,a)$. Thus $a<b$.

In this second case **restart from the true horizontal coordinates**, fixing every bottom square at its true horizontal start and minimizing the other starts. The left wall remains full with group $A$. The fixed jobs form an end-to-end chain covering $[0,138)$, all with sides greater than $a$. Their positive starts still occur at endings. All jobs of size at most $a$ remain movable.

### The finite computation

For each minimum $a$ and gap $g$ count subsets of larger sides by their sum. The number of initial sets is

$$
\sum_{a=2}^{38}\sum_{g=0}^{\lfloor13/a\rfloor}
[X^{138-a-g}]\prod_{s=a+1}^{38}(1+X^s)=9\,700\,595.
$$

The [standalone program](prove38.py) checks the count, strict mask order and membership in each layer. Starting with $A$, visit the next ending, release all jobs ending there, and try every subset of unused jobs fitting the capacity, including the empty subset. Charge gaps up to the next event against the prefix and total budgets. A job must end by 138. After the last start check the remaining prefix budget through column 68.

The second case carries possible right endpoints of the bottom chain. Initially these are the sides in $A$ greater than $a$. At an event $u$ retain later endpoints. If $u$ is reachable, add $u+s$ for every new job $s>a$. Discard an endpoint only when its suffix cannot be filled by unused sides greater than $a$, or the endpoint is already past. Require 138 at completion. A start that fails the one-column movability test is allowed only if it can extend such a chain. Keeping unions may allow spurious candidates but always preserves the true chain.

Other tests in the program bound the unfillable height by subset sums, compare consecutive gaps before any new job can end, force a disjoint pair among jobs with total height above 138, and bound holes by residue classes or unit-height tracks. Their derivations and bit-width checks are given in the [source audit](搜索代码复核.md). The same set of holes cannot be charged twice. The search makes no assumption about which terminal vectors will occur.

**Computed result.** The [12 recorded parts](records/partMatch.log) give respectively 1, 2, 6 and 1 distinct terminal vectors for the four surviving initial groups of minima 17, 21, 23 and 29. All other groups give zero. Establishing that there are no further outputs is the expensive external step.

### Returning to the plane

For column $j$ put $k=j+1$ and $B=13$ if $k\le69$, otherwise $B=26$. A compressed member $s$ of this column that disappears in the true packing must have $x_s\ge k$. It would lose $s(k-z_s)$ cells in the prefix. All other losses are nonnegative. Consequently, if

$$
s(k-z_s)> B-D(k),
$$

that member is forced in the true column. When the forced sides sum to 138 their vertical intervals must tile the height exactly.

Compare two such full columns. Their common squares occupy the same vertical intervals. Each connected gap between the common intervals has a length representable as a subset sum of each difference set. If the only common sums are zero and the total, the exchanged blocks form a single interval on each side, with identical endpoints.

For example, take the [minimum-29 vector](survivors29A.json). Comparing columns 0 and 31 forces 6 next to 23. Columns 31 and 36 replace the interval formed by 6, 35, 36 with the one formed by 12, 31, 34. Thus 23 sits at one end of that interval. Comparing 36 and 49 forces 38 next to 12 at the opposite end. But columns 36 and 52 require 12, 23, 38 to be consecutive, omitting the intervening 31 and 34. This is impossible.

The [five short arguments](人工复核.md) handle all ten vectors in 19 comparisons. The [independent contact test](touch38.py) removes candidate heights with no possible neighbor at an interior endpoint of a full column. In every case a domain becomes empty. The search program also checks compatibility by constructing all forced tilings from bottom to top. None succeeds. This excludes 138 and finishes the argument with the displayed upper bound.
