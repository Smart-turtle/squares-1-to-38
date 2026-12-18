# How much of the enumeration can Lean check?

[中文说明](首组计数.md) · [Lean source](lean/Census38.lean) · [Python check](checkCensus38.py) · [Counts by smallest side](records/reduced38.json)

In the [axis-parallel problem](PROOF.md), suppose the squares fit in side 138. Then a reference search over **1,385,469** initial sets must return **at least eleven distinct vectors**. Ten specific vectors are known to occur, but each fails the planar test. A packing would therefore require at least one more vector.

The implication has a Lean proof. The upper bound of ten comes from external computation. The Lean source gives a reference recursion, proves preservation of necessary schedules under its pruning rules and verifies the smaller initial list. It does not run that recursion on all the remaining inputs or prove it equivalent to machine code.

| Stage | Initial sets left | Theorem in the source |
|---|---:|---|
| First 69 columns miss at most 13 cells | 9,700,595 | `GridIndex.distinctCount` |
| Choose representatives and use the wall bounds | 3,029,548 | `ReducedMenu.count` |
| Exclude 15,019 short patterns | 1,385,469 | `Fresh38.remaining` |

## What a representative is

After flooring and removing side 1, a square with side $s$ becomes a job of height and duration $s$. Its integer start is $z_s$. The initial set $A$ consists of sides starting at 0. Write $a=\min A$ and $g=138-\sum_{s\in A}s$. The projection has height at most 138 and misses at most 13 cells in the first 69 columns. Each positive start coincides with an ending. Thus the first $a$ columns all have gap $g$.

If $a\ge14$, the [two full walls](DELAY.md) force $a\le30$ and $g=0$. The compression fixes a bottom chain. For $a\le13$, there is no such chain to preserve. In this latter case take all feasible one-dimensional schedules with the half-area bound and at least one initial side at most 13. Maximize

$$\sum_{s\in A}s^2$$

and then minimize the sum of the starts among schedules with that score. An earlier legal move cannot reduce the score. Hence the new schedule is tight. This replacement is solely a necessary one-dimensional condition. Its new starts need not carry the geometry of the original packing. This is harmless because all ten known vectors have $a\ge14$.

Let $t$ be the first positive start. Suppose $s\le13$ starts at $t$ and $t+s\le69$. Let $S$ be a subset of initial sides which have ended by $t$, with sum $p$. If $p\le s\le p+g$, move $s$ to 0 and start every member of $S$ at $\max(t,s)$. This preserves feasibility.

* Before $t$ the other initial jobs take at most $138-g-p$ units after removing $S$.
* From $t$ through $t+s-1$, either the moved $s$ is still running or the displaced group can run, with total height at most $s$. Each displaced side is strictly smaller than $s$ by distinctness and $p\le s$. It also has length at most $t$, so all finish by $t+s$.
* All altered work stays in the first half. The initial score rises since $\sum_{r\in S}r^2<s^2$. The new initial set still contains a side at most 13.

This contradicts maximality. The formal statements are `FirstBest.choose` and `Exchange.forbidden`.

## Why the first gap is so small

If 2 is absent from $A$ and $g\ge2$, it can move to 0 since there is no positive start before column 2. So $g\le1$. If 2 is present, the waste through the first $k\le\min(t,69)$ columns is at least
$$kg+2\max(0,k-2).$$
Consequently $t\le8$. If $g>0$ then $t\le5$. The first arrival is at an ending of an initial job, and its size is at most the released capacity plus $g$.

Here is a short way to check the positive-gap case. For $t=2,3,4$ the bound gives $g\le6,3,2$ respectively. The expired sides include 2 and are at most 4. Their subset sums plus the interval $[0,g]$ cover every integer from zero to the available capacity. Indeed, adding 2 first gives $[0,g+2]$, and each next side is at most 4. The largest possible capacity in these cases is $2+3+4+2=11$. Any first arrival would permit the exchange.

For $t=5$ we must have $g=1$. Sides 3 and 4 cannot be initial, since either would use more than the two remaining cells of the budget before column 5. The expired sides are 2 and 5. Among the integers up to 8, only 4 is outside their subset sums plus $[0,1]$. Starting just 4 leaves four holes in column 5 in addition to the eleven already spent. This also fails.

Thus $g=0$ when 2 is present. At least one further initial side from 3 to 8 is necessary because the release of side 2 alone cannot start a different side. Counting the surviving sets by subset sums gives 3,029,548. See `TightWall.solid` and `ReducedMenu.restrictions`.

## Short exclusions

An entry $(L,j)$ records $g=j\bmod 2$ and the bits of $\lfloor j/2\rfloor$ for initial sides 2 through $L$. The tested values have $8\le L\le18$. The window consists of columns 0 through $L$, inclusive. Larger initial jobs do not expire within it. Their total height is determined by $g$ and the recorded sides. Forgetting their identities may admit extra schedules.

Release the jobs ending at each step. Try every group of unused sizes that fits. Include the empty choice. A new size must exceed the preceding gap by tightness. Before the first nonempty group, exclude the sizes that permit the exchange just proved. Charge every gap against the 13 cells. Failure of this relaxed search excludes all completions of that entry.

The certificate supplies 1,101 blocks with 15,019 entries. Reversing the mask bits within each gap class gives disjoint intervals, so no initial set is counted twice. Expanding through side 18 gives **146,001** codes. Only **133,128** can be completed to the required initial load using sides 19 through 38. Counting these completions with multiplicity removes **1,644,079** sets. This explains the difference between counting patterns and counting actual initial sets.

## Connection to the external proof

`Fresh38.newProjection` produces a new vector from a hypothetical packing. `Fresh38.tenSurvive` preserves the ten known ones. `Fresh38.atLeastEleven` counts distinct outputs of the reference recursion. `Fresh38.minimum` requires the missing upper bound. An alternative theorem, `Fresh38.records`, needs just the following facts.

1. The input list contains 1,385,469 distinct members of the reduced set.
2. The reported list at each input contains every `Classified.raw` vector there.
3. The sum of the lengths of the reported lists is at most ten.

The second point is one-way inclusion. Extra outputs are safe for inclusion and still count against the bound. This formulation avoids any need to assume exact agreement on traversal order or internal event counts. The [external program](prove38.py) covers even the original 9,700,595 initial sets. Its coverage rests on the search argument and the actual execution.

The reduced set retains 5,556,385,539,856 of the 5,561,642,557,236 recorded search events. Removing 85.72% of the roots saves only 0.095% of those events. The 3,929 retained roots with $a\ge14$ alone account for 5,254,466,484,417 events. The reduction is useful for formal verification. It gives little speedup for this particular search.

## Independent checks

The first command checks the [saved Lean log](records/Census38.log) and its [metadata](records/Census38.check.json), recomputes the short exclusions using integer sets, and rebuilds the masks by joining two half-lists. The second also verifies the counters of a full run, such as the one in the [archive](https://github.com/Smart-turtle/squares-1-to-38/releases/tag/v1.0.0). Use the directory containing the 12 parts as the argument. Neither command compiles Lean or repeats the full search.

~~~sh
python -I -S -B -X utf8 checkCensus38.py
python -I -S -B -X utf8 checkCensus38.py MSE38/whole
~~~

[Output with the archive](records/checkCensus38.log) includes SHA-256 values for the remaining masks and counts. Integers are unsigned 64-bit little-endian, in order of increasing minimum and then increasing numerical mask.

## Rebuilding Lean

Use Lean 4.33.1 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). Run these commands from the repository root with a Lean environment that can import the installed Mathlib. If running from a separate Mathlib project, pass absolute paths to the source or script after `lake env`. The two checks are alternatives.

~~~sh
lean --trust=0 -j1 -DElab.async=false -M15200 -o Census38.olean lean/Census38.lean
python -I -S -B -X utf8 buildCensus38.py --jobs 2 --out census-run
~~~

The second command [makes 45 modules](buildCensus38.py). It checks reconstruction of the original text before compiling a shared part, 43 blocks and the final combination in a fresh directory. The [recorded build](records/split38.json) took 3,595.04 seconds with two workers. Each invocation used a limit of 7,600 MB. Reduce the worker count on a machine with less free memory. Use a new directory for the reports.

The single-file check took 6,253.99 seconds. Both builds reported the same 615 distinct declarations. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. This checks their stated types, including hypotheses such as the bound on the number of outputs. The identity of the two logs is a consistency check. These runs use the same Lean kernel.
