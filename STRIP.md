# Two changing walls of four squares

This note isolates a special case of the lower bound in [the paper](paper/Squares38-EN.pdf). It gives a short external test of that case without using the four surviving initial groups. It also gives a classification in Lean which does not assume the output of either external search.

## Scope and setup

Remove side 1, use integer cells numbered from 0 and orient both axes so each initial half contains at most 13 vacancies. Suppose the left wall and the bottom wall are both full, each with exactly four squares. Suppose further that **each** direction has another full four-square section with a different set of sizes from its initial wall. The conclusion below only concerns this situation.

[Strip38.lean](lean/Strip38.lean) contains the reduction from these hypotheses. The theorem `FirstNine38.sharpen` allows the axes to be exchanged and the layout to be normalized. It gives necessary conditions on a layout obtained this way. Here are the fixed pieces.

| Side | Left | Bottom |
|---:|---:|---:|
| 35 | 0 | 0 |
| 30 | 0 | 35 |
| 38 | 35 | 0 |
| 27 | 30 | 38 |
| 36 and 37 | 0 | $65$ and $65+r$, with $r$ the lower size |
| 32 and 33 | tile $[73,138)$ | 0 |
| 31 and 34 | tile $[73,138)$ | 32 and 33 respectively |
| 2 | 30 | 35 |
| 3 | 32 | 35 |
| 16 | 57 | 38 |

The last three positions are a normalization. The proof first locates 16 at height 38 or 48. In the latter case one can exchange the upper 16 rows with the lower 10 rows inside $[57,73)\times[38,64)$, moving every square in each part as a group. Nothing crosses the boundary of the region being moved. Sides 2 and 3 fit together in a separate pocket with no room for a larger square. Putting them there does not increase the vacancies in either initial half.

The 24 remaining sizes are $4,\ldots,29$ except 16 and 27. They begin at height at least 54. Their available widths, in order, are

| Starting row | Rows | Width |
|---:|---:|---:|
| 54 | 9 | 16 |
| 63 | 2 | 47 |
| 65 | 2 | $104-r$ |
| 67 | $r-2$ | $138-r$ |
| $65+r$ | $73-r$ | $65+r$ |

There are 23 vacancies left, at most 10 in rows 54 through 68. Two earlier vacancies lie in the pocket and one in row 32 on the right. This leaves at most 11 vacancies in columns 36 through 68 within the remaining region.

## Nine rows of width 16

At each of rows 54 through 62, subtract the widths still active and select a subset of the unused sizes that fits. Charge the remaining width for that row, starting with a budget of 10. The empty subset is allowed. Keep each new side $s$ for exactly $s$ rows, even if its end lies outside the nine rows. This gives 38 possible sequences of start sets and 13 possible sets of sizes used. The recurrence in Lean proves that every qualifying schedule produces a listed sequence. A separate calculation subtracts each selected job directly from all the affected rows.

If 15 is absent, three to five squares start in these rows, all from 4 through 11. At least two have sizes 4 through 7 and one or two have sizes 8 through 11.

If 15 occurs, it is the only size starting here. It begins at height 54 and leaves one vacancy per row. Rows 63 through 68 can therefore have at most one vacancy between them. At least one of rows 63 and 64 is full. A one-cell gap beside 27 or 34 cannot be filled. This fixes the left coordinates of 15, 31 and 34 at 57, 73 and 104.

### The six rows following side 15

No new side smaller than 4 is available. The available width for the new group at row 63 is 32. A vacancy cannot be remedied at 64, as no new square fits into a single hole and no square ends there. Both rows are full. The same reasoning at 65 forces a new group of total size $57-r$ and no start at 66.

At row 67, side 34 ends. The only additional possible ending is a 4 begun at 63. Such a 4 must occupy $[100,104)$, because any interior interval of length 4 would be bounded by pieces continuing through row 67. It could not be refilled with the unique 4 already used.

At row 68 the only possible ending is a 5 begun at 63. If this happens the new group must have size 4, 5 or 6, since the two rows share a budget of one. Size 5 is unavailable. The resulting cases and counts of **row schedules**, ignoring horizontal order, are as follows.

| Start at 68 | Vacancies at 67, 68 | $r=36$ | $r=37$ |
|---|---|---:|---:|
| none | 0, 0 | 4,870 | 3,952 |
| 4 | 0, 1 | 400 | 362 |
| 6 | 1, 0 | 540 | 380 |

In the second case the new square lies in the old interval of side 5, flush with one end. In the last case it occupies the old interval and the single adjacent vacancy on the right. Its left coordinate and that of 5 coincide at 95 if 4 started at 63, or at 99 otherwise. To see the direction of the extension, all cells on the left of 5 in $[72,100)$ or $[72,104)$ remain covered through 67. The square 15 also remains at the left boundary. An extension to the left would collide with one of them. These coordinate restrictions and the three cases are proved in Lean. The counts in the last two columns come from the independent Python calculation.

## External exclusion, in two directions

[checkPinned.py](checkPinned.py) uses only the 84 widths above and rules out both values of $r$. [checkStrip38.py](checkStrip38.py) also tries every horizontal placement in the narrow strip for each of the 38 sequences. This yields 304 placements. For each, count the unused heights above row 62, including the continuation of every piece started in the strip. Across columns 36 through 137 the capacities for the unstarted squares are

- one column of height 36 and 20 of height 73,
- 16 columns of height 75 less the protruding pieces in each column,
- 31 of height 75 and 34 of height 71, in either order of the two groups.

Subtract vacancies already charged in the first twelve strip columns from 11. That is the remaining vacancy allowance for the first 33 columns of this profile. When two placements have the same remaining sizes and capacities, keep the larger allowance. This is safe because the aim is to exclude every possible schedule. There are 116 distinct descriptions before choosing the order on the right. The calculation deliberately allows horizontal placements already excluded by the geometry of side 15.

Both tests treat a square as a job using $s$ units for $s$ consecutive positions. In a feasible schedule choose one minimizing the sum of starts. Advancing a job one position, when possible, cannot increase the vacancy count in an initial segment. Thus after choosing all jobs at the current position, the next nonempty group requires an increase in remaining capacity.

The first algorithm tries simultaneous starts in increasing size order, including the choice to stop. It advances to a capacity change or an ending. In between, a gap costs its width times its duration. A lower bound on this width comes from the largest subset sum not exceeding the space, ignoring future interference. When the space is below 64 the calculation needs only sums below 64. Later additions are positive and cannot bring a discarded larger sum back below 64. The second algorithm reduces the capacity array directly, tries simultaneous starts in descending size order and advances to the next increase in residual capacity. Both check every occupied position and compare the initial and total vacancy costs separately.

All 232 column profiles fail in both algorithms. The visit counts are 6,508,487 and 6,384,408 respectively. The original 84-row calculation and this 102-column calculation are alternative external checks of the same special case. The complete proof excluding side 138 still uses the [global search](prove38.py).

## Reproduction

Use Python 3.10 or later. The first command checks the saved axiom reports and the elementary counts. The next two require Clang or GCC with C++17. Set `CXX` if necessary. They start from the formulas above and repeat the searches.

~~~sh
python -I -S -B -X utf8 checkStrip38.py
python -I -S -B -X utf8 checkStrip38.py --replay
python -I -S -B -X utf8 checkPinned.py
~~~

For a new kernel check use Lean 4.33.1 with the Mathlib revision in the [build record](records/Strip38.check.json) and run the following in that project.

~~~sh
lake env lean --trust=0 -j2 -M5900 lean/Strip38.lean
~~~

See the [Lean reports](records/Strip38.log), [column results](records/checkStrip38.log), [row results](records/checkPinned.log) and [Chinese summary](双向变化后的九行.md).
