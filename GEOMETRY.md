# Why one search records two vectors and the other records ten

[中文说明](#为什么一套记录有两行另一套有十行) · [Reproduction script](checkGeometry38.py) · [Saved computation](records/geometry38.json)

The [argument in the paper](paper/main.tex) uses the projection search, which postpones the planar test until the end. It emits ten start vectors at four initial sets. All ten violate vertical constraints. A different implementation checks some geometric conditions before reaching the end. It need only preserve a path from a genuine packing. Its list of horizontal vectors can be shorter.

In that other search the original routine stopped at the first horizontal leaf. The only root needing a second pass for that reason was $A=\{23,25,29,30,31\}$, mask 3800039424. The archive contains `FastExhaust.cpp`, the corresponding variant that continues after an output and reports failure on overflow. Its two outputs are rows 6 and 5 of [the projection list for this root](survivors23.json), in that order. Using the manuscript labels these are 23a.2 and 23a.1. The earlier checks alone do not eliminate them. The [column comparisons](checkPaper38.py) do.

## Recompute the positive root

Extract [the full supplement](https://github.com/Smart-turtle/squares-1-to-38/releases/tag/v1.0.0) and use its `MSE38` directory as the argument. The script verifies the hashes of `FastExhaust.cpp` and `Geo.inc` before compiling those two files in a temporary directory. The source is unchanged on Windows. On other platforms it removes the Windows export annotation. Use a 64-bit little-endian Python 3.10 or newer, assertions enabled and a compiler supporting C++20 and unsigned 128-bit integers. Set `CXX` as needed.

~~~sh
python -I -S -B -X utf8 checkGeometry38.py MSE38 --saved
python -I -S -B -X utf8 checkGeometry38.py MSE38 --control --out new-geometry.json
~~~

The first command only checks the saved data and the columns. The second recomputes the entire root in two workers and compares the results with the archive. Omit `--control` to run just the geometric search. A cutoff after 10,000 visits must first be reported as incomplete. The subsequent searches must both finish with status 0. No binary from the archive is used.

## What changes

The following three rows refer to mask 3800039424 only. In the last column, the numbers are one-based indices into the list of six vectors. Traversal order does not affect the proof.

| Program | Early geometry | Counted events | Output rows in order |
|---|---|---:|---|
| FastExhaust, mode 1023 | on | 9,163,460,648 | 6, 5 |
| FastExhaust, mode 1022 | off | 10,907,444,087 | 6, 5, 4, 3, 2, 1 |
| [Projection program](records/generic-23.log) | off | 10,909,993,089 | all six |

Only the first two runs use the same executable with a single changed bit. The third program has its own traversal and pruning. On this root it visits 2,549,002 more events than the second run and returns the same set. The proof uses the third program and the geometric argument in Sections 7 and 8.

In the first run the routine Coast was invoked 2,837,101 times. It rejected 1,250,441 continuations. The 712 times that the local search exhausted its allowance are recorded separately. Exhausting that allowance returns true, allowing continuation. The control recorded zero invocations. All ten counters of the first run agree with the archived directLeaves23.json. The script checks the counters of the control as well. See the [log from a fresh search](records/runGeometry38.log) and the [saved-data check](records/checkGeometry38.log).

## Why the last two rows fail

In column 32 the exchanges with columns 29 and 51 make the following two sets single intervals in height.

$$
P=\{4,6,22,36\},\quad Q=\{4,6,8,12,26\}.
$$

They meet, and neither contains the other. Removing $Q$ from $P$ leaves the pair 22, 36 in a single interval at one end of $Q$. In column 51 the replacement of $Q$ by 11, 17, 28 keeps that block next to 22, 36. The adjacent blocks have lengths 56 and 58, so the only remaining square, 24, is at one outer end. The comparison with column 62 requires 24, 11 and 22 to be contiguous in column 51. To reach one square of each block from 24 one must traverse the whole nearer block. The proposed interval contains only one square of each. This excludes both rows without any further search.

## Scope

Over all 9,700,595 roots, the earlier computation recorded 4,629,547,316,762 visits and the projection computation recorded 5,561,642,557,236. The two surviving horizontal rows from the earlier computation both fail the planar condition. This is the meaning of “no feasible leaf” in the paper. The control above compares one root and does not establish coverage of the other roots. Even full agreement would still leave the common normalization argument to be checked.

## 为什么一套记录有两行另一套有十行

论文的主程序先枚举一个方向的起点，再检查二维排布。四个首组各留下 1、2、6、1 行，共十行。另一套程序在中途也检查几何条件，只留下了上表首组中编号 6、5 的两行，对应论文的 23a.2 和 23a.1。文中的“没有可行叶”指没有可以实现的二维排布。

这次把旧程序的两个源文件从[全量附件](https://github.com/Smart-turtle/squares-1-to-38/releases/tag/v1.0.0)中取出，重新编译并运行相同首组。使用同一份可执行代码，只改一个开关。打开途中几何检查，9,163,460,648 次事件后留下两行，十项计数与存档逐项一致。关闭后，10,907,444,087 次事件后得到全部六行。主程序在这个首组得到的也是这六行，事件数略有不同。表中的行号均从 1 开始。

两行可以一起排除。在第 32 列，比较第 29 列和第 51 列，可得上述 $P,Q$ 都是连续区间。它们相交且互不包含，所以 22、36 连成一段，紧靠 $Q$。在第 51 列，用 11、17、28 替换 $Q$，两段仍相邻。两段共占 114，余下的 24 在最外端。再比较第 62 列，24、11、22 必须在第 51 列连成一段。从 24 出发要同时碰到两组中的各一块，必定经过近侧的整组，这与只取其中一块矛盾。

复算时，解压全量附件，用上面两条命令中的第一条检查保存的结果，第二条从源码重算两个模式。原始文件的摘要由程序直接核对。两种模式都通过了提前中断测试。这个对照只涉及一个首组，不能单独证明全量覆盖。
