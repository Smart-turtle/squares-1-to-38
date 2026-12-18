# Packing squares of sides 1 through 38

**The minimum side is 139 for axis-parallel packing.** This repository presents a computer-assisted proof for one square of each integer side from 1 through 38. Coordinates and the container side may be real. Boundaries may touch. Arbitrary rotations are outside the model.

[English paper (10 pages)](paper/Squares38-EN.pdf) · [Chinese paper (18 pages)](paper/Squares38-ZH.pdf) · [Short proof](PROOF.md) · [Full search](prove38.py) · [Release and raw records](https://github.com/Smart-turtle/squares-1-to-38/releases/tag/v1.0.0) · [Software Heritage](https://archive.softwareheritage.org/swh:1:dir:b8cad9a01a2f5b908386c3e845f698cd368e7fd4) · [Verify the archive](ARCHIVE.md)

**Status.** Research manuscript for independent review. The exclusion of 138 uses external exhaustive computation. Lean checks individual mathematical results, including the construction and terminal exclusions. A kernel proof of the entire enumeration is still missing. This project has no peer-review or formal-judge acceptance to report. OpenAI Codex assisted substantially with the mathematics, programming, verification and writing.

**中文**　允许实坐标和边界接触，方块各边与容器平行。计算机辅助证明给出最小边长 139。可先读[中文论文](paper/Squares38-ZH.pdf)、[搜索源码复核](搜索代码复核.md)和[手算排除](人工复核.md)。Lean 已检查若干独立部分，全量覆盖仍依靠外部穷举。此稿供公开复核，尚未经同行评审。[798 个文件的独立存档](https://archive.softwareheritage.org/swh:1:dir:b8cad9a01a2f5b908386c3e845f698cd368e7fd4)可[离线核对](ARCHIVE.md#怎样核验存档)。另见[解除底边固定后的变化](解除底边固定.md)及[逐项检查记录](records/checkDelay.log)。

## Start a review

Run `python -I -S -B -X utf8 verify38.py` from this checkout. The [review guide](VERIFY.md) describes the 11 local checks, 15 checks with the ZIP and 23 with the ZIP and a C++ compiler. The [full search](#reproduce-the-results) is a separate command and requires many CPU-hours.

在本仓库目录运行 `python -I -S -B -X utf8 verify38.py`，可直接核对构造、表格、矛盾和首组计数等 11 项内容。更多选项见[复核步骤](VERIFY.md#复核步骤)。全部 23 项检查也不代替完整穷举。

## Check the printed tables directly

Run `python -I -S -B -X utf8 checkPaper38.py` to read the five tables in [main.tex](paper/main.tex), recompute the arithmetic and compare the data with the saved records. The [output](records/checkPaper38.log) includes 23 bottom chains and all 19 interval exchanges. For a self-contained test, copy just [checkPaper38.py](checkPaper38.py) and the TeX file into an empty directory and run the following command.

~~~sh
python -I -S -B -X utf8 checkPaper38.py main.tex --alone
~~~

This mode uses no JSON files, LaTeX or compiler. For each forced column the script lists every vertical order of its squares. It removes an order only when another column has no order left that agrees on all shared squares. A packing would retain its own order in every column at each step. All five families lose every order in at least one column. A reported triple gives the column that lost its last order, the column used for comparison and the pass number. Earlier comparisons can contribute to the contradiction. Both modes take the ten horizontal vectors from the table. Neither can detect an additional vector omitted by the full search.

[表格复核](checkPaper38.py)直接读取英文稿里的坐标、分层计数、十个向量和 26 个满列。程序列出每一列所有可能的上下顺序。若另一列没有任何顺序能使两列共有的正方形都处在同一高度，才删除这个顺序。真实排布在每列的顺序都会保留下来。五组都至少有一列被删空。输出三元组依次给出被删空的列、最后一次比较用的列和轮次。该检验仍以论文给出的十个向量为输入。

## Recompute ten examples in a browser

[Download the offline search page](https://github.com/Smart-turtle/squares-1-to-38/raw/refs/heads/main/replay38.html) and open it locally. **Run all 10** performs 28,271,357 search events. Six selected prefixes lead to the ten listed vectors and four complete small subtrees yield none. The page checks vertical contradictions and can try your own initial set. See [what is fixed and how to rebuild it](REPLAY.md). These examples cover only part of the search.

[下载局部复算页](replay38.html)，打开后点“运行全部 10 项”。浏览器会从给定的开头重新搜索，算出十个向量并检查矛盾。可[自选首组或重新编译](REPLAY.md#在浏览器中复算)。样例只覆盖完整搜索的一部分。

## Check the records in a browser

Download [review38.html](review38.html) and open it locally. It rechecks the construction, initial counts and ten listed contradictions without installing software. To check all 30,615 blocks, select the unextracted [release ZIP](https://github.com/Smart-turtle/squares-1-to-38/releases/download/v1.0.0/MSE-2049089-grid-1218-unified.zip) on that page. Files stay on your device. This verifies saved observations. Running the full search is a separate step. See [what the browser checks](REVIEW.md).

下载[双语核验页](review38.html)后用浏览器打开。可直接选取未解压的全量 ZIP，核对 37 层原始数据，逐步查看十个向量的矛盾。[中文用法](REVIEW.md#中文用法)中说明了核对范围。

## What remains after projection

After rounding, removing the unit square leaves 26 empty cells in a hypothetical 138 by 138 packing. Compressing one coordinate leads to 9,700,595 admissible sets of squares starting at zero. Only four sets give any complete vectors in the projection search.

| Initial sides | Root mask | Vectors | Bottom chains |
|---|---:|---:|---:|
| 17, 19, 31, 34, 37 | [156766961664](survivors17.json) | 1 | 6 |
| 21, 22, 29, 32, 34 | [22017998848](survivors21A.json) | 2 | 4 |
| 23, 25, 29, 30, 31 | [3800039424](survivors23.json) | 6 | 12 |
| 29, 35, 36, 38 | [378493992960](survivors29A.json) | 1 | 1 |

All ten vectors force incompatible vertical orders. The [12-part replay](records/partMatch.log) covered all 9,700,595 roots and counted 5,561,642,557,236 search events. A second implementation using earlier geometric exclusions counted 4,629,547,316,762 events over the same roots. The two computations share a mathematical reduction. The 12-part replay uses the projection code again.

[Why two rows survive the earlier geometric tests](GEOMETRY.md). Both are among the six rows of mask 3800039424 and both fail the planar test. Recompiling that program and turning off just the early geometry check recovers all six for this root.

[两行与十行的关系](GEOMETRY.md#为什么一套记录有两行另一套有十行)给出了开关几何检验的复算记录，以及两行共用的手算矛盾。

## Reproduce the results

Use a 64-bit little-endian environment with Python 3.10 or newer, assertions enabled. From the repository root, run the following standard-library checks.

~~~sh
python -I -S -B -X utf8 quick38.py
python -I -S -B -X utf8 checkHand.py
python -I -S -B -X utf8 prefixProof.py
python -I -S -B -X utf8 touch38.py
~~~

These check the coordinates, root count and listed terminal vectors in several ways. They cannot detect an omitted terminal vector. For the full computation use Clang or GCC with C++20 and `unsigned __int128`. Set `CXX` to the compiler executable if needed. No solver, precomputed table, witness file or network access is required by `prove38.py`.

~~~sh
python -B -X utf8 prove38.py --lo 31 --hi 38 --threads 2
python -I -S -B -X utf8 checkPredicates38.py
python -B -X utf8 prove38.py --threads 8 --out fresh
~~~

The first command exercises eight roots. The second compares pruning rules with independent reference calculations. **Only the third command runs the entire search.** Use a new output directory for a clean run and expect many CPU-hours. Reusing a directory resumes stored blocks. A full run should end with the following line.

~~~text
exhausted minima 2 through 38 masks 9700595 events 5561642557236 leaves 10
~~~

A single surviving root can be reproduced with `python -B prove38.py --case 156766961664`. Root masks are sums of two to the power of the side. Each JSON profile lists starts in order of increasing side from 2 to 38. Files with coordinates use three integers per line giving the side, left coordinate and bottom coordinate.

The SHA-256 of the exact search program is `8d05d9499cb2bc4874cffbebbe59eae19e2ac5b00c0ace4ed0654f07dcbd37fd`. The [run manifest](records/parts.json) describes the archived run. Thread scheduling can change raw block order, so compare counts and vectors in canonical order.

## A second build for all small initial minima

A clean run with the generic build of [prove38.py](prove38.py) covered **all 9,696,658 roots of minima 2 through 13**. It recorded 307,176,072,811 events and no vectors. Removing the host-specific `-march=native` flag changes compilation. The algorithm and source remain the same. The event count for each root agreed with the archived run after rearranging the 26,678 blocks by starting index.

Run `python -I -S -B -X utf8 checkSmallRun38.py` to check the [transcript](records/generic-small.log) against independently generated mask lists and the archived digests. For a fresh search use the following commands with a new output directory and [the extracted archive](https://github.com/Smart-turtle/squares-1-to-38/releases/tag/v1.0.0).

~~~sh
python -B -X utf8 prove38.py --lo 2 --hi 13 --generic --threads 11 --out small-new > small-new.log
python -I -S -B -X utf8 checkResults.py --partial small-new
python -I -S -B -X utf8 checkSmallRun38.py --log small-new.log --generic small-new --original MSE38/whole/a02-13
~~~

See the [layer comparison](records/generic-small-compare.log) and [direct comparison of individual counters](records/checkSmallRun38.log). Redirect standard output in UTF-8. The remaining 3,937 roots use a different wall condition and account for most of the events.

首组最小边长为 2 至 13 时，取消针对本机的编译优化后，从空目录算出的 9,696,658 个事件计数逐个与存档相等。两次计算使用同一份源码。这批首组占全部首组的 99.96%，只占全部搜索事件的 5.52%。

## Recompute the four roots with terminal vectors

Using the same solver without the host-specific `-march=native` optimization, four clean single-thread runs reproduced **114,527,518,759 events and the same ten vectors**. These roots were chosen because the full run returned vectors there. They provide a cross-check of these outputs, without testing the other roots.

| Root | Events | Vectors | Transcript |
|---:|---:|---:|---|
| 156766961664 | 2,756,464,077 | 1 | [17](records/generic-17.log) |
| 22017998848 | 12,300,229,910 | 2 | [21](records/generic-21A.log) |
| 3800039424 | 10,909,993,089 | 6 | [23](records/generic-23.log) |
| 378493992960 | 88,560,831,683 | 1 | [29A](records/generic-29A.log) |

Run `python -I -S -B -X utf8 checkGeneric38.py` for a quick [transcript check](records/checkGeneric38.log) without compiling. It computes full columns cell by cell, intersects subset sums for each square's height, and removes heights with no supporting neighbour. Reflection allows the centre of square 14 to lie at or below height 69. This final test uses only the forced vertical tilings. It retains both projections of the feasible layout omitting side 6.

For a fresh computation, make an empty directory named `transcripts`. Redirect standard output as UTF-8. The four search commands may take hours.

~~~sh
python -B -X utf8 prove38.py --generic --threads 1 --case 156766961664 > transcripts/generic-17.log
python -B -X utf8 prove38.py --generic --threads 1 --case 22017998848 > transcripts/generic-21A.log
python -B -X utf8 prove38.py --generic --threads 1 --case 3800039424 > transcripts/generic-23.log
python -B -X utf8 prove38.py --generic --threads 1 --case 378493992960 > transcripts/generic-29A.log
python -I -S -B -X utf8 checkGeneric38.py --directory transcripts
~~~

## Recompute a costly root in smaller parts

[Split the first or second choice](SPLIT.md) across workers, rebuild the event count and compare the outputs. Run `python -I -S -B -X utf8 checkSplit38.py` to check the saved examples and all 3,937 large-root counters against the 25 layer digests. The long examples also exercise Clang's undefined behaviour checks. A separate [partition comparison](SPLIT.md#does-splitting-omit-a-job) checks all first and second group lists. These reruns use the same C++ search text.

[拆分复算](SPLIT.md#拆开最费时的首组)允许多个线程分担同一个首组。表中列出每个示例的最大分支和事件数。完成的分支数与剩余耗时并不成比例。

## Check the first branching step

The two commands described here cover the first event at **all 9,700,595 roots**. They neither require a saved run nor search beyond this event.

For the 9,696,658 roots with minimum at most 13, run `python -I -S -B -X utf8 checkSmall38.py`. It compares 15,591,688 first choices and checks 354,303 early exclusions by following a relaxed schedule for a few more columns. See the [derivation](SMALL.md), [results](records/small38.log) and [中文推导](SMALL.md#小首组的首次分支).

For the 3,937 roots with minimum at least 14, a [direct subset calculation](FIRST.md) gives the exact first choices. Run `python -I -S -B -X utf8 checkFirst38.py` to compare all 313,097 branches with an instrumented build. This includes simultaneous endings and the ten known paths. See the [results](records/first38.log) and [中文推导](FIRST.md#大首组的首次分支).

## Check the second branching step

[Two further tests](SECOND.md) compare all **52,667,114** groups visited at the next release. They also check why the search skips 857,767 local candidates when it discards all children at once. Each test compiles a temporary recorder, stops at the second choice and compares the result with a Python calculation from the initial sizes.

~~~sh
python -I -S -B -X utf8 checkSecond38.py
python -I -S -B -X utf8 checkSmallSecond38.py
~~~

[第二次分支的逐项核查](SECOND.md#第二次分支的逐项核查)覆盖全部首组，包含空选择和多块同时结束的情形。两次分支以后的搜索仍需另行验证。

## A separate replay with a smaller first-half budget

A fixed bottom-chain member can move earlier only if $14\le a\le23$ and $D(69)\le25-a$. The [proof of the bound](DELAY.md) also gives a precise split of the remaining formalization. A [separate run](records/low38.log) used the unmodified search library with **only the half-budget changed**. It covered all 3,904 initial sets in that range, plus 18 sets for $a=24,25$. No terminal vector survived any of the 270,969,958,469 events. These event counts belong to a restricted rerun and should not be added to the full-run count.

The first command below compiles the library, replays ten positive and ten negative controls, independently constructs the list of initial sets and checks the saved counters and their digest. Each known terminal path is tested at its actual first-half deficit and one unit below. The second command recomputes every restricted search with no saved search result as input. Use a new output file.

~~~sh
python -I -S -B -X utf8 checkLow38.py
python -I -S -B -X utf8 checkLow38.py --run fresh-low.jsonl --threads 8
~~~

Each [record](records/low38.jsonl) is a JSON array giving the minimum, initial mask, number of events and output list. Compare the digest after sorting by minimum and mask. This computation uses the original fixed-chain condition. It provides external evidence for `Delay38.noLow` and `Border38.noRare`. The corresponding Lean statements are still hypotheses.

## Check which searches reached completion

[Trace the retries](RETRIES.md) from the original ZIP without running any code from it. The two histories contain 7,990 and 897 event-limit stops. Each one was followed by further work. Jobs that stopped on a first hit were also completed. The checker compares every final projection counter and vector with the 12-part replay.

[提前中止记录的复查](RETRIES.md#如何处理提前停止的计算)逐个核对了超限和发现首行后返回的任务。两套记录都为每个首组保留了一个完整结果。

## Compare any completed run

For a run saved in `fresh`, compare every layer with the archived calculation. For the original 12-part run, extract the [supplementary archive](https://github.com/Smart-turtle/squares-1-to-38/releases/download/v1.0.0/MSE-2049089-grid-1218-unified.zip) into the repository root. Use the matching command below.

~~~sh
python -I -S -B -X utf8 checkResults.py fresh
python -I -S -B -X utf8 checkResults.py MSE38/whole
~~~

The comparison reorders blocks, checks the digest of each ordered list of counters and checks the exact output vectors against their root ranks. It verifies saved results without recomputing the search. It rejects incomplete, overlapping or altered results. See the [expected layer counts](records/layers.json), [original comparison](records/comparison.log) and [release checksums](records/release-sha256.txt).

To check the larger archive, change to its `MSE38` directory and run `python -B -X utf8 check38.py`. An additional `python -I -S -B -X utf8 checkExtra38.py` runs 24 more checks, including a C++ compilation. Several historical experiments in the archive refer to local build paths. Use the standalone program at the repository root for a clean search.

## Build the paper

The [English source](paper/main.tex) and [vector figure](paper/packing.pdf) are sufficient. In the `paper` directory run `pdflatex -no-shell-escape -halt-on-error main.tex` twice. The figure is generated from the coordinates by [figure.py](paper/figure.py) using ReportLab and pypdf. The manuscript is unsigned. The source ZIP is a preparation aid for human author review, with no arXiv submission associated with it.

## Lean and visual checks

Each file in [lean](lean) stands on its own in a Lean 4.33.1 project with matching Mathlib. Run `lake env lean --trust=0 path/to/file.lean` in that environment. Check each separately. The [tested Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) and the Lean version matter. The axiom reports for [PackingBounds38](records/PackingBounds38.log), [Ten38](records/Ten38.log) and [Head38](records/Head38.log) were collected separately.

- [PackingBounds38.lean](lean/PackingBounds38.lean) verifies the construction in 139, rounding and results for smaller sets of squares.
- [Ten38.lean](lean/Ten38.lean) excludes the ten listed vectors by full-column contacts.
- [Head38.lean](lean/Head38.lean) shows that a packing in 138 would require a sixth minimal prefix. The bound of five is an explicit premise in its final implication.
- [Delay38.lean](lean/Delay38.lean) proves the local movement bounds, the invariance of the first 69 columns when releasing the chain, and a split of the remaining coverage problem. See the [derivation and extra tests](DELAY.md).
- [Census38.lean](lean/Census38.lean) reduces the list to **1,385,469** roots and proves that a packing in 138 would give **at least eleven distinct vectors** there. The upper bound of ten still requires external computation. See [the proof and two build methods](CENSUS.md) or [首组计数](首组计数.md).
- [Strip38.lean](lean/Strip38.lean) treats the case with two changing four-square walls. It derives 38 possible sequences in a narrow strip, with further restrictions when side 15 occurs. Separate external searches exclude the resulting profiles. See [proof and reproduction](STRIP.md) or [中文说明](双向变化后的九行.md).

Download and open the self-contained HTML files locally to [inspect 139](figures/packing139.html), [explore the 138 subproblems](figures/packing138.html) or [trace the order contradictions](figures/columns.html).

## Context

[Ed Pegg's question](https://math.stackexchange.com/questions/2049089) asks about the 138 case. [OEIS A005842](https://oeis.org/A005842) already gives the candidate 139. [Erich Friedman](https://erich-friedman.github.io/mathmagic/1099.html) gives the upper bound, and [Dósa, Lángi and Tuza, §1](https://arxiv.org/html/2601.16535v3#S1) list 38 among the cases whose tightness was unresolved. [Vol Case](https://volcase.com/articles/research-square-packing-38-squares) gives related partial layouts. The new mathematical claim to examine here is the exclusion of 138 in the axis-parallel model. No priority claim is made.

To report a discrepancy, please include the program hash, compiler and platform, root mask or range, and the first divergent count or vector.
