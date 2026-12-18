# Packing squares of sides 1 through 38

**The minimum side is 139 for axis-parallel packing.** This repository presents a computer-assisted proof for one square of each integer side from 1 through 38. Coordinates and the container side may be real. Boundaries may touch. Arbitrary rotations are outside the model.

[Chinese paper (18 pages)](paper/Squares38-ZH.pdf) · [Proof in English](PROOF.md) · [Full search](prove38.py) · [Upper-bound coordinates](example139.txt) · [Releases](https://github.com/Smart-turtle/squares-1-to-38/releases)

**Status.** Research manuscript for independent review. The exclusion of 138 uses external exhaustive computation. Lean checks individual mathematical results, including the construction and terminal exclusions. A kernel proof of the entire enumeration is still missing. This project has no peer-review or formal-judge acceptance to report. OpenAI Codex assisted substantially with the mathematics, programming, verification and writing.

**中文**　允许实坐标和边界接触，方块各边与容器平行。计算机辅助证明给出最小边长 139。可先读[中文论文](paper/Squares38-ZH.pdf)、[搜索源码复核](搜索代码复核.md)和[手算排除](人工复核.md)。Lean 已检查若干独立部分，全量覆盖仍依靠外部穷举。此稿供公开复核，尚未经同行评审。

## What remains after projection

After rounding, removing the unit square leaves 26 empty cells in a hypothetical 138 by 138 packing. Compressing one coordinate leads to 9,700,595 admissible sets of squares starting at zero. Only four sets give any complete vectors in the projection search.

| Initial sides | Root mask | Vectors | Bottom chains |
|---|---:|---:|---:|
| 17, 19, 31, 34, 37 | [156766961664](survivors17.json) | 1 | 6 |
| 21, 22, 29, 32, 34 | [22017998848](survivors21A.json) | 2 | 4 |
| 23, 25, 29, 30, 31 | [3800039424](survivors23.json) | 6 | 12 |
| 29, 35, 36, 38 | [378493992960](survivors29A.json) | 1 | 1 |

All ten vectors force incompatible vertical orders. The [12-part replay](records/partMatch.log) covered all 9,700,595 roots and counted 5,561,642,557,236 search events. A second implementation using earlier geometric exclusions counted 4,629,547,316,762 events over the same roots. The two computations share a mathematical reduction. The 12-part replay uses the projection code again.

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

## Lean and visual checks

Each file in [lean](lean) stands on its own in a Lean 4.33.1 project with matching Mathlib. Run `lake env lean --trust=0 path/to/file.lean` in that environment. Check each separately.

- [PackingBounds38.lean](lean/PackingBounds38.lean) verifies the construction in 139, rounding and results for smaller sets of squares.
- [Ten38.lean](lean/Ten38.lean) excludes the ten listed vectors by full-column contacts.
- [Head38.lean](lean/Head38.lean) shows that a packing in 138 would require a sixth minimal prefix. The bound of five is an explicit premise in its final implication.

Download and open the self-contained HTML files locally to [inspect 139](figures/packing139.html), [explore the 138 subproblems](figures/packing138.html) or [trace the order contradictions](figures/columns.html).

## Context

[Ed Pegg's question](https://math.stackexchange.com/questions/2049089) asks about the 138 case. [OEIS A005842](https://oeis.org/A005842) already gives the candidate 139. [Erich Friedman](https://erich-friedman.github.io/mathmagic/1099.html) gives the upper bound, and [Dósa, Lángi and Tuza, §1](https://arxiv.org/html/2601.16535v1#S1) list 38 among the cases whose tightness was unresolved. [Vol Case](https://volcase.com/articles/research-square-packing-38-squares) gives related partial layouts. The new mathematical claim to examine here is the exclusion of 138 in the axis-parallel model. No priority claim is made.

To report a discrepancy, please include the program hash, compiler and platform, root mask or range, and the first divergent count or vector.
