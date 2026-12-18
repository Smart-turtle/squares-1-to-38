# Recompute selected searches in a browser

[中文说明](#在浏览器中复算) · [Download the page](https://github.com/Smart-turtle/squares-1-to-38/raw/refs/heads/main/replay38.html) · [Build script](buildReplay38.py) · [Native comparison](records/replay38.log)

Save [replay38.html](replay38.html) as an HTML file and open it locally in a recent browser supporting WebAssembly, Web Workers, BigInt and Web Crypto. Choose **Run all 10**. No installation or network request is needed for the computation. After a complete run the four totals are **10 / 10**, **28,271,357**, **10** and **10**. Select a row to see its input. For a row with multiple outputs, switch vectors to see the numerical starts, the forced columns and the contradiction for each.

The six positive examples start from **hand-picked prefixes of known paths**. They exercise computation of all ten output vectors from partial data. The other four examples search from a single initial set and exhaust its whole subtree. They were chosen for their short runtimes. A match reproduces these examples only. The [full calculation](README.md#reproduce-the-results) has 9,700,595 initial sets and uses the same search algorithm. Its coverage must be checked separately.

| Case | Initial mask | Groups fixed | Events | Vectors |
|---|---:|---:|---:|---:|
| 17 | 156766961664 | 6 | 3,377,620 | 1 |
| 21 | 22017998848 | 6 | 171,274 | 2 |
| 23 A | 3800039424 | 5 | 2,763,551 | 4 |
| 23 B | 3800039424 | 3 | 762,135 | 1 |
| 23 C | 3800039424 | 3 | 762,136 | 1 |
| 29 | 378493992960 | 6 | 2,016,326 | 1 |
| 9 A | 137460986368 | 1 | 5,001 | 0 |
| 9 B | 277034435072 | 1 | 400,065 | 0 |
| 9 C | 1124745728 | 1 | 1,999,894 | 0 |
| 9 D | 471991808 | 1 | 16,013,355 | 0 |

## What runs

The inputs in `samples38` are sequences of masks. A set containing side $s$ contributes $2^s$ to its mask. The first group starts at zero. Each subsequent group starts at the next ending of a previously started square. A zero mask means no new square starts at that event. The orange bars show these inputs, the green bars show computed starts. The vertical axis labels side lengths. No actual vertical placement is shown.

The WebAssembly module uses the C++ source from [prove38.py](prove38.py) with a small interface and two routines for shifts on 128-bit unsigned integers. The worker verifies the module SHA-256 and checks that the module has no imports. For 128 single-bit words and two further test words at all 128 shift distances, it compares both directions against JavaScript BigInt. Each search has a limit of 20,000,000 events. A stop or a limit leaves the search unfinished. Only completed examples count towards the totals.

The page keeps expected counters and output digests. It stores no complete vector. A vector is 37 bytes in order of increasing side from 2 through 38. Sort the vectors lexicographically, concatenate the bytes, and take SHA-256. The ten counters are events, gap exclusions, rising-capacity exclusions, residue exclusions, track exclusions, chain exclusions, pair exclusions, earlier-fit exclusions, and two reserved zeros. A case must match every counter, the output count and the digest.

For each vector a separate JavaScript routine computes the forced full columns by the [prefix loss inequality](PROOF.md#returning-to-the-plane). The column numbers start at zero. Equal sets of sides need only be tested once. Each bottom height is a subset sum of the other sides in every such column containing the square. A global vertical reflection lets the centre of square 14 lie at or below height 69. In each column, delete any height with no possible neighbour touching a required interior endpoint. Iterate until some square has no height left. The displayed column is the one that deletes the last possibility. Earlier columns can be essential to this conclusion. If this procedure cannot exclude a vector the page signals a failed check.

Under **Try your own initial set**, enter different integers from 2 through 38. For a minimum $a$ and a sum $S$, the condition is $0\le a(138-S)\le13$. The preset example takes 5,001 events. The set `17,19,31,34,37` reaches the limit before exhausting the root. Custom runs have no reference digest and do not contribute to the ten totals.

## Rebuild the module

Use a clean checkout with binary-preserving line endings. The first command requires 64-bit little-endian Python 3.10 or later and a native compiler supporting C++20 and unsigned 128-bit integers. It checks the hash of the search source, recompiles that program, runs each prefix, matches each vector against the four published lists, and independently checks vertical tilings in Python.

~~~sh
python -I -S -B -X utf8 buildReplay38.py
python -I -S -B -X utf8 buildReplay38.py --cc clang++ --ld wasm-ld --out local.html
~~~

Set `CXX` to select the native compiler. The second command additionally uses Clang with the wasm32 target and LLD to rebuild the embedded module, reporting both hashes and writing a new page. Use a new output name. The original build used Clang and LLD 22.1.4. Compiler versions can affect the binary. A local rebuild with the same tools gave the same 8,385 bytes and SHA-256 `d3bf2b4b17b33346060df154c7a924f868656c6b904c34c4463018fcfa6df153`.

## 在浏览器中复算

[下载复算页](https://github.com/Smart-turtle/squares-1-to-38/raw/refs/heads/main/replay38.html)，保存为 HTML 后在本地打开。点“运行全部 10 项”，预期完成 10 项，共 28,271,357 次搜索事件，产生 10 个向量，每个都导出几何矛盾。可点“分支 23 A”查看其中四个向量，展开数值栏查看起点、强制满列、计数和摘要。计算过程无需联网。核对全量 ZIP 中已保存的结果请用另一个[核验页](review38.html)。

前六项从已知能产生向量的路径中选出，固定前三至六组起点，再让程序枚举其余选择。它们合计 9,853,042 次事件。后四项只固定首组，搜完对应的整棵子树，共 18,418,315 次事件。这四项是为了让读者能在浏览器中快速复算而选的。十个样例只验证所选部分。[完整搜索](README.md#reproduce-the-results)覆盖 9,700,595 个首组，仍需另行核查。

每个掩码是该组所有边长 $s$ 对应的 $2^s$ 之和。首组从零开始，此后每逢一批方块结束，就指定新的一组。空组表示此刻没有新方块开始。图中橙色为给定的横向投影，绿色为程序计算出的部分，纵轴标的是边长。页面只保存前缀和预期计数、向量个数及摘要。每个输出向量按 2 至 38 的次序写为 37 字节，再把这些向量按字典序连接，计算 SHA-256。

程序先检查内嵌模块摘要，再把 16,640 组双向移位运算与 JavaScript 大整数比较。搜索复用[原始 C++ 程序](prove38.py)。另用 JavaScript 对每个新算出的向量核查强制满列，取各列允许的底部高度的交集，并利用上下反射将 14 号块的底边限制在高度 62 以内。若某个内部端点没有邻块可贴合，就删去这个高度。反复执行直至某块的高度集合为空。界面标出的列号从零开始，表示最后一次删除发生在哪一列，之前的列也可能是矛盾所必需的。

展开“自己选一个首组”可输入若干互异的边长。默认例子需要 5,001 次事件。输入 `17,19,31,34,37` 会达到两千万次事件的上限。中止或超过上限均不能判断该首组有无解。自选项单独显示，不计入样例合计。

上方第一条 Python 命令用本机编译器重算十项，与四份已公开的向量表逐项核对，并用另一种方法检查纵向拼接。第二条命令还用 Clang 和 LLD 重新生成 WebAssembly 模块，写入新页面。两条命令都须在含完整源码和数据的仓库根目录运行。复编记录见[运行日志](records/replay38.log)。
