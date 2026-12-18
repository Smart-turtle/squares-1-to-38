# What happened when a search stopped early?

[中文说明](#如何处理提前停止的计算) · [Checker](checkRetries38.py) · [Expected output](records/checkRetries38.log) · [Archive](ARCHIVE.md)

A run that reached its event limit cannot exclude an input. A run that stopped on one horizontal solution cannot rule out more. This check follows both kinds of stop through to completed jobs, separately for the two historical computations.

Use Python 3.10 or later, 64-bit little endian with assertions. Pass the **unmodified** [ZIP from v1.0.0](https://github.com/Smart-turtle/squares-1-to-38/releases/download/v1.0.0/MSE-2049089-grid-1218-unified.zip) without extracting it. The program reads data in memory and runs no code from the archive.

~~~sh
python -I -S -B -X utf8 checkRetries38.py MSE-2049089-grid-1218-unified.zip
~~~

| Historical computation | Small-root cutoffs | Further cutoffs in batch tables | Roots stopped at first hit | Final events | Horizontal rows |
|---|---:|---:|---:|---:|---:|
| Earlier program with geometry for large minima | 5,049 | 2,941 | 1 | 4,629,547,316,762 | 2 |
| Projection | 887 | 10 | 4 | 5,561,642,557,236 | 10 |

The columns count **occurrences**. A root can hit a limit more than once and can later stop on its first horizontal row. The totals use only the last complete traversal at each input. Both computations have exactly 9,700,595 such decisions.

## Relating a numerical mask to its slot

For minimum $a$ write $F(b,s)$ for the number of subsets of $a+1,\ldots,b$ whose sum lies between $s-\lfloor13/a\rfloor$ and $s$. The boundary value $F(a,s)$ is one exactly for $0\le as\le13$. Splitting according to the use of $b$ gives

$$
F(b,s)=F(b-1,s)+F(b-1,s-b).
$$

There are $F(38,138-a)$ slots. Start with $s=138-a$ and rank zero. Read the remaining set bits $b$ in decreasing order. At each bit add $F(b-1,s)$ to the rank and subtract $b$ from $s$. The summand counts all smaller masks with the same higher bits that first differ at $b$. These alternatives are disjoint and exhaustive. This computes the position without running the C++ enumerator or generating a complete mask list.

## Accounting for unfinished work

* For minima 2 through 13, the compressed records in each run contain 26,678 blocks of counters. Sort by position, verify that every block starts at the end of the preceding one and check each block total. A counter one above the event cap must have a matching entry in the retry list.
* For minima 14 through 38, all 3,937 inputs begin in the batch tables. Across the two computations there are 43 tables including retries of small inputs. The checker verifies the sorted input digest for each table and groups jobs by computation, minimum and rank. Different masks may never claim the same rank.
* Order those jobs by increasing event cap. Every job before the final one must have the limit status and a count exactly one greater than its cap. The last must finish or report a first hit. A first hit must agree with the first vector of a complete traversal of that mask. Use the full traversal's count in place of the earlier one. The stored horizontal rows are compared with the repository data. See [the check on the two geometric leaves](GEOMETRY.md).
* Every required position must be consumed once and no job may be left over. Compare the final per-layer counts and digests with the archived reports. For the projection computation also unpack each of the 30,615 blocks in the 12-part replay, verify the checksum and compare every individual event count and every output vector.

For example, on mask 3800039424 the earlier run first reached its limit at 74,000,001 events. It then stopped at its first horizontal row after 7,943,517,696 events. Its full traversal needed 9,163,460,648 events and gave two rows. Only the last number enters the earlier program's total.

The checks address missing jobs, mixed-up indices, duplicates and incomplete results. They cannot detect a mathematical mistake shared by both searches. They also cannot establish the correctness of a decision solely from a counter. See [how to run the full computation](README.md#reproduce-the-results).

## 如何处理提前停止的计算

早期程序对大首组途中检查几何条件。另一个程序先完整枚举水平起点。两套记录分别有 7,990 次和 897 次因达到事件上限而停下。次数可以重复计算同一个首组。另有一个和四个首组曾在找到第一行后返回。这些中间结果都不能用作排除依据。

本程序从首组编号直接计算它在该层的序号，读取压缩包中的原始记录。每个超限位置必须有后续计算，先报第一行的位置必须有完整重算。比如编号 3800039424，早期程序先在第 74,000,001 次事件触及上限，再于第 7,943,517,696 次事件得到第一行，最后重新搜完整个首组，得到两行。合计时只用最后一次的 9,163,460,648。

两套记录各有 9,700,595 个有效终值，没有缺项或重复。纯投影的每个首组还与另一次分为 12 份的完整运行逐项比对了事件数，十个输出向量一并核对。这里核验的是记录之间的对应关系，完整下界仍需审查数学归约、剪枝和实际穷举。
