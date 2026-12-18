# Splitting a single root into independently runnable searches

[中文说明](#拆开最费时的首组) · [Search driver](splitSearch38.py) · [Record checker](checkSplit38.py) · [All 3,937 wall roots](records/large38.tsv)

The original [search](prove38.py) distributes different roots across threads. A single root can take a long time. Here each worker can start over with a specified first choice. This changes the order of exploration, isolates sibling branches in separate calls and permits different threads to search below the same root. The five archived JSON records use the original C++ search text, built by Clang 22.1.4 with `-fsanitize=undefined -fsanitize-trap=all`, without the CPU-specific optimization flag. A detected violation would abort the process. The coverage of the sanitizer is limited to the enabled checks and the executed paths.

## First split

Let $A$ be the initial set, $a$ its smallest side, and $b$ its next smallest. Assume $a\ge14$. The [first-event derivation](FIRST.md) gives an explicit list of groups $B$ at column $a$. The possible corners of the bottom chain must pass the suffix test. When there is a possible corner, generate every subset of sides 2 through $a-1$ satisfying

$$
q=a-\sum_{s\in B}s\ge0,\qquad q\min(\{b-a\}\cup B)\le13.
$$

Each group specifies one call with prefix $(A,B)$. Its event count $n_B$ includes the initial event. All calls count that same event. Thus the original count, including the initial event once, is

$$
1+\sum_B (n_B-1).
$$

Each output belongs to a unique group, recovered from its starts at $a$. A result file has one row per $B$, consisting of its numerical mask, $n_B-1$ and the output vectors for that group. In the eight cases with no possible corner the program runs the root directly and records one row with a null group and zero additional events.

## Second split

With `--refine`, a worker can take a still smaller task. Let $u$ be the next ending after $a$. At $u$ the available height is the preceding gap $q$ plus **all** sizes ending there. Denote it by $h$. Let $d$ be the distance from $u$ to the next strictly later ending among the already started jobs. Both dates exist because $A$ has at least four distinct sides. In particular $u+d\le38$. The remaining early allowance is $p=13-q(u-a)$.

Generate all subsets $C$ of the unused sides with

$$
r=h-\sum_{s\in C}s\ge0,\qquad
r\min(\{d\}\cup C)\le p.
$$

This includes the empty set when it fits the budget. Every ordinary call that selects a group at $u$ satisfies these inequalities. The test deliberately permits other groups. The original prefix routine applies the tests through $u$ and rejects forbidden starts or an unextendible chain. A group satisfying the two inequalities and these tests cannot be lost to the intermediate subset-sum test of the ordinary group generator. At each partial selection its remaining members witness a fill with residual gap $r$. The estimated minimum gap is therefore at most $r$. The estimated duration is no more than $\min(\{d\}\cup C)$ since the pool still contains every unchosen member. The product fits within $p$. The chain test can stop a partial selection only if no admissible extension is left.

To measure the shared prefix, request $(A,B,A)$. All of $A$ has already been used, so this last request is impossible. No event after $u$ can be counted by it. If its count is one, the search stopped before the event at $u$. This decision precedes inspection of the third group. Otherwise its count is two and every call for $(A,B,C)$ includes both events. In this case the row for $B$ records $1+\sum_C(n_{B,C}-2)$ additional events. The result file uses the same format with either method.

## Does splitting omit a job?

For its second choices, the split program generates work recursively by choosing sides in increasing order. [A separate comparison](checkPartitions38.py) builds a table in decreasing order of side. Each entry stores a subset, its total height and the lesser of its smallest member and the next old release delay. Processing each side once and updating heights downwards permits each side at most once. An unused side can be included or skipped, so induction gives every subset. Remove sets using unavailable sizes and those whose gap costs too much. The resulting sorted masks must agree exactly with the recursive list. The check includes empty second choices and simultaneous endings.

For a proposed first choice, the interval from $a$ up to $u$ has length $u-a$ and height $q$ to spare. There is no earlier gap. Before charging the second event a movable unused side can fit in this interval precisely when the least unused side is at most both $q$ and $u-a$. Such a side is at most 13, so it is indeed movable. The first choice satisfies the budget test for this gap. All unused sides still fit in the remaining width because $u\le38$. This gives the expected prefix cost for the probe.

~~~sh
python -I -S -B -X utf8 checkPartitions38.py
python -I -S -B -X utf8 checkPartitions38.py --compile
~~~

With a compiler the check uses the [second-event recorder](checkSecond38.py) in a temporary build. It stops at entry to level three. For each root it first lets the ordinary search generate its choices. It then calls the program separately on every proposed prefix, including the deliberately impossible probes. For every $B$, the surviving set of $C$ masks must equal the one recorded in the ordinary search. A discrepancy in a single group fails the comparison even when the totals agree.

| Quantity | [Result](records/checkPartitions38.log) |
|---|---:|
| Initial sets with minimum at least 14 | 3,937 |
| Initial sets with no corner | 8 |
| First choices and corresponding probes | 313,097 |
| Stopped before the second event | 51,621 |
| Reached that event | 261,476 |
| Second choices to test, before local exclusions | 18,396,826 |
| Of these, empty choices | 49,509 |
| Of these, choices at a simultaneous release | 3,290,036 |
| Second choices actually reached by both methods | 11,800,765 |

The last count agrees with [the second-step audit](SECOND.md). There were 18,709,923 calls with a forced prefix, including probes. Neither version of this comparison visits the subtrees below these choices. The complete projection run remains separate.

Six negative controls used temporary copies. Swapping a zero and a positive cost, omitting a second choice, suppressing a reached group, passing the initial set in place of a requested group, exchanging the probe counts one and two, and duplicating a subset all triggered the expected assertions.

## Recorded examples

The largest branch column gives the number of events below its first group, excluding the common first event. The imbalance explains why the number of completed groups is a poor measure of the time left. Compare the [combined results](records/checkSplit38.log) with the [independent second-step check](SECOND.md).

| Root | Groups | Events | Vectors | Largest branch | First sides in that branch |
|---:|---:|---:|---:|---:|---|
| [156766961664](records/split-156766961664.json) | 89 | 2,756,464,077 | 1 | 1,190,101,077 | 16 |
| [22017998848](records/split-22017998848.json) | 232 | 12,300,229,910 | 2 | 2,605,719,198 | 20 |
| [3800039424](records/split-3800039424.json) | 254 | 10,909,993,089 | 6 | 2,281,558,862 | 22 |
| [378493992960](records/split-378493992960.json) | 528 | 88,560,831,683 | 1 | 16,027,705,194 | 9, 20 |
| [241591910400](records/split-241591910400.json) | 612 | 140,942,936,665 | 0 | 24,264,719,482 | 7, 23 |

The five roots account for 255,470,455,424 events and 10 vectors. The archived figures use one-level splits except for 378493992960, which uses the two-level option. For 156766961664 both methods gave identical files. The other inputs have a layer digest and an event count, without individual group records.

## A second partition of the most expensive root

For $A=\{30,35,36,37\}$, the original one-level run with Clang's undefined behaviour checks used 612 first groups. A generic build without instrumentation made 86,675 second-group calls in addition to the 612 prefix probes. Both gave exactly the same cost for each first group and no outputs, totalling 140,942,936,665 events including the shared root. The SHA-256 digest of the ordered second-group costs and probe counts was `354a4fcb37761cb3ae8056360246d59a6402cafe097cdb893bba8c37b3cfb5c9`. The digest covers the sequence of little-endian unsigned 64-bit pairs in the refined routine of [the script](splitSearch38.py). Compiler options and elapsed times are outside this digest.

~~~sh
python -I -S -B -X utf8 splitSearch38.py 241591910400 --plain --refine --threads 8 --out largest.json
python -I -S -B -X utf8 checkSplit38.py largest.json
~~~

## Reproduction and checks

The first command checks the saved examples. The next two run the same short example with different partitions. The final two compare their outputs with the archive. The compiler must support C++20 and unsigned 128-bit integers. Use Clang for the default instrumented build, or pass `--plain` for a generic build without the sanitizer.

~~~sh
python -I -S -B -X utf8 checkSplit38.py
python -I -S -B -X utf8 splitSearch38.py 22817030144 --plain --threads 2 --out short.json
python -I -S -B -X utf8 splitSearch38.py 22817030144 --refine --threads 2 --out short-two.json
python -I -S -B -X utf8 checkSplit38.py short-two.json
python -I -S -B -X utf8 checkSplit38.py short.json
~~~

Use a fresh file name for each calculation. The quick example has 39 first groups, 84 second-group calls in the refined version and 4,467,783 events in total. Its vectors are empty. Both splits gave identical rows. A no-corner control (225485783040) used one event. The checker records a digest over the concatenated reference partitions in ascending numerical root order. This also detects two changes of opposite signs that preserve a total. The checker rejected tests with wrong roots, changed program hashes, omitted or duplicated groups, altered event costs, missing, altered or repeated outputs and a true output assigned to a different group.

For a longer test, recompute a positive root either way and compare each partition with the saved rows.

~~~sh
python -I -S -B -X utf8 splitSearch38.py 156766961664 --threads 4 --out first.json
python -I -S -B -X utf8 splitSearch38.py 156766961664 --threads 4 --refine --out next.json
python -I -S -B -X utf8 checkSplit38.py first.json
python -I -S -B -X utf8 checkSplit38.py next.json
~~~

For this input both the 89 one-level calls and the alternative 3,453 two-level calls (plus 89 prefix probes) give the same JSON bytes with the same compiler flags. On other platforms or with other options the compiler description can differ. The checker compares the actual branch costs and outputs.

## 拆开最费时的首组

每个首组 $A$ 从第 0 列开始。设最小边长为 $a\ge14$，次小为 $b$。第 $a$ 列开始的一组 $B$ 只能来自尺寸 $2,\ldots,a-1$。扣掉这些高度后，余量 $q=a-\sum_{s\in B}s$ 要非负。距离下一次释放还有 $\min(\{b-a\}\cup B)$ 列，这段空格总计不能超过 13。若不存在可行的左下角块，直接核对该首组只花一次事件。否则逐个列出 $B$，用规定开头 $(A,B)$ 单独搜索。共享的第一步只记一次，因此总数是 $1+\sum_B(n_B-1)$。

还可以在下一次释放时刻 $u$ 再拆一次。把当时同时结束的高度都加回，得可用高度 $h$。设距再下一次旧块结束有 $d$ 列。尝试未用尺寸的每个子集 $C$，包括空集，要求剩余高度 $r=h-\sum_{s\in C}s$ 非负，并且
$$
r\min(\{d\}\cup C)\le13-q(u-a).
$$
组合生成时对已选部分的子集和预估不会排除一个合法的完整组，因为尚未选的目标尺寸本身就给出一种补法。指定前缀的入口仍要执行该列的空格和底边检验。

为计算共享的开销，先要求第三组再次使用 $A$。这些尺寸已用完，必然失败。若只计一次事件，说明搜索在到达第二个事件之前就停止。否则要将两次共享事件都扣去，此时每个 $B$ 对首事件后的贡献为 $1+\sum_C(n_{B,C}-2)$。每个输出按在 $a$ 开始的尺寸唯一归回一行。

[全部大首组](records/large38.tsv)中的 3,937 行按最小尺寸分成 25 层。核对程序重建各层首组和计数摘要，再对有拆分记录的首组检查每个 $B$、事件总数和全部向量。首组编号 22817030144 的短例子分别用 39 次第一层调用和 84 次第二层调用算出 4,467,783 次事件，两种拆法逐行吻合。首组编号 156766961664 的两种拆法也得到相同的一行输出，连每个分支的事件数都一致。

表中保存的五份记录均使用同一份原始搜索源码，并开启 Clang 的未定义行为检查，触发错误就会中止计算。只检查到启用的项目和实际执行路径。复算时可用上面的短例子先测试编译环境。已有记录的对照不重新执行搜索，几次复算都不能代替全部首组的穷举。

最费时的首组为 30、35、36、37。第一次把它分成 612 组，启用 Clang 未定义行为检查。第二次使用通用编译选项，再拆一层，执行 86,675 次第二层调用及 612 次前缀探测。两次逐组计数相同，共 140,942,936,665 次事件，均未留下向量。

[分组核对程序](checkPartitions38.py)用动态规划按尺寸从大到小生成子集，与拆分程序按从小到大的递归选择逐项比较。对于 3,937 个大首组，第一步共有 313,097 个选择，其中 51,621 个在计入下一事件前就停止。余下的 261,476 个选择共给出 18,396,826 个待试的第二组。加上 `--compile` 后，程序分别运行普通递归和指定开头的递归，在进入第三层时截停。两边实际到达的 11,800,765 个选择逐组相同。这一步不搜索更深的分支。
