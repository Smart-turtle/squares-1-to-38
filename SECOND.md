# Comparing the second branching step on all initial sets

[中文说明](#第二次分支的逐项核查) · [Smaller minima](checkSmallSecond38.py) · [Full walls](checkSecond38.py) · [Search source](prove38.py)

The [first checks](FIRST.md) give every group $B$ that the program visits after the initial set $A$. The next question is whether it misses a possible group $C$ at the following release. The two tests below compare the actual sets of choices, including the empty choice. Their reference calculation uses ordinary subsets, release dates and a short interval of relaxed scheduling.

~~~sh
python -I -S -B -X utf8 checkSecond38.py
python -I -S -B -X utf8 checkSmallSecond38.py
~~~

Use 64-bit little-endian Python 3.10 or newer with assertions, and a C++20 compiler supporting 128-bit unsigned integers. Set `CXX` if needed. Each test builds a temporary copy of the search with a recorder that stops at entry to level three. It needs no previous run. The tables summarize the [small minima](records/smallSecond38.log) and the [full walls](records/second38.log).

| Item | Minimum 2 to 13 | Minimum at least 14 |
|---|---:|---:|
| Initial sets $A$ | 9,696,658 | 3,937 |
| First choices $B$ observed | 15,591,688 | 313,097 |
| An unused side could start earlier | 1,355,422 | 51,621 |
| No locally admissible $C$ | 1,380,098 | 1,784 |
| All local choices ruled out by a short interval | 691,617 | 1,187 |
| At least one $C$ observed | 12,164,551 | 258,505 |
| **Choices $C$ observed** | **40,866,349** | **11,800,765** |
| Including the empty choice | 4,842,643 | 49,500 |
| Including releases at which two jobs end together | 9,329,106 | 2,921,438 |

The four rows immediately after $B$ partition the choices of $B$. The last two rows are subsets of the $C$ row and can overlap. Each choice is counted at its own parent. The total is **52,667,114** observed choices. Checks at the first two releases do not certify the remaining recursion.

## Capacity and start times

Take $a=\min A$, $g=138-\sum_{s\in A}s$ and $q=g+a-\sum_{s\in B}s$. The initial interval $[0,a)$ has gap $g$. Write $u$ for the first end strictly after $a$ and $v$ for the next distinct end of jobs in $A\cup B$. These are obtained from the dates of the initial jobs other than $a$ and the dates $a+s$ for $s\in B$. There are at least three further initial sizes, so $u<v\le38$. Only the two smallest remaining initial sizes are needed to find these dates.

Over $[a,u)$ the gap is $q$. A still unused size $s$ would fit entirely before $u$ if

$$
s\le q,\qquad s\le \max(u-a,\min(g,u)).
$$

Indeed the job can use the last $s$ columns before $u$ when $s\le u-a$. Otherwise the two gaps must both be at least $s$ and the entire interval must have length at least $s$. This contradicts earliest placement. A fit wholly before $a$ has already been tested. When a bottom chain is fixed we have $g=0$ and $q\le a$, so any such job is movable.

At $u$ add the sizes of **all** jobs ending there to $q$ to get height $h$. The remaining budget before column 69 is $p=13-ag-q(u-a)$. Form subsets $C$ of unused sizes with

$$
r=h-\sum_{s\in C}s\ge0,\qquad
r\min(\{v-u\}\cup C)\le p.
$$

This includes $C=\varnothing$ when $r(v-u)\le p$. A new movable side must exceed $q$ since otherwise it could start one column earlier. If the bottom chain is fixed then its members exceed $a$, hence also $q$. The admissible initial corners are determined [at the first step](FIRST.md). None can end before $u$. If the only possible corner ends exactly at $u$, there must be a side greater than $a$ in $C$.

## Checking branches stopped before the next choice

If there are local choices and the solver takes any, the tests require exact equality of the lists up to order, with no duplicates. If there are local choices and it takes none, the following relaxation must fail. It independently accounts for **851,611** small-minimum candidate groups and **6,156** full-wall candidate groups.

Let $T$ be the unused sides just before $C$ and $e=u+\min T$. Check $e\le69$ in every instance where the relaxation is needed. No job started from $T$ can end before $e$. Compute subset sums $S$ of $T$ up to 138. Begin with each candidate's load $x=\sum_{s\in C}s$ at zero cost. Between releases, charge the product of the interval length and the unused height, $\Delta t\,(h-x)$. Remove costs exceeding $p$.

At an old release before $e$, increase $h$ by the total released there. Allow any new load $y$ with $x\le y\le h$, $y\in S$ and $y-x\in S$. Keep only the lowest cost per load. It is safe to skip $h-y$ greater than the remaining budget, since at least one column is charged. A real continuation would meet these conditions. Reusing a size across different subset-sum tests is allowed and can only add possibilities. If every load disappears by $e$, the omitted branches are impossible.

The [smaller-root test](SMALL.md) separately justifies 354,303 local choices of $B$ eliminated before this comparison. The [wall test](FIRST.md) handles eight initial sets with no possible corner. The program hash is checked before and after instrumentation. The small-minimum digest includes the root lists and the recorder's ordered blocks, so a different traversal or batching can change that digest.

## 第二次分支的逐项核查

首组 $A$ 在第 0 列开始。最小块 $a$ 结束时启动一组 $B$，下次有块结束时启动一组 $C$。新检查逐项比较了 **52,667,114** 个实际访问的 $C$。两条命令在本页开头，日志按最小尺寸分层列出。复核止于第二次选择，后续分支仍需完整搜索。

设首列空高为 $g$，第 $a$ 列空高为 $q=g+a-\sum_{s\in B}s$。将 $A$ 中尚未结束的块和 $B$ 中各块的结束时间合并，取前两个不同时间 $u<v$。若某个未用尺寸 $s$ 满足 $s\le q$，并且 $s\le u-a$ 或者同时满足 $s\le g$ 和 $s\le u$，它就能在 $u$ 之前的最后 $s$ 列放下。压紧后不可能留下这种空位。底边固定时 $q\le a$，所以这样的块一定可移动。

在 $u$ 同时结束的各块都要归还高度。将归还的总高度加上 $q$ 得 $h$。前 69 列的剩余额度为 $p=13-ag-q(u-a)$。枚举大于 $q$ 的未用尺寸组成的子集 $C$，包括空集。令 $r=h-\sum_{s\in C}s$，必须有 $r\ge0$ 且 $r\min(\{v-u\}\cup C)\le p$。若唯一可行的左下角块恰在此时结束，则 $C$ 还要包含大于 $a$ 的底边后继。

程序只要走出一个分支，检查就要求它完整列出这里所有合法选择，每种一次。如果合法选择非空而程序全部跳过，就另外检验一小段时间。设选 $C$ 前未用的尺寸为 $T$。在 $e=u+\min T$ 之前，新块都不能结束。把 $C$ 的总高度作为起点。每到旧块的结束时刻，新块的累计总高度和本次增加的高度都必须是 $T$ 的子集和。对每个总高度只保留耗费空格最少的路径，允许不同步骤重复使用同一尺寸，所以真实续排一定不会被误删。若到 $e$ 时连这种放宽的安排也不存在，就能排除所有跳过的选择。

小首组中有 691,617 个 $B$ 需要这一步，排除 851,611 个候选 $C$。大首组中有 1,187 个 $B$ 需要这一步，排除 6,156 个候选 $C$。另有 354,303 个候选 $B$ 在更早阶段已被[小首组检验](SMALL.md)排除。它们没有加入本次的第二层计数。
