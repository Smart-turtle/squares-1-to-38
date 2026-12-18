# The first event when the two walls are full

[中文说明](#大首组的首次分支) · [Test program](checkFirst38.py) · [Results](records/first38.log)

The [projection argument](PROOF.md) needs a fixed bottom chain when the minimum $a$ in the initial set $A$ is at least 14. This accounts for most of the search time. Here the first branching step can be derived directly and checked on every such input.

Every initial side is at least 14 and their sum is 138. There are at least four members since $36+37+38=111$. There are at most seven since $14+\cdots+21=140$. Enumerate combinations of these cardinalities without using the root generator. There are 3,937 sets.

Let $C$ consist of those $c\in A$ with $c>a$ for which $138-c$ is a subset sum of unused sides strictly greater than $a$. Only these corner squares can start a complete bottom chain. The ordinary subset sum test uses unbounded Python integers and sets. Exactly eight inputs have no possible corner. All eight have $a\ge31$.

## A direct enumeration

At time $a$ only the square of side $a$ ends. Since $c>a$, a bottom square cannot start here. Write $b$ for the second smallest side of $A$. The new group $B$ must be a subset of $\{2,\dots,a-1\}$, since only $a$ units of space have been released and the square of that size has already been used. Put

$$
q=a-\sum_{s\in B}s,\qquad
d=\min(\{b-a\}\cup B).
$$

The next ending occurs at $a+d\le b\le38$, before the half-budget changes. Thus $q\ge0$ and $qd\le13$ are necessary. The empty choice is included in the test and always fails since $a\ge14$. No new job here could use any part of the earlier columns because they were full. These elementary conditions describe the reference list at this step. Later events still have to be checked.

For each member of the list we can write out the entire relevant state. The remaining stock is the complement of $A\cup B$ in the sides 2 through 38. The gaps before time $a$ are zero and the full budget at entry is still 26. The possible bottom endpoints relative to this time are $c-a$ for $c\in C$. Every job of the first group ends at its side length. A new job of side $s$ ends at $a+s$. Heights add when two jobs end together. This happens in 167,437 branches. In 1,297 branches the next ending uses up the entire early allowance.

## Comparing with the implementation

Run the following command from the repository root with a C++20 compiler as described in the [README](README.md).

~~~sh
python -I -S -B -X utf8 checkFirst38.py
~~~

The script checks the published program's hash and inserts a recorder at the entry of `next` in a temporary copy of its C++ string. The entire first branching step, including the recursive choice of members, runs with the usual options. On entry at level two we copy the state and return immediately. This retains the ordinary backtracking steps between siblings.

For each input we compare both the membership of every branch and its state. Duplicate or missing groups fail. The **313,097** matching branches include the first step of all ten known terminal vectors. No test here relies on the published event counters. This is an exhaustive check of one branching step only.

For the digest, order the records by minimum, root mask and new group mask. Each record starts with eight little-endian 64-bit unsigned integers giving the root mask, group mask, current time, future date mask, unused mask, gap, budget and endpoint mask. Append 76 bytes giving ending heights at times 1 through 76, then 37 bytes giving starts for sides 2 through 38, with 255 for an unused square.

## 大首组的首次分支

当首组最小边长 $a$ 至少为 14 时，左墙和底墙都必须满长。首组 $A$ 的边长和为 138，含 4 至 7 块。直接按块数列组合得到 3,937 组。角块边长 $c$ 必须属于首组且大于 $a$。底墙余下的 $138-c$ 必须是尚未使用且大于 $a$ 的边长的子集和。仅有 8 组找不到这样的角块，最小边长均至少为 31。

到第 $a$ 列，只有 $a$ 号块结束，角块尚未结束。此时只能从 2 到 $a-1$ 中选出一组 $B$ 启动。设首组第二小的边长为 $b$，空隙为 $q=a-\sum_{s\in B}s$。下次释放还要等 $d=\min(\{b-a\}\cup B)$ 列，此时仍在前半区。因此要满足 $q\ge0$ 和 $qd\le13$。空集也纳入检查，但会超支。

[核验脚本](checkFirst38.py)按这两个条件独立列举，再让原程序在临时副本中只走第一步。它逐项核对新组、日期、库存、间隙、预算、底边端点、到期总高度和已用方块的起点。3,929 个可选角块的首组共得到 313,097 个分支，全部吻合。其中有 167,437 个分支存在同列结束的方块，需要合并到期高度。另有 1,297 个分支到下一次释放时正好用完 13 格预算。十个已知终点的第一步均保留。复算命令见上文。这项检查只覆盖第一次分支。
