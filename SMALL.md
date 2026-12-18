# Testing the first event at the smaller roots

[中文说明](#小首组的首次分支) · [Source](checkSmall38.py) · [Log](records/small38.log) · [Other minima](FIRST.md)

Let $A$ be an initial set with the two smallest sides $a<b$, where $2\le a\le13$. Write $g=138-\sum_{s\in A}s$. These are the [projection searches](PROOF.md) in which all jobs can move. In particular an unused job can be moved up to time zero if it fits entirely in the first $a$ columns. For $a\ge3$ and $g\ge2$, side 2 makes such a move. For $a=2$ no unused job has side at most $a$.

## Taking the next step

The first release at time $a$ makes $a+g$ units available. Every new side must exceed $g$, or it could start one column earlier. Try every subset $B$ of unused sides satisfying this restriction, including the empty set. Its remaining space $q$ and wait $d$ until the next release are

$$
q=a+g-\sum_{s\in B}s,\qquad d=\min(\{b-a\}\cup B).
$$

Check $q\ge0$ and $qd\le13-ag$. The next release occurs no later than $b\le38$, so this charge lies entirely in the first half.

Whenever the search reaches a child, **every** directly feasible choice here occurs exactly once. For some roots, however, the program discards all the choices at once by looking further ahead. There are 277,548 such roots, all with $a=2$. They require an independent argument.

## Why the early rejections are safe

Fix a directly feasible group $B$. Put $k=\min(\{2,\ldots,38\}\setminus A)$. Before time $a+k$ no job outside $A$ can end. A new job can start only when a member of $A$ ends. We check that $a+k\le69$ in every required case.

Let $S$ consist of all subset sums of the remaining sides outside $A\cup B$, truncated at 138. Track the total $v$ added after $B$, and the smallest cost reaching it. Initially $v=0$ and the cost is $q$ for column $a$. At each column $j$ with $a<j<a+k$, the space before these additions is

$$
r_j=q+\sum_{s\in A,\ a<s\le j}s.
$$

If $j\notin A$, keep $v$. Otherwise allow any $v'\in S$ such that $v'-v\in S$ and $v'\le r_j$. Charge $r_j-v'$ for this column and keep the least cost for each new total. Discard costs greater than $13-ag$.

A true continuation has to pass because both the cumulative sum and each increase come from subsets, and no job in the new stock has ended. The sets used in different transitions need not be disjoint in this test. This can admit extra possibilities. Retaining the cheapest way to reach each total is safe since the relaxed future depends only on that total. All **354,303** omitted choices fail even this relaxation.

## Reproduction

~~~sh
python -I -S -B -X utf8 checkSmall38.py
~~~

The script joins the subset lists for sides 2 through 19 and 20 through 38, and compares the resulting masks in order with the C++ generator. A temporary observer at the second level checks the state and records the selected group before returning. The script checks the program hash before and after. It uses the same compiler setup as [the search](README.md).

| Classification | Roots |
|---|---:|
| An unused 2 could move to zero | 1,894,523 |
| No group passes the direct test | 585,354 |
| All direct choices fail the extra test above | 277,548 |
| At least one choice is visited | 6,939,233 |
| Total | 9,696,658 |

There are **15,591,688** recorded choices, including 3,893,049 empty ones. Together with the [full-wall case](FIRST.md) this checks the first event on all 9,700,595 inputs. No deeper search or global completeness claim follows from these tests alone.

## 小首组的首次分支

设首组为 $A$，最小两条边长为 $a<b$，其中 $2\le a\le13$。首列留空 $g$。若 $a\ge3$ 且 $g\ge2$，就能把 2 号块放到零点。这样排除 1,894,523 个首组。

到第 $a$ 列时，释放出 $a$ 格，空位共 $a+g$ 格。新组 $B$ 中每个尺寸都必须大于 $g$，否则能提前一列。空集也要试。设剩余高度为 $q=a+g-\sum_{s\in B}s$，到下一次释放还要等 $d=\min(\{b-a\}\cup B)$ 列。必须有 $q\ge0$ 和 $qd\le13-ag$。另有 585,354 个首组没有任何选择能通过。

对 6,939,233 个确实产生分支的首组，直接算出的新组与搜索记录逐个相符。共计 15,591,688 个分支，其中 3,893,049 个选择暂时不启动方块。

还剩 277,548 个首组，最小边长都是 2。它们共给出 354,303 个能通过上述检查的新组，原程序提前全部剪掉。下面单独检查这些选择。

取不在首组内的最小边长 $k$。在第 $a+k$ 列以前，新块都还没结束。逐列跟踪 $B$ 之后累积启动的高度，只允许在有首组块结束时增加。把剩余尺寸的全部子集和列成集合。要求累计高度和每次增量都属于这个集合。每次扣除当前列的空格，同样的累计高度只保留花费最少的一种。这里甚至允许各次增量所用的方块重复。真实排程也满足这些放宽后的条件。逐个算到第 $a+k-1$ 列，354,303 个选择仍然全部超支。

加上[大首组的核验](FIRST.md)，首次分支已覆盖 9,700,595 个首组。深层分支与全局覆盖仍需完整计算。
