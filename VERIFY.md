# Reviewing the computation

[中文步骤](#复核步骤) · [Underlying argument](PROOF.md) · [English paper](paper/Squares38-EN.pdf) · [Review program](verify38.py)

A reviewer can first check what happens to the ten rows in the paper. The expensive question is whether a packing could give another row. The quick tests below cannot answer that question. The last section gives the separate full search.

## Choose the evidence to check

Use this version of the repository. The [original release](https://github.com/Smart-turtle/squares-1-to-38/releases/tag/v1.0.0) contains the same projection search but predates this review program. Use Python 3.10 or later on a 64-bit little-endian machine. Keep assertions enabled. Run commands from the repository root. None of them need network access.

| Input | Command options | Expected checks | What is tested |
|---|---|---:|---|
| Repository alone | none | 11 | Constructions, tables, full columns, small windows, recorded results and the reduced list of initial sets |
| Repository and the original ZIP | `--zip` followed by its path | 15 | Also the archived tree, [historical retries](RETRIES.md), all 37 layers of binary counters and the geometric control |
| Repository, original ZIP and compiler | Both `--zip` and `--compile` | 23 | Also the implemented pruning rules, recursion on small boards, the first two choices of groups, and strip searches |

~~~sh
python -I -S -B -X utf8 verify38.py
python -I -S -B -X utf8 verify38.py --zip MSE-2049089-grid-1218-unified.zip
python -I -S -B -X utf8 verify38.py --zip MSE-2049089-grid-1218-unified.zip --compile
~~~

Use the [42 MB ZIP](https://github.com/Smart-turtle/squares-1-to-38/releases/download/v1.0.0/MSE-2049089-grid-1218-unified.zip) directly. Do not expand or recompress it. The review program checks the SHA-256 digest before copying the selected 65 members to temporary storage. Verification code comes from this checkout. No archived executable is used. The compiler option adds eight tests even when no ZIP is supplied. Use Clang or GCC with C++20 and unsigned 128-bit integers. Set the environment variable `CXX` to the compiler executable if necessary.

Each check runs in a separate Python interpreter and must exit successfully. Its standard output is compared line by line with the corresponding report. A changed line can mean a formatting difference or a substantive disagreement. Inspect the first discrepancy. In the small-root comparison the repository contains a transcript of the generic run. Its complete second set of binary counters is not in the ZIP. The review program checks that transcript and labels this step explicitly.

The [saved report](records/verify38.log) shows all 23 comparisons with the original ZIP and a C++ compiler. The unmodified projection source is required. Tests with a changed source, a truncated ZIP, a one-byte change in a ZIP of the correct length and a changed reference line all failed as intended.

For a separate check of [parallel splitting](SPLIT.md#does-splitting-omit-a-job), run `python -I -S -B -X utf8 checkPartitions38.py --compile`. This stops both kinds of recursion at the same depth, compares each set of second choices, and should reproduce [this report](records/checkPartitions38.log). This extra comparison is outside the 23 checks.

## Read a particular argument

| Question | Where to look |
|---|---|
| Does 139 work with exact coordinates? | [Coordinates](example139.txt) and [independent checks](quick38.py) |
| Why is rounding valid and which rows must be preserved? | [Sections 1 and 3–5](paper/main.tex) and [source review in Chinese](搜索代码复核.md) |
| What do the tables imply, without relying on the search code? | [Read and check the five tables](checkPaper38.py) and [the five contradictions](人工复核.md) |
| Why does the earlier search emit two rows? | [Geometric test and control](GEOMETRY.md) |
| How do I check progress within one very expensive root? | [Branch counts and parallel reruns](SPLIT.md) |
| What does the theorem prover establish? | [Lean evidence and the missing upper bound](CENSUS.md) |
| Which records were preserved independently? | [Software Heritage identifiers](ARCHIVE.md) |

To check only the article, copy `checkPaper38.py` and `paper/main.tex` into one empty folder. From there run the following command. It reads no repository data files. A second check that uses neither the compiler nor TeX is available in the [offline HTML page](review38.html).

~~~sh
python -I -S -B -X utf8 checkPaper38.py main.tex --alone
~~~

## Full search

Choose a new output directory. For the first line, only [prove38.py](prove38.py), Python and the compiler are needed. Its SHA-256 is `8d05d9499cb2bc4874cffbebbe59eae19e2ac5b00c0ace4ed0654f07dcbd37fd`. Expect many CPU-hours. Different workers can finish in different orders. The second line uses the repository to sort the counters by root and compare the complete data.

~~~sh
python -I -S -B -X utf8 prove38.py --threads 8 --out fresh
python -I -S -B -X utf8 checkResults.py fresh
~~~

A completed run should report 9,700,595 initial sets, 5,561,642,557,236 events and ten vectors. A limit, storage error or unfinished run cannot establish the upper bound. A discrepancy report should include the commands, the program hash, compiler and platform, root mask or layer, and the first differing count or vector. A matching run checks reproducibility. The argument for retaining a branch from every hypothetical packing remains essential.

## 复核步骤

先读[中文稿](paper/Squares38-ZH.pdf)。本文限定为轴平行放置，允许实坐标和边界接触。给定论文中的十行水平起点，可以直接用五个区间矛盾排除。要证明没有第十一行，还须检查归约、剪枝和外部穷举。

1. 下载含 `verify38.py` 的仓库版本，进入根目录，运行本页第一条命令。不需要编译器。它会核对论文表格、排布、区间矛盾、已有复算记录以及[首组数的归约](首组计数.md)，共 11 项。
2. 用第二条命令传入原始全量压缩包的路径。程序会先核验文件摘要，然后临时取出 65 个文件，核对[所有超限后的补算](RETRIES.md)、原始记录中的 37 层数据和几何对照，总计 15 项。无需手工解压。压缩包中的程序不会被执行。
3. 有支持 C++20 的 Clang 或 GCC 时，可用第三条命令再做 8 项测试，总计 23 项。它会从仓库源码编译小规模对照和部分分支检查。若输出与记录不同，先检查报错的程序和行号。
4. 上述三种检查都不重新编译 Lean，也不重新搜索全部首组。完整复算用上一节的两条命令，输出目录须为新目录。Lean 的重编和结论范围见[首组计数](首组计数.md#复编-lean)。

另可单独运行 `python -I -S -B -X utf8 checkPartitions38.py --compile`，检查大首组拆分前后的第二步选择是否逐个相同。这是 23 项以外的附加检查。

只想核对论文中的值时，把 `checkPaper38.py` 和英文稿 `main.tex` 放在同一个空目录，用上文带 `--alone` 的命令即可。这个检查无需其他数据，不能发现论文漏掉的起点向量。
