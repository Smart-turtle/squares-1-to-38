# Identifying the archived computation

[Browse the 798 files](https://archive.softwareheritage.org/swh:1:dir:b8cad9a01a2f5b908386c3e845f698cd368e7fd4) · [Download the ZIP](https://github.com/Smart-turtle/squares-1-to-38/releases/download/v1.0.0/MSE-2049089-grid-1218-unified.zip) · [中文说明](#怎样核验存档)

Software Heritage [archived the supplementary ZIP](https://archive.softwareheritage.org/api/1/origin/save/2778222/) from [release v1.0.0](https://github.com/Smart-turtle/squares-1-to-38/releases/tag/v1.0.0). The archive preserves the unpacked source tree and computation records. The ZIP on GitHub is the original download. Later additions to the repository have their own history.

| Object | Software Heritage identifier |
|---|---|
| Snapshot | [swh:1:snp:480ec00bec22b4261b6b20d965f25c5eda06e5ff](https://archive.softwareheritage.org/swh:1:snp:480ec00bec22b4261b6b20d965f25c5eda06e5ff) |
| Outer directory | [swh:1:dir:fd60d08f3825021e95dd8a7e3b449d1224878446](https://archive.softwareheritage.org/swh:1:dir:fd60d08f3825021e95dd8a7e3b449d1224878446) |
| MSE38 directory | [swh:1:dir:b8cad9a01a2f5b908386c3e845f698cd368e7fd4](https://archive.softwareheritage.org/swh:1:dir:b8cad9a01a2f5b908386c3e845f698cd368e7fd4) |
| Projection search | [swh:1:cnt:af75b5e3b5b9537cc82dc766270c7fc6046f5b98](https://archive.softwareheritage.org/swh:1:cnt:af75b5e3b5b9537cc82dc766270c7fc6046f5b98) |

Use [checkArchive38.py](checkArchive38.py) from the repository root with the original ZIP. It uses only Python's standard library. The file is read without extracting or executing any member.

~~~sh
python -I -S -B -X utf8 checkArchive38.py MSE-2049089-grid-1218-unified.zip
~~~

The [offline check](records/archive38.log) first compares the size and SHA-256 of the ZIP. It then calculates identifiers from the file contents, names, modes and directory structure and reconstructs the snapshot with its single HEAD branch. It checks the projection program against the copy at the repository root.

In a separate online check we read the directory listings for the complete MSE38 subtree from Software Heritage. File names, lengths and SHA-256 digests matched for all 798 files in 26 directories, totalling 121,161,445 bytes. The archived [search source](https://archive.softwareheritage.org/api/1/content/sha1_git:af75b5e3b5b9537cc82dc766270c7fc6046f5b98/raw/) also matched byte for byte.

These checks identify the evidence. To examine the proof see the [argument](PROOF.md). For a fresh computation see the [instructions](README.md#reproduce-the-results). The archiving service does not evaluate the theorem.

## 怎样核验存档

[存档回执](https://archive.softwareheritage.org/api/1/origin/save/2778222/)中的 `succeeded` 和 `full` 表示材料已完整归档。直接打开 [MSE38 目录](https://archive.softwareheritage.org/swh:1:dir:b8cad9a01a2f5b908386c3e845f698cd368e7fd4)可查看源码和原始记录。`whole` 内含纯投影搜索的 12 份记录。存档对应 v1.0.0 的全量压缩包，后续补充另见 GitHub 提交历史。

按上文命令可以离线算出整个目录、主程序和快照的标识，不用解压文件。另一次在线核对逐项比对了 26 个目录内全部 798 个文件的名称、长度和 SHA-256，合计 121,161,445 字节。核对存档可以确认所读材料的版本。完整排除 138 仍依赖数学论证与外部计算，归档结果没有同行评审的含义。
