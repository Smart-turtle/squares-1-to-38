# Offline review of the search records

Download [review38.html](review38.html) with the **Download raw file** control on GitHub and open the file locally. Switch between English and Chinese at the top of the page. A current desktop browser with Web Crypto and a raw DEFLATE decompressor can read the release archive. No package installation, account or local web server is needed. The file contains readable JavaScript and input data. Its content policy disables network connections from the script.

## Which parts run in the browser?

1. **Coordinates.** Check the 38 sizes, every boundary and all 703 pairs of the construction in 139. Count the occupied unit cells in a second pass. Check a feasible packing with side 6 omitted at 138 as a control.
2. **Initial sets.** Recompute 37 counts by subset-sum dynamic programming. The minimum size fixes the first bit. The remaining sum can leave a gap of at most 13 divided by that minimum, rounded down.
3. **Ten listed vectors.** Recompute their initial sets and zero-based ranks. Use column deficits to find the [forced full columns](PROOF.md). For each square, intersect the sets of subset sums describing possible bottom heights. Split at bottom height 63 of side 14 and test **both** cases. For each interior endpoint, require a possible neighbour in the same column. Removing an unsupported height cannot discard a tiling. Each branch produces an empty set. Select a vector and expand the trace to see the column, the affected side and the number of heights before and after each update. The two projections of the feasible control both survive.
4. **Recorded search.** The totals initially shown in the last panel come from the embedded reference data. To verify them, download the [42.3 MB ZIP](https://github.com/Smart-turtle/squares-1-to-38/releases/download/v1.0.0/MSE-2049089-grid-1218-unified.zip) and choose it in the second panel, still compressed. Alternatively, select the 37 files from 2.raw through 38.raw produced by a fresh full run in a single output directory.

The browser checks the ZIP against SHA-256 `47a50c9b6fb756035def62a30a2ffb4a8d795786102c82b5d1a7606c1defaa52` before opening it. It checks the archived program digest, [run manifest](records/parts.json), 12 sets of run metadata and 37 raw files. Direct selection of the raw files skips these ZIP-specific checks.

For either input, all 30,615 blocks must have valid lengths, hashes and offsets. Each block belongs to a layer and each expected offset must occur exactly once. The page reorders counters by offset, compares the [layer digests and totals](records/layers.json), and matches each terminal vector to its layer, mask, numerical rank and values. Blocks within a layer may be in any order. The final check compares all 12 subtotals and the overall total of 5,561,642,557,236 events.

**Scope.** A match establishes agreement with the published data. It does not prove that the external program visits every necessary branch. For that step see the [mathematical argument](PROOF.md), [source audit](搜索代码复核.md) and [instructions to run the search](README.md#reproduce-the-results). This page is an independent implementation of the checks by the same project. No third-party endorsement is implied.

## Tests on the published inputs

The page was tested locally in desktop Edge. It accepted the release ZIP, the 37 individual files and a layer with reordered blocks. It rejected a modified ZIP, an incomplete set of files, a duplicated block, a truncated block, a damaged block digest, a changed counter with its block hash recomputed and an altered vector with its block hash recomputed. Both languages were checked at widths of 350, 390, 768 and 1280 CSS pixels. There were no browser script errors or external requests during these tests.

## 中文用法

下载[离线核验页](review38.html)后用浏览器打开。页面先核对 139 的坐标、首组总数和已列出的十个向量。选择其中一行可展开高度删减过程。14 号块的底边高度分别按不超过 62 和至少 63 两种情况重新计算。

若要核对原始记录，点击“下载 ZIP”，再点“选择本地 ZIP”，直接选取未解压的文件。若已自行运行完整搜索，也可从同一目录一次选中 2.raw 至 38.raw 共 37 个文件。核对通过时显示 37 层和 30,615 个区块。数据在本机处理。检查记录能发现文件损坏、漏块或计数不一致。原程序是否遗漏分支仍需看[数学证明](PROOF.md)和[代码复核](搜索代码复核.md)，完整复算另见[仓库说明](README.md)。
