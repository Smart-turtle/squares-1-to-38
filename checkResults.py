"""Verify complete prove38.py runs against order-independent reference data.

python -I -S -B -X utf8 checkResults.py fresh
python -I -S -B -X utf8 checkResults.py /path/to/MSE38/whole
python -I -S -B -X utf8 checkResults.py --partial tiny

Inputs are output folders, or one parent containing disjoint output folders.
Comparison verifies archived results. It cannot establish that a search
program or its execution is correct. It never loads DLLs or compiles code.
"""
import argparse
import hashlib
import json
import struct
import sys
from array import array
from pathlib import Path

if not __debug__ or sys.byteorder != "little" or array("Q").itemsize != 8:
    raise RuntimeError("Use little-endian Python with 64-bit Q and assertions")
ROOT = Path(__file__).resolve().parent
DIGEST = "8d05d9499cb2bc4874cffbebbe59eae19e2ac5b00c0ace4ed0654f07dcbd37fd"
H = hashlib.sha256


def data(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def count(a, top, available):
    # Count choices among [a+1,top] that leave a gap in [0,13//a].
    if available < 0:
        return 0
    dp = [1] + [0] * available
    for s in range(a + 1, top + 1):
        for j in range(available, s - 1, -1):
            dp[j] += dp[j - s]
    return sum(dp[max(0, available - 13 // a):])


def index(z):
    # Rank the initial mask without iterating over the earlier masks.
    assert len(z) == 37 and all(type(x) is int and 0 <= x <= 138 - s
                                for s, x in enumerate(z, 2))
    head = [s for s, x in enumerate(z, 2) if x == 0]
    a = min(head)
    room, rank = 138 - a, 0
    for s in sorted(head[1:], reverse=True):
        rank += count(a, s - 1, room)
        room -= s
    assert 0 <= room * a <= 13
    return a, rank


def read_layer(path, a, n):
    step = [0, 0, 2048, 1024, 512, 256, 128, 96, 32, 16, 8, 4, 2, 1][a] if a < 14 else 1
    pending = set(range(0, n, step))
    counts = array("Q", [0]) * n
    results = set()
    with path.open("rb") as stream:
        while header := stream.read(44):
            assert len(header) == 44, (a, "incomplete header")
            off, size, rows, tag = struct.unpack("<III32s", header)
            assert off in pending and size == min(step, n - off), (a, off, "block index")
            pending.remove(off)
            assert rows <= 10, (a, "unexpected row count")
            body = stream.read(8 * size + 41 * rows)
            assert len(body) == 8 * size + 41 * rows
            assert H(header[:12] + body).digest() == tag, (a, off, "bad checksum")
            block = array("Q", body[:8 * size])
            assert max(block) <= 1 << 58
            counts[off:off + size] = block
            for i in range(rows):
                row = struct.unpack_from("<I37B", body, 8 * size + i * 41)
                key, z = row[0], row[1:]
                assert off <= key < off + size and index(z) == (a, key)
                assert z not in results
                results.add(z)
    assert not pending, (a, "missing blocks", len(pending))
    return counts, results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, nargs="+")
    parser.add_argument("--partial", action="store_true", help="allow a subset of layers")
    args = parser.parse_args()
    assert H((ROOT / "prove38.py").read_bytes()).hexdigest() == DIGEST
    reference = data(ROOT / "records" / "layers.json")
    assert set(reference) == {str(a) for a in range(2, 39)}
    vectors = set()
    for tag in ("17", "21A", "23", "29A"):
        group = data(ROOT / ("survivors" + tag + ".json"))
        for z in group["profiles"]:
            assert sum(1 << s for s, x in enumerate(z, 2) if x == 0) == group["k"]
            vectors.add(tuple(z))
    assert len(vectors) == 10
    layers = {}
    for inp in args.inputs:
        files = [inp / "run.json"] if (inp / "run.json").exists() else sorted(inp.glob("*/run.json"))
        assert files, ("no run metadata", inp)
        for meta in files:
            run = data(meta)
            assert run["program"] == DIGEST and run["engine"] == "raw"
            assert run["case"] is None, "use layer runs, not --case output"
            assert 2 <= run["lo"] <= run["hi"] <= 38
            for a in range(run["lo"], run["hi"] + 1):
                assert a not in layers, ("repeated layer", a)
                layers[a] = meta.parent / (str(a) + ".raw")
    if not args.partial:
        assert set(layers) == set(range(2, 39)), ("missing layers", sorted(set(range(2, 39)) - set(layers)))
    roots = events = leaves = largest = 0
    for a, path in sorted(layers.items()):
        n = count(a, 38, 138 - a)
        counts, found = read_layer(path, a, n)
        expected = {v for v in vectors if index(v)[0] == a}
        assert expected == found, (a, "different terminal vectors")
        total = sum(counts)
        got = dict(roots=n, events=total, vectors=len(found), counts_sha256=H(counts).hexdigest())
        assert got == reference[str(a)], (a, got, reference[str(a)])
        roots += n
        events += total
        leaves += len(found)
        largest = max(largest, max(counts, default=0))
        print(a, n, total, len(found), got["counts_sha256"])
    if set(layers) == set(range(2, 39)):
        assert (roots, events, leaves, largest) == (9700595, 5561642557236, 10, 140942936665)
        print("All 37 layers match the saved projection run.")
    else:
        print("Partial check only.")
    print(roots, "roots,", events, "events,", leaves, "vectors, maximum", largest)
    print("The files agree. This comparison does not rerun the enumeration.")


if __name__ == "__main__":
    main()
