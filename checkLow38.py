"""Enumerate the low-deficit case of the rigid search.

This checks only 14 <= a <= 25 and D(69) <= 25-a. See lean/Delay38.lean.
The source of prove38.py and the 138 by 138 board are unchanged.
By default just check the listed controls and the saved result file.
To repeat the search, use --run OUTPUT.jsonl with a new file.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from types import SimpleNamespace
import hashlib
import json
import os
import runpy
import tempfile

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
source = here / "prove38.py"
assert hashlib.sha256(source.read_bytes()).hexdigest() == (
    "8d05d9499cb2bc4874cffbebbe59eae19e2ac5b00c0ace4ed0654f07dcbd37fd")
pr = runpy.run_path(str(source))
I, L, U = (pr[k] for k in ("I", "L", "U"))
c = pr["c"]


def search(lib, path, early):
    """A return code other than 0 aborts the run. No partial count is used."""
    k = path[0]
    a = (k & -k).bit_length()-1
    assert 14 <= a <= 38 and early < a
    assert sum(s for s in range(2,39) if k >> s & 1) == 138
    cap = 2
    while True:
        rows, n, metrics = (I*(37*cap))(), I(), (L*10)()
        rc = lib.exhaust(rows, cap, c.byref(n), (U*len(path))(*path), len(path),
                         1 << 58, 1022, 138, 138, (1 << 39)-4, early, metrics, (I*64)())
        if rc == 1:
            cap *= 2
            continue
        if rc != 0:
            raise RuntimeError((a,k,early,rc))
        return metrics[0], [list(rows[j:j+37]) for j in range(0,37*n.value,37)]


def controls(lib):
    checked = 0
    for key in ("17", "21A", "23", "29A"):
        data = json.loads((here/f"survivors{key}.json").read_bytes())
        for v in data["profiles"]:
            z = dict(enumerate(v, 2))
            times = sorted(set(z.values()) | {z[s]+s for s in z})
            path = [sum(1 << s for s in z if z[s]==t) for t in times if t <= max(v)]
            assert path[0] == data["k"]
            d = 69*138-sum(s*min(s,max(0,69-z[s])) for s in z)
            assert 0 < d <= 13 and min(s for s in z if z[s]==0)+d >= 26
            assert search(lib, path, d)[1] == [v]
            assert not search(lib, path, d-1)[1]
            checked += 1
    assert checked == 10
    print("Ten complete event paths pass at their true half-deficit and fail one unit below.",flush=True)


def roots():
    # Independent high-sum subset enumeration. No stored flags or root masks.
    def loop(a, last, total, mask):
        if total == 0:
            yield (a, mask)
        elif total > 0:
            for s in range(last+1, min(38,total)+1):
                yield from loop(a, s, total-s, mask+(1 << s))
    return sorted(x for a in range(14,26) for x in loop(a,a,138-a,1 << a))


def report(file, expected):
    raw = [json.loads(line) for line in file.read_bytes().splitlines()]
    assert sorted((a,k) for a,k,_,_ in raw) == expected
    events, counts, leaves = Counter(), Counter(), Counter()
    for a,k,n,vs in raw:
        assert type(n) is int and 0 <= n <= 1 << 58 and isinstance(vs, list)
        events[a] += n
        counts[a] += 1
        leaves[a] += len(vs)
    print("minimum, maximum half-deficit, roots, events, outputs")
    for a in sorted(counts):
        print(a,25-a,counts[a],events[a],leaves[a])
    print("Total",len(expected),sum(events.values()),sum(leaves.values()))
    check = hashlib.sha256(
        b"".join((json.dumps(r,separators=(",",":"))+"\n").encode("ascii")
                  for r in sorted(raw))).hexdigest()
    print("Sorted data SHA-256",check)
    if sum(leaves.values()):
        raise RuntimeError("Inspect the surviving vectors")
    assert check == "0e7d21dcda5c411536933bef9056ceb898ecb79cba4d32263bc71d4e42b10195"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run",type=Path)
    p.add_argument("--read",type=Path,default=here/"records"/"low38.jsonl")
    p.add_argument("--threads",type=int,default=8)
    opt = p.parse_args()
    assert 1 <= opt.threads <= 128
    expected = roots()
    assert len(set(expected)) == len(expected)
    for a in range(14,26):
        assert sum(s == a for s,_ in expected) == pr["census"](a)
    print("Independent root list",len(expected),flush=True)
    with tempfile.TemporaryDirectory(prefix="low38-") as tmp:
        lib, _ = pr["build"](Path(tmp),SimpleNamespace(compiler=None,generic=False))
        try:
            controls(lib)
            if opt.run is not None:
                def task(item):
                    a,k = item
                    n,vs = search(lib, [k], 25-a)
                    return a,k,n,vs
                with opt.run.open("x",encoding="ascii",newline="\n") as out:
                    with ThreadPoolExecutor(max_workers=opt.threads) as executor:
                        todo = [executor.submit(task,r) for r in reversed(expected)]
                        total = 0
                        for i,f in enumerate(as_completed(todo),1):
                            r = f.result()
                            out.write(json.dumps(r,separators=(",",":"))+"\n")
                            out.flush()
                            total += r[2]
                            if i % 200 == 0 or r[3]:
                                print("Completed",i,"events",total,"latest",r[0],r[1],len(r[3]),flush=True)
        finally:
            if os.name == "nt":
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)
    report(opt.run if opt.run is not None else opt.read,expected)


if __name__ == "__main__":
    main()
