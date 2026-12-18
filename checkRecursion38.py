"""Compare the complete projection recursion with direct integer starts.

From the repository root run
    python -I -S -B -X utf8 checkRecursion38.py
This finite regression checks additional small boards. It does not perform
the 138 by 138 search. Only stocks using sides 2 through 38 are permitted.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from types import SimpleNamespace
import hashlib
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


def mask(sides):
    return sum(2**s for s in sides)


def try_build(lib, w, h, stock, root, early, rigid, minimal=False):
    mode = (4 if minimal else 894) + (128 if rigid else 0)
    cap = 16
    while True:
        rows = (I * (37 * cap))()
        size, counts = I(), (L * 10)()
        rc = lib.exhaust(rows, cap, c.byref(size), (U * 1)(mask(root)), 1,
                         1 << 58, mode, w, h, mask(stock), early, counts, (I * 64)())
        if rc == 1:
            cap *= 2
            continue
        assert rc == 0, (w, h, stock, root, early, mode, rc)
        out = {tuple(rows[37*j+s-2] for s in stock) for j in range(size.value)}
        assert len(out) == size.value
        return out, counts[0]


def subsets(sides):
    for m in range(len(sides)+1):
        yield from combinations(sides, m)


def direct(w, h, stock, root, ctr):
    """No event or bit recurrence. Enumerate all positive starts off the wall."""
    a = min(root)
    large = [s for s in stock if s > a]
    # Directly test the covering property at every unit column.
    chains = [set(b) for b in subsets(large) if sum(b) == w]
    total = w*h-sum(s*s for s in stock)
    budgets = {False: sorted({0, total//2, total}), True: []}
    if h == sum(root):
        budgets[True] = sorted({0, min(total, a-1)})
    required = {(b, n): set() for b in budgets for n in budgets[b]}
    possible = {key: set() for key in required}
    if any(s == w and s not in root for s in stock):
        return required, possible
    choices = [(0,) if s in root else range(1, w-s+1) for s in stock]
    for vec in product(*choices):
        ctr["starts"] += 1
        gaps = [h]*w
        for t, s in zip(vec, stock):
            for j in range(t, t+s):
                gaps[j] -= s
        if min(gaps) < 0:
            continue
        cost = sum(gaps[:w//2])
        times = dict(zip(stock, vec))
        # A free square can move to v precisely if all its newly
        # occupied cells have room. Test every earlier v, including those
        # not at an event. This also forces starts of free jobs to be ends.
        loose = {s for s, t in times.items()
                 if any(min(gaps[v:min(t, v+s)]) >= s for v in range(t))}
        if not loose:
            for n in budgets[False]:
                if cost <= n:
                    required[False, n].add(vec)
                    possible[False, n].add(vec)
        if not budgets[True] or any(s <= a for s in loose):
            continue
        feasible = [b for b in chains
                    if all(sum(times[s] <= k < times[s]+s for s in b) == 1
                           for k in range(w))]
        if not feasible:
            continue
        # Rigid search can keep extra vectors by pooling bottom endpoints.
        # A genuine vector has one chain containing every loose job.
        needed = any(loose <= b for b in feasible)
        for n in budgets[True]:
            if cost <= n:
                if needed:
                    required[True, n].add(vec)
                    if loose:
                        ctr["chain exception"] += 1
                    if len(feasible) > 1:
                        ctr["multiple chains"] += 1
                possible[True, n].add(vec)
    return required, possible


def boards():
    for w in range(5, 13):
        for stock in subsets(tuple(range(2, min(7, w)+1))):
            if not stock or len(stock) > 6:
                continue
            floor = (sum(s*s for s in stock)+w-1)//w
            for root in subsets(stock):
                if not root:
                    continue
                lower = max(sum(root), floor)
                for h in range(lower, lower+2):
                    yield w, h, stock, root
    # Here at least one full chain is possible, sometimes with two
    # different continuations at an interior endpoint.
    for stock, root, widths in [
        ((2,5,6,7,8,9), (5,6,7), (15,)),
        ((2,3,5,6,8,9,11,12), (5,6,8,9), (17,18,19,20,21)),
        ((2,3,5,6,7,8,9,10), (5,6,7,8), (15,16,17,18,19,20)),
        ((2,3,5,6,7,8,9,10), (5,6,7,10), (16,17,18,19,20)),
        ((2,3,5,6,7,8,9,10), (5,6,9,10), (16,17,18,19,20)),
        ((2,3,5,7,8,9,11,12), (5,7,8,9), (17,18,19,20,21)),
        ((2,4,6,7,8,9,10,11), (6,7,8,9), (17,18,19,20,21)),
        ((2,3,5,7,8,10,11,13), (5,7,8,10), (19,20,21,22,23)),
        ((2,3,5,8,9,10,12,13), (5,8,9,10), (20,21,22,23,24)),
        ((2,3,5,7,9,10,12,13), (5,7,9,10), (21,22,23,24)),
        ((2,3,5,6,8,10,12,14), (5,6,8,10), (20,21,22,23,24)),
        ((3,4,7,8,9,10,11,12), (7,8,9,10), (19,20,21,22,23,24)),
        ((4,5,9,10,12,13,14,15), (9,10,12,13), (25,26,27,28,29)),
        ((6,7,13,14,15,16,17,18), (13,14,15,16), (31,32,33,34,35)),
        ((6,8,14,15,16,17,18,19), (14,15,16,17), (33,34,35,36,37)),
        ((9,11,20,23,25,27,29,31), (20,23,25,27), (54,56,58)),
        ((13,15,28,29,30,31,32,33), (28,29,30,31), (62,63,64)),
        ((2,3,5,6,7,8,9), (5,6,7), (15,)),
        ((2,3,5,7,8,9,10), (5,7,8), (17,)),
        ((2,3,5,8,9,10,11), (5,8,9), (19,)),
        ((2,3,4,5,6,7), (2,5,6), (12,13,14,15,16,17,18,19)),
        ((2,3,4,5,6,7,8), (2,4,6,8), (11,12,13,14,15,16,17,18)),
        ((2,3,4,5,6,7,8), (2,3,7,8), (13,14,15,16,17,18,19)),
        ((3,4,5,6,7,8), (3,6,7), (11,12,13,14,15,16,17,18)),
        ((4,5,6,7,8,9,10), (4,6,8,10), (13,14,15,16,17,18,19,20)),
        ((2,5,7,9,11,13), (2,9,13), (20,22,24,25,26,27,28,29)),
    ]:
        for w in widths:
            if w*sum(root) >= sum(s*s for s in stock):
                yield w, sum(root), stock, root


def check(lib):
    ctr = Counter()
    seen = set()
    for case in boards():
        if case in seen:
            continue
        seen.add(case)
        need, allow = direct(*case, ctr)
        for (rigid, n), reference in need.items():
            tag = "rigid" if rigid else "free"
            out, visits = try_build(lib, *case, n, rigid)
            raw, steps = try_build(lib, *case, n, rigid, minimal=True)
            assert reference <= out <= raw <= allow[rigid, n], (
                case, n, tag, reference-out, out-raw, raw-allow[rigid,n])
            assert visits <= steps
            ctr[tag+" requests"] += 1
            ctr[tag+" positive"] += int(bool(reference))
            ctr[tag+" vectors"] += len(reference)
            ctr[tag+" additional"] += len(out-reference)
            ctr["events with bounds"] += visits
            ctr["events without bounds"] += steps
            ctr["discarded extras"] += len(raw-out)
    print("Distinct boards with a specified initial set", len(seen))
    for k in sorted(ctr):
        print(k, ctr[k])
    assert ctr["chain exception"] and ctr["multiple chains"]
    assert ctr["events with bounds"] < ctr["events without bounds"]
    print("Both recursion modes retain every required vector on these boards.")
    print("This test covers small instances only.")


def main():
    with tempfile.TemporaryDirectory(prefix="recursion38-") as td:
        lib, _ = pr["build"](Path(td), SimpleNamespace(compiler=None, generic=True))
        try:
            check(lib)
        finally:
            if os.name == "nt":
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)


if __name__ == "__main__":
    main()
