"""Independent finite checks for Strip38.lean, using only the standard library.

Use --replay to run two additional C++ searches on the remaining column
capacities. The extra searches are external. The Lean theorems only
classify the schedules up to row 68 in a specific four-square wall case.
"""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import runpy
import tempfile

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parent
LEAN = ROOT/"Strip38.lean"
if not LEAN.exists():
    LEAN = ROOT/"lean"/"Strip38.lean"
REC = ROOT if (ROOT/"Strip38.log").is_file() else ROOT/"records"
STOCK = frozenset(range(4,30)) - {16,27}


def audit():
    text = LEAN.read_text(encoding="utf-8")
    log = REC/"Strip38.log"
    info = json.loads((REC/"Strip38.check.json").read_bytes())
    assert info["exit_code"] == 0 and info["isolated"] and info["source_files"] == 1
    assert "--trust=0" in info["options"] and "version 4.33.1" in info["lean"]
    assert hashlib.sha256(LEAN.read_bytes()).hexdigest() == info["source"]
    assert hashlib.sha256(log.read_bytes()).hexdigest() == info["output"]
    cmds = re.findall(r"(?m)^#print axioms (\S+)$",text)
    assert cmds[-1] == "FirstNine38.sharpen"
    assert not re.search(r"(?m)\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by|run_tac)\b|^\s*(axiom|opaque)\b",text)
    seen = []
    for line in log.read_text(encoding="utf-8").splitlines():
        assert "depends on axioms: " in line or "does not depend on any axioms" in line
        if "depends on axioms: " in line:
            assert set(line.split("depends on axioms: [")[1].strip("]").split(", ")) <= {
                "propext","Classical.choice","Quot.sound"}
        seen.append(line.split("'")[1])
    assert seen == cmds and len(cmds) == info["theorems"]
    print("Verified source and log digests,",len(cmds),"saved axiom reports.")
    return text


def schedules():
    # Choose all starts of a row and subtract each entire job at once.
    # There are 9 rows. Use absolute sizes, with y=54 as the local origin.
    free = [16]*9
    result = []
    def fill(y,left,starts,minimum):
        if y == 9:
            result.append((sum(free),tuple(starts)))
            return
        if sum(free[:y+1]) <= 10:
            fill(y+1,left,starts,4)
        for s in range(minimum,free[y]+1):
            end = min(9,y+s)
            if s not in left or min(free[y:end]) < s:
                continue
            for t in range(y,end):
                free[t] -= s
            fill(y,left-{s},starts+[(s,y)],s+1)
            for t in range(y,end):
                free[t] += s
    fill(0,STOCK,[],4)
    return sorted(result)


def assignments(starts):
    occupied = set()
    def rec(j,items):
        if j == len(starts):
            yield tuple(items)
            return
        s,y = starts[j]
        for x in range(17-s):
            patch = {(i,k) for i in range(x,x+s) for k in range(y,y+s)}
            if patch.isdisjoint(occupied):
                occupied.update(patch)
                yield from rec(j+1,items+[(s,x,y)])
                occupied.difference_update(patch)
    return rec(0,[])


def capacities(text):
    # Count the exact starts, then independently fill the narrow part.
    rows = schedules()
    assert len(set(rows)) == len(rows) == 38
    found = {frozenset(dict(items)) for k,items in rows}
    block = text.split("def groups : List (Finset ℕ) := [")[1].split("]")[0]
    expected = {frozenset(map(int,c.split(","))) for c in re.findall(r"\{([0-9,]+)\}",block)}
    assert found == expected and len(found) == 13
    shapes = {}
    n = 0
    for k,m in rows:
        sides = set(dict(m))
        assert len(m) == len(sides)
        if 15 in sides:
            assert (k,m) == (9,((15,0),))
        else:
            assert 3 <= len(sides) <= 5 and sides <= set(range(4,12))
            assert len(sides & set(range(4,8))) >= 2
            assert 1 <= len(sides & set(range(8,12))) <= 2
        for place in assignments(m):
            n += 1
            occ = {(i,j) for s,x,y in place for i in range(x,x+s) for j in range(y,y+s)}
            assert len(occ) == sum(s*s for s in sides)
            assert 9*16-sum(j<9 for i,j in occ) == k
            # The first 12 of the 16 narrow columns are in the left half.
            budget = 11 - (9*12 - sum(i<12 and j<9 for i,j in occ))
            # Above row 62, already active pieces occupy an initial segment.
            top = tuple(sum((i,j) in occ for j in range(9,24)) for i in range(16))
            assert all(all((i,j) in occ for j in range(9,9+top[i])) for i in range(16))
            rem = tuple(sorted(STOCK-sides))
            band = tuple(75-q for q in top)
            assert 36+20*73+sum(band)+31*75+34*71-sum(s*s for s in rem) == 23-k
            assert budget >= 0
            key = rem,band
            shapes[key] = max(shapes.get(key,0),budget)
    assert n == 304 and len(shapes) == 116
    print("First nine rows",len(rows),"paths,",len(found),"sets,",n,"horizontal arrangements,",len(shapes),"distinct profiles.")
    print("Paid cells and path counts",sorted(Counter(k for k,m in rows).items()))
    return shapes

def post15():
    # Independently generate all possible successive row totals. Charge
    # every row separately and do not assume the forced empty batches.
    opt = sorted(STOCK-{15})
    choices = [[] for i in range(70)]
    def generate(idx,current):
        if sum(current) > 69:
            return
        choices[sum(current)].append(frozenset(current))
        for j in range(idx,len(opt)):
            if sum(current)+opt[j] > 69:
                break
            generate(j+1,current+(opt[j],))
    generate(0,())
    for r in (36,37):
        width = [32,32,89-r,89-r,123-r,123-r]
        out = Counter()
        def fill(t,used,money,first,gaps):
            if t == 6:
                A,B,C,D,E,F = first
                assert sum(A) == 32 and sum(C) == 57-r and not B and not D
                assert gaps[:4] == [0,0,0,0]
                assert sum(E)+gaps[4] == 34+4*(4 in A)
                assert ((5 not in A and gaps[4:] == [0,0] and not F)
                        or (5 in A and gaps[4:] == [0,1] and F == {4})
                        or (5 in A and gaps[4:] == [1,0] and F == {6}))
                out[tuple(sorted(F))] += 1
                return
            for gap in range(min(money,width[t])+1):
                for group in choices[width[t]-gap]:
                    if not group.isdisjoint(used):
                        continue
                    for s in group:
                        for i in range(t+1,min(6,t+s)):
                            width[i] -= s
                    if min(width) >= 0:
                        fill(t+1,used|group,money-gap,first+[group],gaps+[gap])
                    for s in group:
                        for i in range(t+1,min(6,t+s)):
                            width[i] += s
        fill(0,frozenset(),1,[],[])
        assert [out[()],out[(4,)],out[(6,)]] == (
                [3459+1411,400,373+167] if r==36 else [2653+1299,362,242+138])
        print("After side 15, lower side",r,"row-68 groups and multiplicities",sorted(out.items()))


def replay(shapes):
    import ctypes as ct
    ref = runpy.run_path(str(ROOT/"checkPinned.py"))
    with tempfile.TemporaryDirectory(prefix="strip38_") as temp:
        lib = ct.CDLL(str(ref["compile_in"](Path(temp))))
        try:
            I,U = ct.c_int,ct.c_uint64
            lib.cover.argtypes = [I,I,ct.POINTER(I),U,I,I,ct.POINTER(U)]
            lib.cover.restype = I
            ref["examples"](lib)
            for mode in (0,1):
                calls = totals = groups = 0
                for (sides,band),budget in sorted(shapes.items()):
                    for end in ([75]*31+[71]*34,[71]*34+[75]*31):
                        cap = [36]+[73]*20+list(band)+end
                        ok,(nodes,branches) = ref["evaluate"](lib,102,33,cap,sides,budget,mode)
                        assert not ok
                        calls += 1
                        totals += nodes
                        groups += branches
                assert calls == 232
                print(("Event","Wave")[mode],calls,"rejected,",totals,"visits,",groups,"group calls.")
        finally:
            if os.name == "nt":
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay",action="store_true")
    args = parser.parse_args()
    shapes = capacities(audit())
    post15()
    if args.replay:
        replay(shapes)
    print("Only the case of two changing four-square walls is addressed.")
