"""Direct checks for the local scheduling lemmas in Delay38.lean.

Only Python's standard library is needed. This file does not run Lean,
prove global coverage or repeat the full projection search.
"""
from collections import Counter
from itertools import accumulate, combinations, product
from pathlib import Path
import hashlib
import json
import re

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
grid = (here/"Delay38.lean").is_file()
lean = here if grid else here/"lean"
record = here if grid else here/"records"
root = here.parent if grid else here


def verify_log():
    f = lean/"Delay38.lean"
    log = record/"Delay38.log"
    d = json.loads((record/"Delay38.check.json").read_bytes())
    assert d["source"] == hashlib.sha256(f.read_bytes()).hexdigest()
    assert d["output"] == hashlib.sha256(log.read_bytes()).hexdigest()
    assert d["source_files"] == 1 and d["exit_code"] == 0 and d["isolated"]
    assert "--trust=0" in d["options"] and "version 4.33.1" in d["lean"]
    src = f.read_text(encoding="utf8")
    assert all(s.startswith("import Mathlib.") for s in src.splitlines() if s.startswith("import "))
    names = re.findall(r"^#print axioms (\S+)", src, re.M)
    reports = log.read_text(encoding="utf8").splitlines()
    assert len(reports) == len(names) == len(set(names)) == d["theorems"]
    for name, line in zip(names, reports):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        assert line.startswith(prefix) and line.endswith("]")
        assert set(line[len(prefix):-1].split(", ")) <= {"propext","Quot.sound","Classical.choice"}
    assert {"Local38.iffLocal","Delay38.ledger","Delay38.transfer","Delay38.atHalf",
            "Delay38.firstEnd","Delay38.structureOf","Border38.criterion","Border38.costOfChange"} <= set(names)
    print("Saved source and Lean axiom reports match", len(names))


def gaps(cap, x):
    g = list(cap)
    for s, t in x.items():
        assert 0 <= t <= len(g)-s
        for j in range(t, t+s):
            g[j] -= s
    return g


def movable(cap, x, g):
    """Test all starts directly, independently of the local test."""
    assert min(g) >= 0
    area = sum(g)
    loose = set()
    for s, t in x.items():
        moves = [v for v in range(t) if min(g[v:min(t, v+s)]) >= s]
        short = (t > 0 and g[t-1] >= s) or (
            s*s <= area and any(min(g[v:v+s]) >= s for v in range(t-s+1)))
        assert bool(moves) == short
        if moves:
            loose.add(s)
            if 2*s > area and s >= 2:
                assert moves == [t-1]
    return loose


def compare(cap, z, x, g, h, ctr):
    """Two feasible schedules z <= x with the same fixed capacity array."""
    w = len(cap)
    assert z.keys() == x.keys() and all(z[s] <= x[s] for s in z)
    assert min(g) >= 0 and min(h) >= 0
    total = sum(g)
    assert sum(h) == total and sum(g[:w//2]) <= sum(h[:w//2]) <= total//2
    large = total//2 + 1
    dz = list(accumulate(g, initial=0))
    dx = list(accumulate(h, initial=0))
    change = [s for s in z if z[s] < x[s]]
    big = [s for s in change if s >= large]
    for k in range(w+1):
        loss = sum(s*(min(s,max(k-z[s],0))-min(s,max(k-x[s],0))) for s in change)
        assert 0 <= loss == dx[k] - dz[k]
    for s in big:
        assert w//2 <= z[s] and z[s]+s < w and x[s] == z[s]+1
        assert dz[z[s]+s] + s <= total
    for s, t in combinations(big, 2):
        assert z[s]+s <= z[t] or z[t]+t <= z[s]
    assert sum(big) <= w-w//2-1
    # In a rigid schedule every changed, blocked job needs an earlier finish.
    for t in change:
        if not any(min(h[v:min(v+t, x[t])]) >= t for v in range(x[t])):
            assert any(z[s]+s < min(z[t]+t, x[t]) for s in change)
    ctr["pairs"] += 1
    ctr["large shifts"] += len(big)
    ctr["strict"] += int(bool(change))


def closure(z):
    """Explore the closure under valid single-job right moves."""
    ordered = sorted(z)
    seen = set()
    pending = [tuple(z[s] for s in ordered)]
    while pending:
        v = pending.pop()
        if v in seen:
            continue
        seen.add(v)
        x = dict(zip(ordered, v))
        g = gaps([138]*138, x)
        assert min(g) >= 0 and sum(g[:69]) <= 13
        yield v, g
        for i, s in enumerate(ordered):
            for u in range(x[s]+1,139-s):
                if min(g[max(u,x[s]+s):u+s]) < s:
                    continue
                loss = s*(min(s, max(0,69-x[s])) - min(s,max(0,69-u)))
                if sum(g[:69])+loss <= 13:
                    pending.append(v[:i]+(u,)+v[i+1:])


def ten():
    ctr = Counter()
    all_v, fixed, tight = set(), set(), set()
    cap = [138]*138
    for file in ("17","21A","23","29A"):
        data = json.loads((root/f"survivors{file}.json").read_bytes())
        assert len(data["profiles"]) == data["count"] and data["ret"] == 0
        for v in data["profiles"]:
            z = dict(enumerate(v, 2))
            assert len(z) == 37
            tight.add(tuple(v))
            a = min(s for s in z if not z[s])
            g = gaps(cap, z)
            assert sum(g) == 26 and sum(g[:69])+a >= 26 and not movable(cap,z,g)
            def chains(k):
                if k == 138:
                    return 1
                return sum(chains(k+s) for s in z if s > a and z[s] == k)
            n = chains(0)
            assert n > 0
            ctr["chains"] += n
            cnt = 0
            for u, h in closure(z):
                cnt += 1
                all_v.add(u)
                x = dict(enumerate(u, 2))
                if set(u) <= {0} | {x[s]+s for s in x}:
                    fixed.add(u)
                compare(cap,z,x,g,h,ctr)
                loose = movable(cap,x,h)
                assert (not loose) == (u == tuple(v))
                assert all(s <= 9 for s in loose)
            print("Root",data["k"],"a",a,"D(69)",sum(g[:69]),"chains",n,"restorations",cnt)
    assert len(tight) == 10 and len(all_v) == 77 and len(fixed) == 34
    assert ctr["chains"] == 23 and ctr["pairs"] == 95 and ctr["large shifts"] == 0
    print("Ten rows, 23 bottom chains, 95 pairs, 77 different restorations, 34 with the endpoint property.")


def boundary():
    # Enumerate both full walls as sets, before deciding any order.
    def fill(t, s, prefix):
        if t == 0:
            yield frozenset(prefix)
        elif s <= 38 and (s+38)*(39-s)//2 >= t:
            for i in range(s,min(38,t)+1):
                yield from fill(t-i,i+1,prefix+[i])
    groups = list(fill(138,14,[]))
    assert len(set(groups)) == len(groups)
    h = Counter()
    l = Counter()
    for a in range(14,39):
        left = [v for v in groups if min(v) == a]
        bottom = [v for v in groups if min(v) > a]
        for u in left:
            for v in bottom:
                common = u & v
                if len(common) != 1:
                    continue
                b = next(iter(common))
                assert sum(u | v) + b == 276
                assert a <= 30 and a != 26 and a < b
                h[a] += 1
                if min(v) <= 26:
                    assert len(u) >= 5 and len(v) >= 5 and a <= 23
                    l[a] += 1
    assert max(h) == 30 and max(l) == 23
    print("Full initial sets with minimum at least 14",len(groups))
    print("Ordered pairs of wall sets with one common side",sum(h.values()))
    print("Pairs with a bottom member of side at most 26",sum(l.values()))
    print("Largest initial minimum",max(h),"or",max(l),"with that member")


def small():
    ctr = Counter()
    # For the analogous budget G, require at most floor(G/2) in the first
    # floor(w/2) columns. Include side 1 and both even and odd G.
    for w in range(4,11):
        for n in range(2,6):
            for sides in combinations(range(1,w+1),n):
                area = sum(s*s for s in sides)
                h = (area+w-1)//w
                rem = w*h-area
                if h < max(sides) or rem < 2 or rem//2+1 > max(sides):
                    continue
                cap = [h]*w
                valid = []
                for v in product(*(range(w-s+1) for s in sides)):
                    x = dict(zip(sides,v))
                    g = gaps(cap,x)
                    if min(g) < 0 or sum(g[:w//2]) > rem//2:
                        continue
                    movable(cap,x,g)
                    valid.append((x,g))
                ctr["boards"] += int(bool(valid))
                ctr["schedules"] += len(valid)
                for (z,g),(x,hg) in product(valid,repeat=2):
                    if all(z[s] <= x[s] for s in sides):
                        compare(cap,z,x,g,hg,ctr)
    assert ctr["boards"] == 105 and ctr["schedules"] == 601
    assert ctr["strict"] == 1878 and ctr["large shifts"] == 10
    print("Small boards",dict(sorted(ctr.items())))


def controls():
    # Positive controls for the inequalities alone with a variable residual
    # capacity. These are not schedules for the 37-square inventory.
    examples = [
        ((32,38,15,16,18,19),{}, {15:1,16:1,18:1,19:1}, {69:15,84:1,100:2,118:1,137:7}),
        ((32,38,15,24,29),{3:85}, {15:1,3:3}, {69:15,82:3,83:3,137:5}),
    ]
    for chain, others, advances, free in examples:
        x = {s:t for s,t in zip(chain,accumulate(chain, initial=0))}
        assert sum(chain) == 138 and len(x) == len(chain)
        x.update({14:0, **others})
        z = {s:t-advances.get(s,0) for s,t in x.items()}
        h = [free.get(k,0) for k in range(138)]
        cap = [u-v for u,v in zip(h,gaps([0]*138,x))]
        assert min(cap) >= 0 and max(cap) <= 138 and sum(h) == 26
        assert gaps(cap,x) == h
        g = gaps(cap,z)
        assert movable(cap,x,h) == {15} and not movable(cap,z,g)
        compare(cap,z,x,g,h,Counter())
        assert sum(h[:69]) == sum(g[:69]) and min(x[s] for s in advances) == 70
        end = z[15]+15
        for t in set(advances)-{15}:
            assert min(z[t]+t,x[t]) > end
            assert z[t] >= 82 and t*max(end-z[t],0)+15+sum(g[:end]) <= 26
    print("Variable-capacity controls attain four large shifts and a second start at 82.")


if __name__ == "__main__":
    verify_log()
    ten()
    small()
    boundary()
    controls()
    print("Only local tests and the given rows were checked. No global coverage claim.")
