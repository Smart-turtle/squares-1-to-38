"""Check one- and two-level split lists without exploring any deeper.

Run with 64-bit little-endian Python 3.10+ and assertions enabled. This
compares two ways of generating work for splitSearch38.py. Use --compile
to compare every prefix with the C++ recursion stopped at level three.
Neither mode reproduces the costs of the deep subtrees.
"""
from argparse import ArgumentParser
from collections import Counter
from contextlib import nullcontext
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from struct import pack
import json
import runpy


if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
split = runpy.run_path(str(HERE/"splitSearch38.py"))
first = split["first"]
ALL = set(range(2,39))


@lru_cache(None)
def possible(space,delay,budget):
    # Entries are distinct subsets summing to at most the available height.
    # Each s is added to an existing set of strictly larger numbers.
    assert space >= 0 and 1 <= delay <= 38 and 0 <= budget <= 13
    dp = [[] for _ in range(space+1)]
    dp[0].append((0,delay))
    for s in range(min(space,38),1,-1):
        for high in range(space,s-1,-1):
            dp[high].extend((mask | (1<<s),min(s,wait)) for mask,wait in dp[high-s])
    return tuple(mask for height,row in enumerate(dp) for mask,wait in row
                 if (space-height)*wait <= budget)


def pieces(mask):
    return {s for s in ALL if mask & (1<<s)}


class Probe:
    """Stop at level three, both with and without a forced prefix."""

    def __init__(self):
        api = runpy.run_path(str(HERE/"checkSecond38.py"))
        self.api = api
        record = api["RECORD"]
        assert record.count("np!=1")==1
        record = record.replace("np!=1","(np!=1 && np!=3)")
        build = api["first"]["build"]
        build.__globals__["OBSERVE"] = record
        self.context = api["first"]["instrument"]()
        I,U,L,c = (api[k] for k in ("I","U","L","c"))
        self.buf = (I*(4*api["MAX_ROWS"]))()
        self.row = (I*4)()
        self.words = c.cast(self.row,c.POINTER(U))
        self.path = (U*3)()
        self.count = I()
        self.args = (self.row,1,c.byref(self.count),self.path,3,1<<58,
                     1022,138,138,api["FULL"],13,(L*10)(),(I*64)())
        self.visits = 0
        self.calls = 0

    def __enter__(self):
        self.lib = self.context.__enter__()
        self.call = self.lib.exhaust
        return self

    def __exit__(self,*info):
        return self.context.__exit__(*info)

    def normal(self,root):
        rows,n,metrics = self.api["obtained"](self.lib,self.buf,root)
        self.visits += n
        self.path[0] = root
        return rows,metrics[0]

    def prefix(self,b,group,base):
        self.path[1] = b
        self.path[2] = group
        self.count.value = -1
        self.calls += 1
        rc = self.call(*self.args)
        assert rc==0 and self.count.value in (0,1) and self.args[-2][0]==base
        if self.count.value:
            assert self.words[0]==b and self.words[1]==group
            return True
        return False


def compare(A,root,ref,counts,digest,probe):
    a = min(A)
    # Does some corner permit a sum of 138 using unused larger jobs?
    sums = {0}
    for s in range(a+1,39):
        if s not in A:
            sums |= {x+s for x in sums if x+s<=138}
    corners = {c for c in A if c>a and 138-c in sums}
    assert tuple(sorted(corners))==first["corners"](A)
    groups = split["branches"](A)
    if probe:
        seen,events_paid = probe.normal(root)
        charged = 1
    if not corners:
        if probe:
            assert not seen and events_paid==1
        assert not groups and ref is None
        counts["no corner"] += 1
        return
    expected = sorted(b for b in possible(a,A[1]-a,13) if not (b & root))
    assert groups == expected and expected and all(expected)
    if ref is not None:
        assert [row[0] for row in ref["rows"]] == expected
    counts["B"] += len(expected)
    for index,b in enumerate(expected):
        B = pieces(b)
        available = ALL.difference(A,B)
        events = [(s,s) for s in A if s!=a]+[(a+s,s) for s in B]
        dates = sorted({end for end,_ in events})
        u,v = dates[:2]
        q = a - sum(B)
        # No gap before a. The only early rejection before charging u is
        # whether an unused movable side could fit in the interval [a,u).
        rejected = min(available) <= min(q,u-a)
        base = 1 if rejected else 2
        if probe:
            assert not probe.prefix(b,root,base)
            charged += base-1
        outputs = []
        if ref is not None:
            _,cost,outputs = ref["rows"][index]
            assert (cost==0)==rejected
            if rejected:
                assert outputs==[]
        digest.update(pack("<QQQ",root,b,base))
        if rejected:
            if probe:
                assert b not in seen
            counts["early fit"] += 1
            continue
        space = q + sum(s for t,s in events if t==u)
        budget = 13 - (u-a)*q
        expect = sorted(c for c in possible(space,v-u,budget) if not c & (root|b))
        actual = sorted(split["second_groups"](A,b))
        assert actual==expect, (A,B)
        digest.update(pack("<Q",len(actual)))
        for c in actual:
            digest.update(pack("<Q",c))
        counts["probes reaching u"] += 1
        counts["C"] += len(actual)
        counts["empty C"] += 0 in actual
        counts["double end"] += (sum(t==u for t,s in events)==2)*len(actual)
        if not actual:
            counts["no C"] += 1
            if ref is not None:
                assert cost==1 and not outputs
        if probe:
            forced = {c for c in actual if probe.prefix(b,c,base)}
            ordinary = seen.pop(b,set())
            assert forced==ordinary, (A,B,len(forced),len(ordinary),sorted(forced^ordinary)[:4])
        for vec in outputs:
            chosen = sum(1<<s for s,z in enumerate(vec,2) if z==u)
            assert chosen in actual
            counts["saved vectors"] += 1
    if probe:
        assert not seen and events_paid==charged


def audit(probe):
    refs = {}
    for f in sorted((HERE/"records").glob("split-*.json")):
        item = json.loads(f.read_bytes())
        assert item["root"] not in refs
        refs[item["root"]] = item
    roots = first["initial"]()
    assert len(roots)==3937
    total = Counter()
    digest = sha256()
    print("Minimum, roots, B, reaching u, C, empty C, double end",flush=True)
    for a in range(14,34):
        cnt = Counter()
        for m,root,A in roots:
            if a!=m:
                continue
            ref = refs.pop(root,None)
            cnt["roots"] += 1
            compare(A,root,ref,cnt,digest,probe)
        total.update(cnt)
        print(a,cnt["roots"],cnt["B"],cnt["probes reaching u"],cnt["C"],
              cnt["empty C"],cnt["double end"],flush=True)
    assert not refs
    print(dict(sorted(total.items())))
    print("Split groups SHA-256",digest.hexdigest())
    assert total["B"]==313097 and total["early fit"]==51621
    assert total["probes reaching u"]+total["early fit"]==total["B"]
    assert total["no corner"]==8 and total["saved vectors"]==10
    assert total["C"]==18396826
    assert digest.hexdigest()=="32c88b564e54e92d734c0339d3de2de5b92e8b45637e430e4553289823d50d06"
    if probe:
        assert probe.visits==11800765
        assert probe.calls==total["B"]+total["C"]
        print("C++ calls with prefixes",probe.calls)
        print("Matched every ordinary second choice",probe.visits)
    print("Compared both split generators. No deep branch was recomputed.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--compile",action="store_true")
    args = parser.parse_args()
    with Probe() if args.compile else nullcontext() as probe:
        audit(probe)


if __name__ == "__main__":
    main()
