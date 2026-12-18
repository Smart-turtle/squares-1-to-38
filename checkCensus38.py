"""Audit the reduced set of roots of Census38.lean with standard Python.

The optional argument selects a full-search output directory, as used by
checkResults.py. This script never uses a compiler or reruns the full search.
"""
from array import array
from collections import defaultdict, Counter
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
import runpy
import sys

if not __debug__ or sys.byteorder != "little" or array("Q").itemsize != 8:
    raise RuntimeError("Use little-endian Python with 64-bit Q and assertions")

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT/"lean"/"Census38.lean"
DATA = ROOT/"records"
RAW = runpy.run_path(str(ROOT/"checkResults.py"))


def lean_records():
    info = json.loads((DATA/"Census38.check.json").read_bytes())
    log = (DATA/"Census38.log").read_bytes()
    assert sha256(SOURCE.read_bytes()).hexdigest() == info["source"]
    assert sha256(log).hexdigest() == info["output"]
    assert info["exit_code"] == 0 and info["isolated"] and info["source_files"] == 1
    assert not info["local_dependencies"] and "--trust=0" in info["options"]
    assert info["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert "version 4.33.1" in info["lean"]
    lines = log.decode("utf-8").splitlines()
    assert len(lines) == info["theorems"] == info["distinct"] == 615
    src = SOURCE.read_text(encoding="utf-8")
    assert len(re.findall(r"(?m)^#print axioms ",src)) == 615
    names = set()
    assert info["source"] == "eea9a347510789656b391e3ad88431c0ea26219965b352de0e7d81633369333e"
    for line in lines:
        assert "depends on axioms: " in line or "does not depend on any axioms" in line
        if "depends on axioms: " in line:
            assert set(line.split("depends on axioms: [")[1].strip("]").split(", ")) <= {
                "propext","Classical.choice","Quot.sound"}
        name = line.split("'")[1]
        assert name not in names
        names.add(name)
    assert {"GridIndex.distinctCount","ReducedMenu.count","TerminalCount.valid",
            "Fresh38.trimmed","Fresh38.remaining","Fresh38.newProjection",
            "Fresh38.atLeastEleven","Fresh38.minimum","Fresh38.records"} <= names
    print("Verified saved Lean digests and",len(names),"axiom reports.")
    # Recreate the exact module text from the single input, including the
    # import lines on the 43 independently checked batches and final module.
    tool = runpy.run_path(str(ROOT/"buildCensus38.py"))
    info2 = json.loads((DATA/"split38.json").read_bytes())
    core,parts,tail = tool["split"](src)
    bodies = [(tool["CORE"],core),*parts.items(),(tool["FINAL"],tail)]
    assert info2["lean"] == info["lean"] and info2["source"] == info["source"]
    assert info2["options"] == ["--trust=0","-j1","-DElab.async=false","-M7600"]
    assert info2["output"] == sha256(log).hexdigest()
    assert len(info2["modules"]) == len(bodies) == 45
    for item,(name,body) in zip(info2["modules"],bodies,strict=True):
        assert item["name"] == name and item["exit_code"] == 0
        assert item["source"] == sha256(body.encode("utf-8")).hexdigest()
    print("Reconstructed all 45 module sources. Both logs have the same digest.")
    return src


def feasible(length,head,gap):
    # The initial squares with sizes above length cannot finish in the
    # window, so their identities are deliberately ignored. Recompute the
    # possible earlier exchanges with sets of integers, without bit tricks.
    initial = {s for s in range(2,length+1) if head >> s & 1}
    release = [i if i in initial else 0 for i in range(length+1)]
    def walk(x,free,budget,used,first):
        while x <= length and release[x] == 0:
            budget -= free
            if budget < 0:
                return False
            x += 1
        if x > length:
            return True
        space = free+release[x]
        ban = set(used)
        if first:
            possible = set(range(gap+1))
            for t in initial:
                if t <= x:
                    possible |= {u+t for u in possible}
            ban.update(s for s in possible if s <= 13)

        def choose(small,room,group):
            if room <= budget and walk(x+1,room,budget-room,used|group,first and not group):
                return True
            for s in range(small,room+1):
                if s not in ban:
                    if x+s <= length:
                        release[x+s] += s
                    success = choose(s+1,room-s,group|{s})
                    if x+s <= length:
                        release[x+s] -= s
                    if success:
                        return True
            return False
        return choose(max(2,free+1),space,set())
    return walk(1,gap,13-gap,initial,True)


def table(src):
    blocks = re.findall(r"(?m)^def input(\d+) : List Entry := \[(.*)\]$",src)
    assert [int(i) for i,_ in blocks] == list(range(1101))
    marks = bytearray(1 << 20)
    freq = Counter()
    prior = 0
    for _,row in blocks:
        pairs = re.findall(r"\((\d+),\s*(\d+)\)",row)
        assert pairs and row.replace(" ","") == ",".join(f"({l},{r})" for l,r in pairs)
        for l,r in pairs:
            length,code = int(l),int(r)
            head,gap = divmod(code,2)
            assert 8 <= length <= 18 and 0 < head < 2**(length+1) and not head & 3
            used = {i for i in range(2,length+1) if head >> i & 1}
            assert sum(used)+gap <= 138 and min(used) <= 13
            assert 2 not in used or (gap==0 and used & set(range(3,9)))
            # The source orders these blocks by reversed bits. A separate
            # bitmap test below checks disjointness in the original order.
            rev = sum(((head >> i) & 1) << (38-i) for i in range(length+1))
            lo = (gap << 39) + rev
            assert prior <= lo
            prior = lo + (1 << (38-length))
            assert not feasible(length,head,gap), (length,head,gap)
            freq[length] += 1
            # Extend the known bits to side 18. Members above 18 may vary.
            for w in range(code,len(marks),1 << (length+2)):
                assert not marks[w]
                marks[w] = 1
    assert sum(freq.values()) == 15019 and sum(marks) == 146001
    # A bit pattern may lack any completion to the required first column.
    # Count completions using the independent subset sums of sides 19..38.
    ways = Counter({0:1})
    for s in range(19,39):
        ways += Counter({v+s:n for v,n in ways.items() if v+s <= 138})
    live = removed = 0
    for w,flag in enumerate(marks):
        if flag:
            used = sum(i for i in range(2,19) if w >> (i+1) & 1)
            n = ways[138-(w & 1)-used]
            live += bool(n)
            removed += n
    assert live == 133128 and removed == 1644079
    print("Recomputed",sum(freq.values()),"short exclusions covering",sum(marks),"extended codes.")
    print("Codes with a completion",live,"excluded roots",removed)
    return marks


def halves(start,stop):
    # Increasing numerical masks for this half. All sums are ordinary
    # integers. Skip those already too large regardless of the other half.
    sums = [0]
    for s in range(start,stop):
        sums += [v+s for v in sums]
    return [(k << start,v) for k,v in enumerate(sums) if v <= 138]


def layers(marks):
    low = defaultdict(list)
    for mask,weight in halves(2,20):
        if mask:
            a = (mask & -mask).bit_length()-1
            low[a,weight].append(mask)
    upper = halves(20,39)
    for a in range(2,39):
        full,kept = array("Q"),array("Q")
        positions = array("I")
        trimmed = 0
        if a >= 20:
            for mask,w in upper:
                if mask & -mask == 1 << a and w == 138:
                    if a <= 30:
                        positions.append(len(full))
                        kept.append(mask)
                        trimmed += 1
                    full.append(mask)
        else:
            # Cache the sorted low halves for each possible high sum.
            work = {}
            for hi,w in upper:
                if w not in work:
                    pairs = []
                    for g in range(13//a+1):
                        for lo in low[a,138-w-g]:
                            ok = (g <= 1 and (a != 2 or (g == 0 and lo & 504 != 0)))
                            passed = ok and not marks[((lo & ((1<<19)-1)) << 1) | g]
                            pairs.append((lo,ok,passed))
                    work[w] = sorted(pairs)
                for lo,ok,passed in work[w]:
                    if ok:
                        trimmed += 1
                    if passed:
                        positions.append(len(full))
                        kept.append(hi | lo)
                    full.append(hi | lo)
        assert all(full[i] < full[i+1] for i in range(len(full)-1))
        assert len(full) == RAW["count"](a,38,138-a)
        yield a,full,trimmed,kept,positions

def archived(folder):
    if not folder:
        return {}
    files = [folder/"run.json"] if (folder/"run.json").exists() else sorted(folder.glob("*/run.json"))
    paths = {}
    for meta in files:
        conf = RAW["data"](meta)
        assert conf["program"] == RAW["DIGEST"] and conf["engine"] == "raw"
        assert conf["case"] is None and 2 <= conf["lo"] <= conf["hi"] <= 38
        for a in range(conf["lo"],conf["hi"]+1):
            assert a not in paths
            paths[a] = meta.parent/(str(a)+".raw")
    assert set(paths) == set(range(2,39))
    return paths


def summary(src,folder):
    assert sha256((ROOT/"prove38.py").read_bytes()).hexdigest() == RAW["DIGEST"]
    paths = archived(folder)
    layers_ref = RAW["data"](DATA/"layers.json")
    vectors = set()
    for name in ("17","21A","23","29A"):
        obj = RAW["data"](ROOT/("survivors"+name+".json"))
        for v in obj["profiles"]:
            assert sum(1<<s for s,t in enumerate(v,2) if t == 0) == obj["k"]
            for length in range(8,19):
                assert feasible(length,obj["k"] % (1 << (length+1)),0)
            vectors.add(tuple(v))
    assert len(vectors) == 10
    print("Ten terminal controls accepted through each of 11 cutoffs.")
    marks = table(src)
    totals = [0]*3
    event_count = original = leaves = 0
    ordered,raw = sha256(),sha256()
    records = []
    for a,full,trimmed,kept,positions in layers(marks):
        n = len(full)
        rec = layers_ref[str(a)]
        assert n == rec["roots"]
        got = {v for v in vectors if RAW["index"](v)[0] == a}
        assert len(got) == rec["vectors"]
        for v in got:
            rank = RAW["index"](v)[1]
            assert rank in positions
            assert full[rank] == sum(1<<s for s,t in enumerate(v,2) if t == 0)
        leaves += len(got)
        totals = [x+y for x,y in zip(totals,[n,trimmed,len(kept)])]
        ordered.update(kept)
        row = {"minimum":a, "roots":n, "initial":trimmed, "retained":len(kept),
               "vectors":len(got), "mask_sha256":sha256(kept).hexdigest()}
        if paths:
            counts,found = RAW["read_layer"](paths[a],a,n)
            assert got == found
            assert sha256(counts).hexdigest() == rec["counts_sha256"]
            assert sum(counts) == rec["events"]
            selected = array("Q",(counts[k] for k in positions))
            raw.update(selected)
            original += sum(counts)
            event_count += sum(selected)
            row.update(events=sum(selected),count_sha256=sha256(selected).hexdigest())
        records.append(row)
    assert totals == [9700595,3029548,1385469] and leaves == 10
    print("Full, trimmed and remaining root counts",*totals)
    assert ordered.hexdigest() == "df32a43ae6773d3f44727d27133e06550c81c4eb7096ed7baf71592cdbbed29a"
    print("Root SHA-256, ordered by minimum then mask",ordered.hexdigest())
    if paths:
        assert event_count == 5556385539856 and original == 5561642557236
        assert raw.hexdigest() == "47bccb976eb7e5471f9e70f9631f723c1956c3fdddcd09c1814994d721a42984"
        print("Retained events in the archived run",event_count,"out of",original)
        print("Retained counters SHA-256",raw.hexdigest())
    print("All ten vectors have retained roots. This does not certify completeness.")
    return records


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("folder",type=Path,nargs="?")
    args = ap.parse_args()
    records = summary(lean_records(),args.folder)
    reference = RAW["data"](DATA/"reduced38.json")
    assert len(records) == len(reference)
    for r,s in zip(records,reference):
        assert r == {k:s[k] for k in r}
        if args.folder:
            assert r == s
    print("Every checked layer matches the published reduced data.")


if __name__ == "__main__":
    main()
