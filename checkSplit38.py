"""Compare a first-event partition with the archived wall-root counts.

Run with no arguments for saved examples, or supply fresh JSON files.
The Python checks below do not call C++ or recompute the searches.
"""
from argparse import ArgumentParser
from csv import DictReader
from hashlib import sha256
from pathlib import Path
from struct import pack
import json
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
RECORDS = HERE/"records"
split = runpy.run_path(str(HERE/"splitSearch38.py"))
first = split["first"]


def large():
    raw = (RECORDS/"large38.tsv").read_bytes()
    assert sha256(raw).hexdigest() == "17259a1cece1b263e7f70352f73669f19bb28e17684b346a654d3a5eeed28d59"
    reader = DictReader(raw.decode("ascii").splitlines(),delimiter="\t")
    result = {}
    groups = {a:[] for a in range(14,39)}
    for row,(a,mask,sides) in zip(reader,first["initial"](),strict=True):
        assert int(row["minimum"]) == a and int(row["mask"]) == mask
        assert tuple(map(int,row["sides"].split(","))) == sides
        n = int(row["events"])
        assert mask not in result and 1 <= n <= 140942936665
        result[mask] = (sides,n)
        groups[a].append(n)
    layers = json.loads((RECORDS/"layers.json").read_bytes())
    for a,values in groups.items():
        rec = layers[str(a)]
        assert len(values) == rec["roots"] and sum(values) == rec["events"]
        assert sha256(b"".join(pack("<Q",n) for n in values)).hexdigest() == rec["counts_sha256"]
    assert len(result) == 3937 and sum(n for _,n in result.values()) == 5254466484425
    assert max(result,key=lambda k:result[k][1]) == 241591910400
    print("Verified 3,937 wall roots against all 25 layer digests.")
    return result


def known():
    vs = {}
    for key in ("17","21A","23","29A"):
        obj = json.loads((HERE/("survivors"+key+".json")).read_bytes())
        assert obj["k"] not in vs
        vs[obj["k"]] = sorted(tuple(v) for v in obj["profiles"])
    assert sum(map(len,vs.values())) == 10
    return vs


def inspect(data,roots,reference):
    root = data["root"]
    A,n = roots[root]
    total,outputs = split["combine"](A,root,data)
    assert total == n and outputs == reference.get(root,[])
    return root,total,len(outputs)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("files",type=Path,nargs="*")
    args = ap.parse_args()
    roots,reference = large(),known()
    expected = {}
    for f in sorted(RECORDS.glob("split-*.json")):
        data = json.loads(f.read_bytes())
        key = data["root"]
        assert f.name == "split-"+str(key)+".json"
        assert key not in expected
        expected[key] = data
    digest = sha256()
    for k in sorted(expected):
        digest.update((RECORDS/f"split-{k}.json").read_bytes())
    assert digest.hexdigest()=="6709fb889991a6dac518ee9c7e1ff307c859534b3316a078b4730905f394cdb8","changed reference partitions"
    if not args.files:
        assert set(expected) == {156766961664,22017998848,3800039424,378493992960,241591910400}
        for row in expected.values():
            assert row["compiler"] == "clang version 22.1.4" and row["flags"] == split["OPTIONS"]
    seen = set()
    events = vectors = calls = 0
    for f in args.files or sorted(RECORDS.glob("split-*.json")):
        data = json.loads(f.read_bytes())
        root,n,m = inspect(data,roots,reference)
        if root in expected:
            assert data["rows"] == expected[root]["rows"],"branch counters or vectors disagree"
        assert root not in seen
        seen.add(root)
        calls += len(data["rows"])
        events += n
        vectors += m
        print(root,len(data["rows"]),"first groups,",n,"events,",m,"vectors")
    print("Matched",len(seen),"roots,",calls,"first groups,",events,"events,",vectors,"vectors.")
    print("This is a comparison with saved results. The complete search is separate.")


if __name__ == "__main__":
    main()
