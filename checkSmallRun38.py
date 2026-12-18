"""Check the generic small-minimum run. Standard library, little endian.

By default compare the checked-in transcript with a separate construction
of the mask lists and with the archived layer digests. Supply output
directories to read raw counters, in addition to the transcript.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
RECORDS = HERE/"records"
raw = runpy.run_path(str(HERE/"checkResults.py"))
small = runpy.run_path(str(HERE/"checkSmall38.py"))
FIRST = "139 verified: 38 squares, 703 disjoint pairs, 302 units uncovered"
LAST = "exhausted minima 2 through 13 masks 9696658 events 307176072811 leaves 0"
SIZES = (2048,1024,512,256,128,96,32,16,8,4,2,1)


def check_meta(path,native):
    meta = json.loads((path/"run.json").read_bytes())
    assert meta["lo"] == 2 and meta["hi"] == 13 and meta["case"] is None
    assert meta["engine"] == "raw" and meta["program"] == raw["DIGEST"]
    assert ("-march=native" in meta["flags"]) == native
    assert "-O3" in meta["flags"]


def messages(path):
    lines = path.read_text(encoding="utf-8-sig").splitlines()
    assert lines[0] == FIRST and lines[-1] == LAST
    pairs = {}
    i = 1
    for a,step in enumerate(SIZES,2):
        m = re.fullmatch(r"minimum (\d+) masks (\d+) mask SHA256 ([0-9a-f]{64}) blocks left (\d+)",lines[i])
        assert m and int(m[1]) == a
        n,digest,left = int(m[2]),m[3],int(m[4])
        assert left == (n+step-1)//step
        i += 1
        while lines[i].startswith("remaining blocks "):
            u = re.fullmatch(r"remaining blocks (\d+) (\d+)",lines[i])
            assert u and int(u[1]) == a and 0 <= int(u[2]) <= left
            left = int(u[2])
            i += 1
        r = re.fullmatch(r"finished (\d+) masks (\d+) events (\d+) leaves 0 counts SHA256 ([0-9a-f]{64})",lines[i])
        assert r and int(r[1]) == a and int(r[2]) == n
        i += 1
        pairs[a] = n,digest,int(r[3]),r[4]
    assert i == len(lines)-1
    return pairs


def counters(path,a,n,events,digest):
    counts,outputs = raw["read_layer"](path/(str(a)+".raw"),a,n)
    assert not outputs and len(counts) == n
    assert sum(counts) == events and sha256(counts).hexdigest() == digest
    return counts


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--log",type=Path,default=RECORDS/"generic-small.log")
    ap.add_argument("--generic",type=Path,help="a --generic run, minima 2 through 13")
    ap.add_argument("--original",type=Path,help="the archived whole/a02-13 directory")
    args = ap.parse_args()
    if args.generic:
        check_meta(args.generic,False)
    if args.original:
        check_meta(args.original,True)
    expected = json.loads((RECORDS/"layers.json").read_bytes())
    log = messages(args.log)
    roots = events = blocks = 0
    for a,masks,gaps in small["roots"]():
        n,mask_digest,count,digest = log.pop(a)
        assert len(masks) == n and sha256(masks).hexdigest() == mask_digest
        assert all(0 <= g*a <= 13 for g in gaps)
        assert expected[str(a)] == dict(roots=n,events=count,vectors=0,counts_sha256=digest)
        if args.generic:
            fresh = counters(args.generic,a,n,count,digest)
        if args.original:
            old = counters(args.original,a,n,count,digest)
            if args.generic:
                assert fresh == old
        roots += n
        events += count
        step = SIZES[a-2]
        blocks += (n+step-1)//step
        print(a,n,count,mask_digest,digest)
    assert not log and (roots,events,blocks) == (9696658,307176072811,26678)
    print("Compared the twelve mask lists and counter digests with the transcript.")
    print(roots,"roots,",events,"events,",blocks,"blocks, no vectors.")
    if args.generic and args.original:
        print("All individual counters agree in the two binary runs.")
    elif args.generic or args.original:
        print("Verified the binary records of one run.")
    else:
        print("Transcript check only. No binary files read.")


if __name__ == "__main__":
    main()
