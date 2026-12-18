"""Verify the four one-root transcripts produced with --generic.

Read only. There is no compiler dependency for transcript verification.
Use --directory DIR to check freshly redirected standard output using
the four filenames in records/. Use UTF-8 when redirecting commands.
"""
from pathlib import Path
from argparse import ArgumentParser
from hashlib import sha256
from struct import pack
import json

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parent
CASES = (("17",156766961664,1), ("21A",22017998848,2),
         ("23",3800039424,6), ("29A",378493992960,1))


def digest(n):
    return sha256(pack("<Q",n)).hexdigest()


def guaranteed(starts):
    # Form column sets from a direct scan of the occupied and empty cells.
    budget = 0
    result = {}
    for x in range(138):
        seen = [s for s,t in enumerate(starts,2) if t <= x < t+s]
        assert sum(seen) <= 138
        budget += 138-sum(seen)
        margin = (13 if x < 69 else 26)-budget
        assert margin >= 0
        forced = tuple(s for s in seen if s*(x+1-starts[s-2]) > margin)
        if sum(forced) == 138:
            result.setdefault(forced,x)
    assert budget == 26
    return result


def impossible(cols):
    # For each full column compute every allowed height for each member.
    # Remove heights that have no possible upper or lower neighbour.
    possible = {}
    for row in cols:
        for s in row:
            subset = {0}
            for t in row:
                if s != t:
                    subset |= {v+t for v in subset}
            possible.setdefault(s, set(range(139-s))).intersection_update(subset)
    # Reflect the vertical axis if necessary, placing the centre of side
    # 14 in the lower half. Only full columns, no half-area bound, are
    # used from here on. The rule also works if this side is absent.
    if 14 in possible:
        possible[14].intersection_update(range(63))
    while all(possible.values()):
        before = sum(map(len,possible.values()))
        for row in cols:
            for s in row:
                ends = {h+t for t in row if t != s for h in possible[t]}
                starts = {h for t in row if t != s for h in possible[t]}
                possible[s].intersection_update(ends | {0})
                possible[s].intersection_update({h-s for h in starts | {138}})
        if sum(map(len,possible.values())) == before:
            return False
    return True


def controls():
    # Both coordinates of a feasible packing with side 6 omitted.
    file = ROOT/"example138.txt"
    data = [tuple(map(int,t.split())) for t in file.read_text(encoding="utf-8-sig").splitlines()]
    assert [s for s,x,y in data] == [s for s in range(1,39) if s != 6]
    for j in (1,2):
        cols = {tuple(p[0] for p in data if p[j] <= t < p[j]+p[0])
                for t in range(138)}
        full = {col for col in cols if sum(col) == 138}
        assert len(full) == (13,7)[j-1] and not impossible(full)
    print("Feasible controls retained on both axes.")


def check_case(key,mask,count,directory):
    src = json.loads((ROOT/f"survivors{key}.json").read_bytes())
    assert (src["k"],src["count"],src["ret"]) == (mask,count,0)
    ev = src["metrics"][0]
    a = (mask & -mask).bit_length()-1
    path = directory/f"generic-{key}.log"
    lines = iter(path.read_text(encoding="utf-8-sig").splitlines())
    assert next(lines) == "139 verified: 38 squares, 703 disjoint pairs, 302 units uncovered"
    assert next(lines) == f"minimum {a} masks 1 mask SHA256 {digest(mask)} blocks left 1"
    vectors = []
    for line in lines:
        if line == f"remaining blocks {a} 0":
            continue
        if line.startswith("finished "):
            assert line == f"finished {a} masks 1 events {ev} leaves {count} counts SHA256 {digest(ev)}"
            break
        parts = line.split()
        assert parts[:2] == ["projection",str(mask)] and len(parts) == 39
        v = list(map(int,parts[2:]))
        assert all(0 <= t <= 138-s for s,t in enumerate(v,2))
        assert sum(1 << s for s,t in enumerate(v,2) if t == 0) == mask
        cols = guaranteed(v)
        assert next(lines).split() == ["incompatible","full","columns",str(mask),*map(str,cols.values())]
        assert impossible(cols), (mask,v)
        vectors.append(v)
    else:
        raise AssertionError(f"Missing summary in {path}")
    assert list(lines) == [f"exhausted case {mask} masks 1 events {ev} leaves {count}"]
    assert len(set(map(tuple,vectors))) == len(vectors) == count
    assert sorted(vectors) == sorted(src["profiles"])
    print(mask,ev,count)
    return ev


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--directory",type=Path,default=ROOT/"records")
    args = p.parse_args()
    assert sha256((ROOT/"prove38.py").read_bytes()).hexdigest() == (
        "8d05d9499cb2bc4874cffbebbe59eae19e2ac5b00c0ace4ed0654f07dcbd37fd")
    controls()
    print("Root mask, events, terminal vectors")
    total = sum(check_case(*args0,args.directory) for args0 in CASES)
    assert total == 114527518759
    print("Matched 4 roots,",total,"events, 10 vectors. All ten contact tests fail as required.")


if __name__ == "__main__":
    main()
