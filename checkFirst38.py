"""Check the first branching event at every root with minimum at least 14.

The reference works with sets of side lengths. A temporary build records
the state on entry to next() at level 2, before exploring any deeper.
The published program is read only. Requires a C++20 compiler.
"""
from contextlib import contextmanager
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from struct import pack, unpack_from
from types import SimpleNamespace
import json
import runpy
import sys
import tempfile

if not __debug__ or sys.byteorder != "little":
    raise RuntimeError("Use little-endian Python with assertions enabled")
HERE = Path(__file__).resolve().parent
ORIGINAL = HERE/"prove38.py"
HASH = "8d05d9499cb2bc4874cffbebbe59eae19e2ac5b00c0ace4ed0654f07dcbd37fd"
assert sha256(ORIGINAL.read_bytes()).hexdigest() == HASH
pr = runpy.run_path(str(ORIGINAL))
c, I, U, L = (pr[k] for k in ("c","I","U","L"))
ALL = set(range(2,39))
FULL = sum(1 << s for s in ALL)
CAP = 1024
# Six 64-bit fields, then end[1..76] and the starts of placed jobs.
SIZE = 48+76+37
ENTRY = "template<bool rigid> int next(int t,Word dates,Word free,int g,int cash,Word edges,int level){"
OBSERVE = """
   if(level==2){
     if(!rigid || np!=1 || mode!=1022 || w!=138 || h!=138 || half!=69 ||
        total!=26 || back!=13 || stock!=le(38)-3 || must!=(stock&~le(t)) ||
        hits>=capacity || t<14 || t>38) return -80;
     unsigned char *b=reinterpret_cast<unsigned char*>(rows)+161*hits;
     Word fields[]={Word(t),dates,free,Word(g),Word(cash),edges};
     for(int k=0;k<6;k++) for(int j=0;j<8;j++) *b++=fields[k]>>(8*j);
     for(int j=1;j<=76;j++){
       if(end[j]<0 || end[j]>138)return -81;
       *b++=end[j];
     }
     for(int j=77;j<205;j++)if(end[j])return -82;
     for(int s=2;s<=38;s++){
       if(!(free&item(s)) && (z[s]<0 || z[s]>138))return -83;
       *b++=(free&item(s))?255:z[s];
     }
     ++hits;
     return 0;
   }
"""


@contextmanager
def instrument():
    with tempfile.TemporaryDirectory(prefix="branch38_") as folder:
        lib = build(Path(folder))
        try:
            yield lib
        finally:
            if sys.platform == "win32":
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)


def build(dest):
    fn = pr["build"]
    src = pr["cpp"]
    assert src.count(ENTRY) == 1 and SIZE == 161
    fn.__globals__["cpp"] = src.replace(ENTRY,ENTRY+OBSERVE)
    try:
        lib,_ = fn(dest,SimpleNamespace(compiler=None,generic=True))
    finally:
        fn.__globals__["cpp"] = src
    return lib


def bits(sides):
    return sum(1 << i for i in sides)


def initial():
    # Three largest sum to 111. Eight smallest here already sum to 140.
    return sorted((A[0],bits(A),A) for n in range(4,8)
                  for A in combinations(range(14,39),n) if sum(A) == 138)


def choices(a):
    # Sizes are distinct. At most seven fit when a <= 33.
    assert 14 <= a <= 33
    for k in range(8):
        if k*(k+3)//2 > a:
            break
        for B in combinations(range(2,a),k):
            if sum(B) <= a:
                yield B


def corners(A):
    # All subsets of the unused larger sides, with no bit-width cutoff.
    attainable = {0}
    for s in set(range(A[0]+1,39)).difference(A):
        attainable |= {x+s for x in attainable}
    return tuple(c for c in A[1:] if 138-c in attainable)


def dump(lib,root):
    n,metrics = I(),(L*10)()
    buf = (I*((CAP*SIZE+3)//4))()
    code = lib.exhaust(buf,CAP,c.byref(n),(U*1)(root),1,1<<58,
                       1022,138,138,bits(ALL),13,metrics,(I*64)())
    assert code == 0 and 0 <= n.value <= CAP and metrics[0] == 1
    data = bytes(buf)[:n.value*SIZE]
    result = {}
    for j in range(0,len(data),SIZE):
        free = unpack_from("<Q",data,j+16)[0]
        group = FULL ^ root ^ free
        assert group not in result, (root,group)
        result[group] = data[j:j+SIZE]
    return result


def state(A,B,C):
    a = A[0]
    dates = set()
    ends = [0]*77
    z = [255]*39
    for start,group in [(0,A),(a,B)]:
        for s in group:
            z[s] = start
            ends[start+s] += s
            if start+s > a:
                dates.add(start+s-a)
    free = ALL.difference(A,B)
    edge = bits(c-a for c in C)
    return (pack("<6Q",a,bits(dates),bits(free),a-sum(B),26,edge)
            + bytes(ends[1:])+bytes(z[2:]))


def main():
    roots = initial()
    assert len(roots) == 3937
    digest = sha256()
    table = {}
    counts = Counter()
    seen = set()
    with instrument() as lib:
        for a,root,A in roots:
            got = dump(lib,root)
            counts[a,"all"] += 1
            C = corners(A)
            if not C:
                assert a >= 31 and not got
                continue
            assert a <= 30
            counts[a,"kept"] += 1
            if a not in table:
                table[a] = sorted((bits(B),B) for B in choices(a))
            counts["peak"] = max(len(got),counts["peak"])
            assert got
            for group,B in table[a]:
                gap = a-sum(B)
                delay = min((A[1]-a,*B))
                if gap*delay > 13:
                    continue
                rec = state(A,B,C)
                assert got.pop(group,None) == rec, (A,B,C)
                digest.update(pack("<QQ",root,group)+rec)
                counts[a,"groups"] += 1
                counts["simultaneous"] += bool({a+s for s in B}.intersection(A))
                counts["tight"] += gap*delay == 13
                counts["several"] += len(C) > 1
                seen.add((root,group))
            assert not got, (A,list(got))
    print("minimum, roots, corner-feasible roots, first groups")
    for a in range(14,39):
        if counts[a,"all"]:
            print(a,counts[a,"all"],counts[a,"kept"],counts[a,"groups"])
    kept = sum(counts[a,"kept"] for a in range(14,39))
    total = sum(counts[a,"groups"] for a in range(14,39))
    assert kept == 3929 and total == len(seen) == 313097 and counts["peak"] == 666
    print("Matched",total,"distinct branches at",kept,"of",len(roots),"roots.")
    print("Maximum per root",counts["peak"])
    print("Simultaneous endings",counts["simultaneous"])
    print("Entire half-budget consumed by next ending",counts["tight"])
    print("Several possible bottom endpoints",counts["several"])
    assert counts["simultaneous"] == 167437 and counts["tight"] == 1297
    assert counts["several"] == 312319
    print("Branch records SHA-256",digest.hexdigest())
    assert digest.hexdigest() == "6201b032b8abb0e2aaa4f337e720c01806b763f69c5b689dd3a0f37ec4980794"
    n = 0
    for label in ("17","21A","23","29A"):
        data = json.loads((HERE/f"survivors{label}.json").read_bytes())
        for v in data["profiles"]:
            z = dict(enumerate(v,2))
            A = tuple(s for s,t in z.items() if not t)
            B = tuple(s for s,t in z.items() if t == A[0])
            assert min(t for t in v if t) == A[0]
            assert bits(A) == data["k"] and (bits(A),bits(B)) in seen
            n += 1
    assert n == 10
    print("All ten terminal paths retained at the first event.")
    assert sha256(ORIGINAL.read_bytes()).hexdigest() == HASH


if __name__ == "__main__":
    main()
