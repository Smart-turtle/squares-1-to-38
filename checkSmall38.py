"""Test the first branching step for 2 <= min(A) <= 13.

Python joins two lists of subsets and checks the complete list of groups.
A temporary build captures the original source at the next recursion level.
"""
from array import array
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from types import SimpleNamespace
import runpy
import sys
import tempfile

if not __debug__ or sys.byteorder != "little" or array("Q").itemsize != 8 or array("i").itemsize != 4:
    raise RuntimeError("Use little-endian Python with 64-bit Q, 32-bit i and assertions")
HERE = Path(__file__).resolve().parent
ORIGINAL = HERE/"prove38.py"
HASH = "8d05d9499cb2bc4874cffbebbe59eae19e2ac5b00c0ace4ed0654f07dcbd37fd"
assert sha256(ORIGINAL.read_bytes()).hexdigest() == HASH
pr = runpy.run_path(str(ORIGINAL))
c, I, U = (pr[k] for k in ("c","I","U"))
ENTRY = "template<bool rigid> int next(int t,Word dates,Word free,int g,int cash,Word edges,int level){"
OBSERVE = """
   if(level==2){
     if(rigid || np!=1 || mode!=894 || w!=138 || h!=138 || half!=69 ||
        total!=26 || back!=13 || stock!=(1ull<<39)-4 || must || edges ||
        hits>=capacity || t<2 || t>13) return -80;
     Word A=prefix[0], B=stock^A^free, days=0;
     if((A&free) || (B>>15)) return -81;
     int expected[77]={}, height=0, added=0, a=39;
     for(int s=2;s<=38;++s){
       Word bit=1ull<<s;
       if(A&bit){
         if(a==39)a=s;
         if(z[s]!=0)return -82;
         height+=s;
         expected[s]+=s;
         if(s>t)days|=1ull<<(s-t);
       }else if(B&bit){
         if(z[s]!=t)return -83;
         added+=s;
         expected[t+s]+=s;
         days|=bit;
       }
     }
     if(a!=t || g!=138-height+t-added || cash!=26-t*(138-height) ||
        dates!=days || g<0 || cash<13) return -84;
     for(int j=0;j<=76;j++)if(end[j]!=expected[j])return -85;
     for(int j=0;j<t;j++)if(gap[j]!=138-height)return -86;
     rows[hits++]=int(B);
     return 0;
   }
"""
BRIDGE = """
API int batch38(int n,const Word *roots,int *out,int capacity){
 int used=0;
 for(int i=0;i<n;i++){
   if(used>=capacity)return -91;
   int count=-1,slot=used++;
   N counters[10]={};
   int unused[64]={};
   int rc=exhaust(out+used,capacity-used,&count,roots+i,1,1ll<<58,894,
                  138,138,(1ull<<39)-4,13,counters,unused);
   if(rc || count<0 || used+count>capacity)return rc<0?rc:-92;
   int reason=counters[7]?3:counters[2]?2:counters[1]?1:0;
   if((count&&reason) || counters[0]!=(reason!=3))return -93;
   out[slot]=reason?-reason:count;
   used+=count;
 }
 return used;
}
"""


def build(folder):
    fn = pr["build"]
    src = pr["cpp"]
    assert src.count(ENTRY) == 1
    fn.__globals__["cpp"] = src.replace(ENTRY,ENTRY+OBSERVE)+BRIDGE
    try:
        lib,_ = fn(folder,SimpleNamespace(compiler=None,generic=True))
    finally:
        fn.__globals__["cpp"] = src
    lib.batch38.argtypes = [I,c.POINTER(U),c.POINTER(I),I]
    lib.batch38.restype = I
    return lib


def halves(start,stop):
    weights = [0]
    for s in range(start,stop):
        weights += [w+s for w in weights]
    return [(j << start,w) for j,w in enumerate(weights) if w <= 138]


def roots():
    low = defaultdict(list)
    for mask,v in halves(2,20):
        if mask:
            a = (mask & -mask).bit_length()-1
            low[a,v].append(mask)
    high = halves(20,39)
    for a in range(2,14):
        cache = {}
        masks,gaps = array("Q"),bytearray()
        for right,w in high:
            if w not in cache:
                pairs = sorted((left,g) for g in range(13//a+1) for left in low[a,138-w-g])
                cache[w] = [q for q,g in pairs],bytes(g for q,g in pairs)
            left,gl = cache[w]
            masks.extend(right | q for q in left)
            gaps.extend(gl)
        assert len(masks) == len(gaps) == pr["census"](a)
        assert all(x<y for x,y in zip(masks,masks[1:]))
        yield a,masks,gaps


@lru_cache(None)
def direct(a,g,b,small):
    room = a+g
    supply = [s for s in range(max(2,g+1),room+1) if not (small >> s) & 1]
    result = []
    for n in range(len(supply)+1):
        if n*(n+3)//2 > room:
            break
        for B in combinations(supply,n):
            q = room-sum(B)
            if q >= 0 and q*min((b-a,*B)) <= 13-a*g:
                result.append(sum(1<<s for s in B))
    return tuple(sorted(result))


def extension(a,g,root,group):
    # Relax the columns a through a+k-1. No later job can yet have ended.
    stock = [s for s in range(2,39) if not (root >> s) & 1]
    k = stock[0]
    assert a+k <= 69
    room = a+g-sum(s for s in stock if group >> s & 1)
    limit = 13-a*g
    possible = {0}
    for s in stock:
        if not (group >> s) & 1:
            possible |= {q+s for q in possible if q+s <= 138}
    costs = {0:room}
    for j in range(a+1,a+k):
        new = {}
        if root >> j & 1:
            room += j
            for q in possible:
                if q <= room:
                    fees = [fee+room-q for v,fee in costs.items() if q-v in possible]
                    if fees and min(fees) <= limit:
                        new[q] = min(fees)
        else:
            new = {v:fee+room-v for v,fee in costs.items() if fee+room-v <= limit}
        costs = new
        if not costs:
            return False
    return bool(costs)


def check(lib):
    total = Counter()
    digest = sha256()
    drops = Counter()
    step = 8192
    out = array("i",[0])*(step*64)
    dest = (I*len(out)).from_buffer(out)
    print("min, roots, earlier move, no direct choices, lookahead, excluded groups, groups, empty",flush=True)
    for a,masks,gaps in roots():
        n = len(masks)
        stats = Counter()
        keys = (U*n).from_buffer(masks)
        universe = (U*n)()
        assert lib.universe(a,universe,n) == n
        assert memoryview(universe).cast("B") == memoryview(keys).cast("B")
        digest.update(masks)
        for off in range(0,n,step):
            block = masks[off:off+step]
            res = lib.batch38(len(block),(U*len(block)).from_buffer(block),dest,len(out))
            assert 0 < res <= len(out), (a,off,res)
            digest.update(out[:res])
            pos = 0
            for root,g in zip(block,gaps[off:off+step]):
                hit = out[pos]
                pos += 1
                if a>=3 and g>=2:
                    assert hit == -3
                    stats["early"] += 1
                    continue
                others = root ^ (1<<a)
                b = (others & -others).bit_length()-1
                allowed = direct(a,g,b,root % (1 << (a+g+1)))
                if hit > 0:
                    got = tuple(sorted(out[pos:pos+hit]))
                    pos += hit
                    assert got == allowed, (a,g,b,root,got,allowed)
                    stats["groups"] += hit
                    stats["empty"] += got[0] == 0
                    stats["ok"] += 1
                elif not allowed:
                    assert hit in (0,-1,-2)
                    stats["barren"] += 1
                else:
                    assert a == 2
                    assert hit == -2, (a,g,b,root,hit,allowed)
                    for group in allowed:
                        assert not extension(a,g,root,group), (a,g,root,group)
                        drops[g] += 1
                    stats["lookahead"] += 1
                    stats["lost"] += len(allowed)
            assert pos == res
        assert stats["ok"]+stats["early"]+stats["barren"]+stats["lookahead"] == n
        stats["roots"] = n
        print(a,n,stats["early"],stats["barren"],stats["lookahead"],stats["lost"],
              stats["groups"],stats["empty"],flush=True)
        total.update(stats)
    assert total == Counter(roots=9696658,early=1894523,barren=585354,
                            lookahead=277548,lost=354303,ok=6939233,
                            groups=15591688,empty=3893049)
    print("Groups excluded by the additional check, by initial gap",sorted(drops.items()))
    print("Total",dict(total))
    print("First event SHA-256",digest.hexdigest())
    assert digest.hexdigest() == "87b42a574484c8ab06e134e69b7d0f40ba92cac161793eaf31fc02858f7df5d2"
    assert sha256(ORIGINAL.read_bytes()).hexdigest() == HASH


def main():
    with tempfile.TemporaryDirectory(prefix="small38_") as folder:
        lib = build(Path(folder))
        try:
            check(lib)
        finally:
            if sys.platform == "win32":
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)


if __name__ == "__main__":
    main()
