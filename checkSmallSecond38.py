"""Compare the second event for every root of minimum at most 13.

Reuse the two earlier independent checks. Stops on entry at level three.
The unmodified projection solver and a C++20 compiler are required.
"""
from array import array
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import runpy
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sm = runpy.run_path(str(HERE/"checkSmall38.py"))
big = runpy.run_path(str(HERE/"checkSecond38.py"))
c,I,U = (sm[k] for k in ("c","I","U"))
FULL = big["FULL"]
RECORD = r"""
   if(level==2 || level==3){
     if(rigid || np!=1 || mode!=894 || hits>=capacity || w!=138 || h!=138 ||
        t<2 || t>36 || must || edges || half!=69 || back!=13) return -80;
     Word block=level==2?1:0;
     for(Word b=stock^free^prefix[0];b;b&=b-1){
       int s=lsb(b);
       if(z[s]==t)block|=item(s);
       else if(level==2 || z[s]!=lsb(prefix[0]))return -81;
     }
     unsigned char *rec=reinterpret_cast<unsigned char*>(rows)+8*hits;
     for(int j=0;j<8;j++)rec[j]=block>>(8*j);
     ++hits;
     if(level==3)return 0;
   }
"""
BRIDGE = r"""
API int batch38(int n,const Word *roots,int *out,int capacity){
 int used=0;
 for(int i=0;i<n;i++){
   if(used>=capacity)return -91;
   int count=-1,slot=used++;
   N counters[10]={};
   int spare[64]={};
   int rc=exhaust(out+2*used,capacity-used,&count,roots+i,1,1ll<<58,
                  894,138,138,(1ull<<39)-4,13,counters,spare);
   if(rc || count<0 || used+count>capacity)return rc<0?rc:-92;
   out[2*slot]=count;
   out[2*slot+1]=0;
   used+=count;
 }
 return used;
}
"""


@lru_cache(65536)
def event(a,g,b,c,group):
    B = tuple(s for s in range(2,a+g+1) if group >> s & 1)
    assert big["bits"](B) == group
    q = a+g-sum(B)
    times = [(b,b),(c,c)]+[(a+s,s) for s in B]
    u = min(t for t,s in times)
    dt = u-a
    p = 13-g*a-q*dt
    space = q+sum(s for t,s in times if t==u)
    delay = min(t-u for t,s in times if t>u)
    # An earlier free interval ending at u has width dt, or width u
    # if a side fits both the earlier gap g and the new gap q.
    cutoff = min(q,max(dt,min(g,u)))
    assert q >= 0 and p >= 0 and u+delay <= 38
    return B,u,p,space,delay,(1<<(cutoff+1))-1,(1<<(q+1))-1


@lru_cache(131072)
def choices(space,delay,budget,ban):
    return tuple(sorted(m for m in big["pool"](space,delay,budget) if not m & ban))


def verify(a,g,root,b,c,group,seen,stats):
    B,u,budget,space,delay,early,small = event(a,g,b,c,group)
    used = root | group
    if (FULL ^ used) & early:
        assert not seen
        stats["earlier fit"] += 1
        return
    ban = (used | small) & ((1 << (space+1))-1)
    required = choices(space,delay,budget,ban)
    if seen != required:
        assert not seen and required, (root,group,seen[:6],required[:6])
        stock = {s for s in range(2,39) if not used >> s & 1}
        dates = [(s,s) for s in range(a+1,39) if root >> s & 1]+[(a+s,s) for s in B]
        assert big["impossible"](stock,dates,u,space,budget,required), (root,group)
        stats["short exclusions"] += 1
        stats["pruned groups"] += len(required)
    elif not required:
        stats["empty"] += 1
    else:
        stats["expanded"] += 1
        stats["empty choice"] += seen[0] == 0
        stats["simultaneous"] += (u==b and u-a in B)*len(seen)
        stats["C"] += len(seen)


def check(lib):
    total = Counter()
    digest = sha256()
    capacity = 1 << 20
    out = array("Q",[0])*capacity
    dest = (I*(2*capacity)).from_buffer(out)
    print("Minimum, roots, groups B, observed groups C, short exclusions",flush=True)
    for a,masks,gaps in sm["roots"]():
        stats = Counter()
        step = 4096 if a<7 else 512 if a<11 else 64
        digest.update(masks)
        for off in range(0,len(masks),step):
            block = masks[off:off+step]
            n = lib.batch38(len(block),(U*len(block)).from_buffer(block),dest,capacity)
            assert 0 < n <= capacity, (a,off,n)
            digest.update(out[:n])
            pos = 0
            for root,g in zip(block,gaps[off:off+step]):
                end = pos+1+out[pos]
                pos += 1
                assert end <= n
                if a>=3 and g>=2:
                    assert pos==end
                    continue
                other = root ^ (1<<a)
                b = (other & -other).bit_length()-1
                other ^= 1<<b
                c = (other & -other).bit_length()-1
                allowed = sm["direct"](a,g,b,root % (1<<(a+g+1)))
                if pos==end:
                    for group in allowed:
                        assert a==2 and not sm["extension"](a,g,root,group)
                        stats["lost first"] += 1
                    continue
                observed = []
                while pos<end:
                    marker = out[pos]
                    assert marker & 1
                    group = marker-1
                    observed.append(group)
                    pos += 1
                    start = pos
                    while pos < end and not out[pos] & 1:
                        pos += 1
                    seen = tuple(sorted(out[start:pos]))
                    verify(a,g,root,b,c,group,seen,stats)
                assert tuple(sorted(observed)) == allowed
                stats["B"] += len(observed)
            assert pos == n
        stats["roots"] = len(masks)
        print(a,len(masks),stats["B"],stats["C"],stats["short exclusions"],flush=True)
        total.update(stats)
    assert total["roots"] == 9696658 and total["B"] == 15591688
    assert total["lost first"] == 354303
    assert total["B"] == sum(total[k] for k in ("earlier fit","short exclusions","empty","expanded"))
    print(dict(sorted(total.items())))
    print("Recorded masks SHA-256",digest.hexdigest())
    assert total["earlier fit"] == 1355422 and total["short exclusions"] == 691617
    assert total["pruned groups"] == 851611 and total["C"] == 40866349
    assert digest.hexdigest() == "ec8171317b1463d5fde72c0bf8aa1f1aa0d8c050083a0ad545340ca91561a3ee"


def main():
    sm["build"].__globals__.update(OBSERVE=RECORD,BRIDGE=BRIDGE)
    with tempfile.TemporaryDirectory(prefix="next38_") as folder:
        lib = sm["build"](Path(folder))
        try:
            check(lib)
        finally:
            if sys.platform == "win32":
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)
    assert sha256(sm["ORIGINAL"].read_bytes()).hexdigest() == sm["HASH"]


if __name__ == "__main__":
    main()
