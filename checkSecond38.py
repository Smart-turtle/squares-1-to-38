"""Check the second branching event of every full-wall root.

Run from a clean checkout with a C++20 compiler. No saved run required.
Stops before the third event. The reference uses subset sums, ordinary
sets and a short relaxation of the future capacity constraints.
"""
from array import array
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from struct import iter_unpack,pack
import runpy

HERE = Path(__file__).resolve().parent
first = runpy.run_path(str(HERE/"checkFirst38.py"))
ALL = first["ALL"]
FULL = first["FULL"]
bits = first["bits"]
I,U,L,c = (first[k] for k in ("I","U","L","c"))
MAX_ROWS = 500000
RECORD = r"""
   if(level==3){
     if(!rigid || np!=1 || mode!=1022 || w!=138 || h!=138 ||
        hits>=capacity || t<15 || t>36) return -80;
     Word second=0,third=0;
     int a=lsb(prefix[0]);
     for(Word r=stock^free^prefix[0];r;r&=r-1){
       int s=lsb(r);
       if(z[s]==a)second|=item(s);
       else if(z[s]==t)third|=item(s);
       else return -81;
     }
     unsigned char *b=reinterpret_cast<unsigned char*>(rows)+16*hits;
     for(int j=0;j<8;j++) *b++=second>>(8*j);
     for(int j=0;j<8;j++) *b++=third>>(8*j);
     ++hits;
     return 0;
   }
"""


def obtained(lib,buf,root):
    n,metrics = I(),(L*10)()
    rc = lib.exhaust(buf,MAX_ROWS,c.byref(n),(U*1)(root),1,1<<58,
                     1022,138,138,FULL,13,metrics,(I*64)())
    assert rc == 0 and 0 <= n.value <= MAX_ROWS
    result = defaultdict(set)
    for b,w in iter_unpack("<QQ",memoryview(buf).cast("B")[:16*n.value]):
        assert w not in result[b]
        result[b].add(w)
    return result,n.value,list(metrics)


@lru_cache(None)
def exact(total,smallest):
    # Pairs (mask, minimum) for distinct sides summing to total.
    if not total:
        return ((0,39),)
    return tuple((m+(1<<s),s) for s in range(smallest,min(total,38)+1)
                 for m,_ in exact(total-s,s+1))


@lru_cache(None)
def pool(space,delay,budget):
    return tuple(mask for gap in range(min(space,budget)+1)
                 for mask,m in exact(space-gap,2)
                 if gap*min(m,delay) <= budget)


@lru_cache(None)
def choices(a):
    return [(bits(B),B,a-sum(B)) for B in first["choices"](a)]


def impossible(stock,dates,u,space,budget,candidates):
    # New jobs cannot finish before u+min(stock). Each new load and each
    # increase in load must be a subset sum, even if we allow reuse between
    # increases. Keep the least waste for each load at the next ending.
    end = u+min(stock)
    assert end <= 69
    sums = {0}
    for s in stock:
        sums |= {x+s for x in sums if x+s <= 138}
    costs = {sum(s for s in stock if m>>s & 1):0 for m in candidates}
    points = sorted({j for j,_ in dates if u < j < end})+[end]
    for v in points:
        costs = {h:c+(v-u)*(space-h) for h,c in costs.items()
                 if c+(v-u)*(space-h) <= budget}
        if not costs:
            return True
        if v < end:
            space += sum(s for j,s in dates if j==v)
            nextcost = {}
            for h,c in costs.items():
                for z in range(max(h,space-budget+c),space+1):
                    if z in sums and z-h in sums:
                        nextcost[z] = min(c,nextcost.get(z,budget+1))
            costs = nextcost
        u = v
    return False


def audit(A,root,got,n,metrics,digest,ctr):
    a = A[0]
    corners = first["corners"](A)
    if not corners:
        assert a >= 31 and not got and n == 0 and metrics[0]==1
        ctr["no corner"] += 1
        return
    paid = 1
    checked = 0
    for b,B,q in choices(a):
        delta = min((A[1]-a,*B))
        budget = 13-q*delta
        if budget < 0:
            continue
        ctr["B"] += 1
        assert B
        seen = got.pop(b,set())
        used = root | b
        u = a+delta
        assert u <= 36 and min(corners) >= u
        if (FULL ^ used) & ((1 << (min(q,delta)+1))-1):
            assert not seen
            ctr["earlier fit"] += 1
            continue
        paid += 1
        dates = [(s,s) for s in A[1:]]+[(a+s,s) for s in B]
        delay = min(t-u for t,s in dates if t>u)
        space = q+sum(s for t,s in dates if t==u)
        assert u+delay <= 38
        # A side at most q could move one column earlier. A single possible
        # corner ending here must be extended with a side greater than a.
        ban = used | ((1 << (q+1))-1)
        required = corners == (u,)
        legal = {m for m in pool(space,delay,budget)
                 if not m & ban and (not required or m >> (a+1))}
        if seen != legal:
            assert not seen and legal, (A,B,len(seen),len(legal),sorted(seen ^ legal)[:4])
            assert impossible(ALL.difference(A,B),dates,u,space,budget,legal), (A,B)
            ctr["short exclusions"] += 1
            ctr["pruned groups"] += len(legal)
        elif not legal:
            ctr["empty"] += 1
        else:
            ctr["expanded"] += 1
        checked += len(seen)
        ctr["empty choice"] += 0 in seen
        ctr["extension"] += required*len(seen)
        ctr["simultaneous"] += (sum(t==u for t,s in dates)>1)*len(seen)
        digest.update(pack("<QQI",root,b,len(seen)))
        digest.update(array("Q",sorted(seen)))
    assert not got and n==checked and metrics[0]==paid
    ctr["C"] += n
    ctr["peak"] = max(ctr["peak"],n)


def main():
    # The first event check stops on entry at level 2. Use the same
    # temporary build procedure with a different recorder, at level 3.
    instrument = first["instrument"]
    first["build"].__globals__["OBSERVE"] = RECORD
    roots = first["initial"]()
    ctr = Counter()
    digest = sha256()
    buf = (I*(MAX_ROWS*4))()
    print("Minimum, roots, groups B, observed groups C, short exclusions",flush=True)
    with instrument() as lib:
        for a in range(14,39):
            start = ctr.copy()
            count = 0
            for step,root,A in roots:
                if step != a:
                    continue
                got,n,metrics = obtained(lib,buf,root)
                audit(A,root,got,n,metrics,digest,ctr)
                count += 1
            if count:
                print(a,count,ctr["B"]-start["B"],ctr["C"]-start["C"],
                      ctr["short exclusions"]-start["short exclusions"],flush=True)
    assert len(roots) == 3937 and ctr["B"] == 313097 and ctr["no corner"] == 8
    assert ctr["B"] == sum(ctr[k] for k in ("earlier fit","short exclusions","empty","expanded"))
    print(dict(sorted(ctr.items())))
    print("Second group SHA-256",digest.hexdigest())
    assert ctr["C"] == 11800765 and ctr["short exclusions"] == 1187
    assert ctr["pruned groups"] == 6156 and ctr["earlier fit"] == 51621
    assert digest.hexdigest() == "a73ffa2e14ca4deeb469bb243ec500b9b74e72bd0f2429f2c226327f30d0a56c"
    assert sha256(first["ORIGINAL"].read_bytes()).hexdigest() == first["HASH"]


if __name__ == "__main__":
    main()
