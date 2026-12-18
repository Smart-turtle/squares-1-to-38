"""Read and check the arithmetic in 人工复核.md without any other program.

Use python -I -S -B -X utf8 checkHand.py. This does not repeat the enumeration
of projections. It uses the supplementary rows of the tables only to verify
the alternative order chains, not to eliminate the five families by intervals.
"""
from pathlib import Path
from itertools import permutations, combinations
import re, json, hashlib
from collections import defaultdict

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit('Assertions must be enabled')

def read(name):
    return (HERE / name).read_text(encoding='utf-8-sig')

def nums(field):
    return tuple(map(int,field.split(','))) if field != '-' else ()

def tables(note):
    blocks = re.findall(r'(?m)(?:^\|[^\n]*\|\n)+', note+'\n')
    result = {}
    for block in blocks:
        records = [[c.strip() for c in line.split('|')[1:-1]]
                   for line in block.splitlines()]
        title = records[0][1]
        assert title not in result and all(len(row)==len(records[0]) for row in records)
        result[title] = records[2:]
    return result

def inputs(T):
    groups = {}
    counts = {'17':1,'21':2,'23甲':2,'23乙':4,'29':1}
    seen = set()
    for group, spec, rows, n in T['文件']:
        mask, file = re.fullmatch(r'\[首组 (\d+)\]\((survivors\w+\.json)\)',spec).groups()
        data = json.loads(read(file))
        assert data['ret']==0 and data['k']==int(mask)
        assert data['count']==len(data['profiles'])
        indices = ((1,2,3,4) if rows=='1 至 4' else nums(rows.replace('、',',')))
        assert int(n)==counts[group]==len(indices)
        assert group not in groups and all(1<=i<=data['count'] for i in indices)
        groups[group] = []
        for index in indices:
            row = tuple(data['profiles'][index-1])
            assert row not in seen and len(row)==37
            seen.add(row)
            z = dict(enumerate(row,2))
            assert all(type(x) is int and 0<=x<=138-s for s,x in z.items())
            assert sum(2**s for s,x in z.items() if x==0)==int(mask)
            assert min(s for s in z if z[s]==0)==int(group[:2])
            holes = [138-sum(s for s,x in z.items() if x<=t<x+s) for t in range(138)]
            assert min(holes)>=0 and sum(holes)==26 and sum(holes[:69])<=13
            groups[group].append((index,z,holes))
    assert len(seen)==10 and set(groups)==set(counts)
    return groups

def forced(T,groups):
    used = {}
    for g, ranges in T['用来扣减预算的空格']:
        cuts = [tuple(map(int,t)) for t in re.findall(r'\$\[(\d+),(\d+)\)\\times(\d+)\$',ranges)]
        assert cuts and len(cuts)==ranges.count('times') and not any(k[0]==g for k in used)
        for index,z,holes in groups[g]:
            if g=='23甲':
                assert len(cuts)==5
                take = cuts[:2]+(cuts[2:3] if index==5 else cuts[3:])
            else:
                take = cuts
            d = {}
            for a,b,c in take:
                assert 0<=a<b<=138
                for x in range(a,b):
                    assert x not in d and holes[x]==c
                    d[x]=c
            used[g,index] = d
    cols = {}
    for g,j,cell,m,U in T['列号']:
        j,m,U = map(int,(j,m,U))
        row = nums(cell)
        assert tuple(sorted(set(row)))==row and sum(row)==138
        assert (g,j) not in cols and 0<=j<138
        for index,z,holes in groups[g]:
            assert set(row)=={s for s,x in z.items() if 0<=j-x<s}
            assert m==min(s*(j+1-z[s]) for s in row)
            cap = 13 if j<69 else 26
            conservative = cap-sum(c for k,c in used[g,index].items() if k<=j)
            assert 0<=cap-sum(holes[:j+1])<=conservative==U<m
        cols[g,j]=frozenset(row)
    assert len(cols)==28
    return cols

def subsets(A):
    all_sums = defaultdict(list)
    for n in range(len(A)+1):
        for B in combinations(sorted(A),n):
            all_sums[sum(B)].append(frozenset(B))
    return all_sums

def differences(T,cols):
    swaps = defaultdict(list)
    choices = {}
    exceptional = set()
    for g,cell,left,right,kind in T['列对']:
        i,j = nums(cell)
        A,B = cols[g,i],cols[g,j]
        X,Y = A-B,B-A
        h = sum(X)
        assert 0<h==sum(Y)
        p,q = subsets(X),subsets(Y)
        for cell, sums in ((left,p),(right,q)):
            assert nums(cell)==tuple(v for v in sorted(sums) if 0<2*v<=h)
        common = set(p)&set(q)
        assert {0,h}<=common and (g,i,j) not in choices
        if len(common)>2:
            exceptional.add((g,i,j))
            assert common=={0,24,38,62}
            assert p[24]==[{24}] and q[24]==[{11,13}]
            assert p[38]==[{12,26}] and q[38]==[{10,28}]
        choices[g,i,j]=[L|R for v in common for L in p[v] for R in q[v]]
        if kind=='区间':
            assert common=={0,h}
            swaps[g].append((i,j,X,Y))
        else:
            assert kind=='次序'
    assert exceptional=={('23乙',67,78)} and len(choices)==23
    assert sum(map(len,swaps.values()))==19
    return swaps,choices

def chains(T,cols,choices):
    count = 0
    for g,seq,pairs in T['等价链']:
        path = [nums(s[1:-1]) for s in seq.split(' ⇔ ')]
        edges = [tuple(map(int,t.split('/'))) for t in pairs.split('，')]
        assert len(edges)+1==len(path) and path[0]==path[-1][::-1]
        assert any(h==g and set(path[0])<=row for (h,j),row in cols.items())
        for (i,j),old,new in zip(edges,path,path[1:]):
            A,B = cols[g,i],cols[g,j]
            assert sum(a==b for a,b in zip(old,new))==1
            where = 0 if old[0]==new[0] else 1
            p,x,y = old[where],old[1-where],new[1-where]
            assert p in A&B and {x,y}<=A^B
            assert all((x in pick)==(y in pick) for pick in choices[g,i,j])
            count+=1
    assert count==29
    print('Checked 28 forced columns, 23 half-sum comparisons and 29 order equivalences.')

def local_orders(row,bands):
    # Every proven interval has its own label as well as a fixed length.
    # If all members of one side are present, their union is contiguous.
    tests = [(label,part,sum(part)) for label,options in bands.items()
             for part in options if part<=row]
    for order in permutations(sorted(row)):
        bottom = {}
        y = 0
        for s in order:
            bottom[s] = y
            y += s
        assert y==138
        for key,part,width in tests:
            lo = min(bottom[s] for s in part)
            hi = max(bottom[s]+s for s in part)
            if hi-lo!=width or (key in bottom and bottom[key]!=lo):
                break
            bottom[key]=lo
        else:
            yield bottom

def eliminate(g,cols,swaps):
    # A consistent layout gives one local order per column, with the
    # same heights on every shared block or proven interval. Propagating
    # this necessary agreement never removes a layout's actual order.
    js = sorted({k for i,j,_,_ in swaps for k in (i,j)})
    bands = {(i,j):(X,Y) for i,j,X,Y in swaps}
    D = {j:list(local_orders(cols[g,j],bands)) for j in js}
    initial = [len(D[j]) for j in js]
    assert all(initial)
    rounds = 0
    while all(D.values()):
        changed = False
        for a,b in permutations(js,2):
            if not D[b]:break
            keys = tuple(D[a][0].keys() & D[b][0].keys())
            if not keys:continue
            def proj(d):return tuple(d[k] for k in keys)
            feasible = {proj(d) for d in D[b]}
            new = [d for d in D[a] if proj(d) in feasible]
            if len(new)<len(D[a]):
                changed = True
                D[a] = new
            if not new:break
        rounds += 1
        if not changed:break
    print(g, 'columns',js,'local orders',initial,'empty domain at column',next((j for j in js if not D[j]),None),'in pass',rounds)
    assert not all(D.values()), (g,'unresolved')
    return len(js)

def construction(T):
    rows = [tuple(map(int,line.split())) for line in read('example139.txt').splitlines()]
    assert [s for s,x,y in rows]==list(range(1,39))
    xy = {s:(x,y) for s,x,y in rows}
    assert all(0<=x<=139-s and 0<=y<=139-s for s,x,y in rows)
    levels = sorted({y for s,x,y in rows}|{139})
    assert levels==[int(row[0]) for row in T['自上次以来退出']]
    live,seen = set(),set()
    for height,out,intervals,add in T['自上次以来退出']:
        y = int(height)
        done = {s for s in live if xy[s][1]+s<=y}
        assert tuple(sorted(done))==tuple(sorted(nums(out)))
        live-=done
        available = set(range(139))
        for s in live:
            x = xy[s][0]
            available-=set(range(x,x+s))
        claimed = set()
        for group in intervals.split(','):
            a,b = map(int,group.split('–'))
            assert 0<=a<b<=139 and not claimed.intersection(range(a,b))
            claimed.update(range(a,b))
        assert claimed==available
        assert list(nums(add))==sorted([s for s in xy if xy[s][1]==y],key=xy.get)
        for s in nums(add):
            x = xy[s][0]
            assert set(range(x,x+s))<=available and s not in seen
            available.difference_update(range(x,x+s))
            seen.add(s)
            live.add(s)
    assert not live and seen==set(xy)
    cuts = sorted(set(levels)|{y+s for s,x,y in rows})
    area = [(b-a)*(139-sum(s for s,x,y in rows if y<=a<y+s))
            for a,b in zip(cuts,cuts[1:])]
    assert area==[0,32,2,5,2,29,8,10,11,0,22,36,14,31,4,10,13,12,6,12,2,8,8,25]
    assert sum(area)==302
    print('Checked 38 insertions and removals, 24 strips, 302 empty cells.')

if __name__=='__main__':
    text = read('人工复核.md')
    T = tables(text)
    construction(T)
    cols = forced(T,inputs(T))
    swaps,choices = differences(T,cols)
    chains(T,cols,choices)
    assert sum(eliminate(g,cols,swaps[g]) for g in swaps)==26
    report = read('搜索代码复核.md')
    assert hashlib.sha256((HERE/'prove38.py').read_bytes()).hexdigest() in report
    print('The 19 interval comparisons alone rule out all ten listed projections.')
    print('Completeness of the projection search is separate.')
