"""A short independent rejection of the ten supplied horizontal vectors.
Use python -I -S -B -X utf8 touch38.py from any directory. This test uses
only interval contact and separation. It does not enumerate the first groups.
"""
import json
from pathlib import Path

def columns(row):
    assert len(row)==37 and all(type(x) is int and 0<=x<=138-s
                                for s,x in enumerate(row,2))
    z = dict(enumerate(row,2))
    full, holes = [], 0
    for k in range(1,139):
        active = tuple(s for s,x in z.items() if x<k<=x+s)
        assert sum(active)<=138
        holes += 138-sum(active)
        slack = (13 if k<=69 else 26)-holes
        assert slack>=0
        if (sum(active)==138 and active not in full and
                all((k-z[s])*s>slack for s in active)):
            full.append(active)
    assert holes==26
    return full

def eliminate(full):
    Y = {s:set(range(139-s)) for A in full for s in A}
    if 18 in Y:                         # reflection preserves all full columns
        Y[18] &= set(range(61))
    sweeps = 0
    fixed = None
    while True:
        old = sum(map(len,Y.values()))
        sweeps += 1
        for A in full:
            for s in A:
                others = [t for t in A if t!=s]
                below = {0}|{y+t for t in others for y in Y[t]}
                above = {138}|{y for t in others for y in Y[t]}
                Y[s] = {y for y in Y[s] if y in below and y+s in above}
                if 18 in others and len(Y[18])==1:
                    fixed, = Y[18]
                    Y[s] = {y for y in Y[s] if y+s<=fixed or fixed+18<=y}
                if not Y[s]:
                    return sweeps,s,fixed
        if old==sum(map(len,Y.values())):
            return sweeps,None,fixed

def control(file):
    # A feasible 138 packing missing side 6, both orientations.
    points = [tuple(map(int,r.split())) for r in file.read_text(encoding='utf-8-sig').splitlines()]
    assert [p[0] for p in points]==[s for s in range(1,39) if s!=6]
    counts = []
    for d in (1,2):
        strips = {tuple(p[0] for p in points if p[d]<=x<p[d]+p[0]) for x in range(138)}
        full = sorted(A for A in strips if sum(A)==138)
        assert eliminate(full)[1] is None
        counts.append(len(full))
    assert counts==[13,7]
    print('Retained the feasible control in both orientations:',counts,'different full columns.')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    root = Path(__file__).resolve().parent
    control(root/'example138.txt')
    seen = set()
    for name,n in [('17',1),('21A',2),('23',6),('29A',1)]:
        src = json.loads((root/('survivors'+name+'.json')).read_text(encoding='utf-8-sig'))
        assert src['ret']==0 and n==src['count']==len(src['profiles'])
        for i,row in enumerate(src['profiles'],1):
            assert tuple(row) not in seen
            assert src['k']==sum(1<<s for s,x in enumerate(row,2) if x==0)
            seen.add(tuple(row))
            full = columns(row)
            sweeps,empty,fixed = eliminate(full)
            assert empty is not None
            print(name,i,'columns',len(full),'sweeps',sweeps,'empty side',empty,'fixed 18 at',fixed)
    assert len(seen)==10
    print('Rejected all 10 listed projections, no branching or subset sums.')
    print('Exhaustive coverage is a separate step.')
