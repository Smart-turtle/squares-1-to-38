"""Read only the coordinates and the four lists of horizontal projections.
Requires Python 3.10+ and the standard library. No Lean, C++ or solver.
The finite checks here deliberately do NOT certify completeness of the lists.
"""
from collections import defaultdict, deque
from itertools import combinations
from pathlib import Path
import json
if not __debug__:raise RuntimeError('Run without -O.')
P=Path(__file__).resolve().parent

def construction(width,sizes):
    rows=[tuple(map(int,line.split()))for line in
          (P/f'example{width}.txt').read_text(encoding='utf-8-sig').splitlines()]
    assert [s for s,x,y in rows]==sorted(sizes)
    return {s:(x,y) for s,x,y in rows}

def disjoint(width,pos):
    cells=set()
    for s,(x,y) in pos.items():
        assert 0<=x<=width-s and 0<=y<=width-s
        for u in range(x,x+s):
            for v in range(y,y+s):
                assert (u,v) not in cells
                cells.add((u,v))
    assert len(cells)==sum(i*i for i in pos)
    return len(cells)

def upper():
    all38=set(range(1,39))
    actual=construction(139,all38)
    assert disjoint(139,actual)==19019
    print('139: verified 38 squares, 19019 cells, 302 unoccupied')
    base=construction(138,all38-{6})
    assert disjoint(138,base)==18983
    for i in (7,8,9):
        assert disjoint(138,{s:base[s] for s in range(i,39)})>137**2
    for i in range(6,16):
        place=dict(base)
        if i!=6:place[6]=place.pop(i)
        assert set(place)==all38-{i}
        assert disjoint(138,place)==19019-i*i>137**2
    print('138: checked sides 7..38, 8..38, 9..38 and ten single omissions')

def census():
    # Before processing a, counts[n] counts subsets of a+1,...,38 with sum n.
    counts=[1]+[0]*138
    total=0
    for a in range(38,1,-1):
        total+=sum(counts[138-a-g] for g in range(1+13//a))
        old=counts.copy()
        for j in range(a,139):counts[j]+=old[j-a]
    assert total==9700595
    print('admissible initial groups',total)

def profile(z,mask):
    assert len(z)==37 and all(type(x)==int and 0<=x<=138-s for s,x in enumerate(z,2))
    pos=dict(enumerate(z,2))
    head={s for s,x in pos.items() if x==0}
    assert sum(2**s for s in head)==mask and sum(head)==138
    a=min(head)
    assert a>=14 and set(z)<={0}|{x+s for s,x in pos.items()}
    gap=[138-sum(s for s,x in pos.items() if x<=j<x+s) for j in range(138)]
    assert min(gap)>=0 and sum(gap)==26 and sum(gap[:69])<=13
    # In these examples even the squares on the bottom are immovable.
    for s,x in pos.items():
        for u in range(x):
            assert min(gap[u:min(x,u+s)])<s
    def ways(t):
        if t==138:return 1
        return sum(ways(t+s) for s,x in pos.items() if x==t and s>a)
    count=ways(0)
    assert count>0
    # At most budget units of area can be lost from this prefix when the
    # compressed starts move right to their original horizontal coordinates.
    full={}
    for j in range(138):
        budget=(13 if j<69 else 26)-sum(gap[:j+1])
        row=frozenset(s for s,x in pos.items() if x<=j<x+s and (j+1-x)*s>budget)
        assert sum(row)<=138
        if sum(row)==138:full.setdefault(row,j)
    return count,full

def parts(S):
    return [frozenset(g)for n in range(len(S)+1) for g in combinations(sorted(S),n)]

def contradiction(full):
    # An ordered pair (p,q) stands for the proposition "p below q".
    # Compare every pair of full columns. At a common square c the
    # difference sets below c must have equal sum. Whenever two sizes
    # have identical membership in all choices, they lie on the same
    # side of c. Add both orientations of that equivalence.
    graph=defaultdict(dict)
    for A,B in combinations(full,2):
        if not A&B:continue
        possibilities=[X|Y for X in parts(A-B) for Y in parts(B-A) if sum(X)==sum(Y)]
        assert possibilities
        for p,q in combinations(sorted(A^B),2):
            if not all((p in T)==(q in T) for T in possibilities):continue
            for c in sorted(A&B):
                for x,y in [((p,c),(q,c)),((c,p),(c,q))]:
                    graph[x][y]=graph[y][x]=(full[A],full[B])
    # Find a chain ending with the opposite strict order of its first pair.
    solutions=[]
    for start in sorted(graph):
        end=start[::-1]
        assert any(set(start)<=S for S in full)
        prev={start:None}
        todo=deque([start])
        while todo and end not in prev:
            current=todo.popleft()
            for pair in sorted(graph[current]):
                if pair not in prev:
                    prev[pair]=current
                    todo.append(pair)
        if end in prev:
            path=[end]
            while path[-1]!=start:path.append(prev[path[-1]])
            solutions.append(path[::-1])
    assert solutions,'no order contradiction found'
    path=min(solutions,key=lambda z:(len(z),z))
    print(' ',path[0],end='')
    for p,q in zip(path,path[1:]):
        i,j=graph[p][q]
        print(f' ==[{i},{j}] {q}',end='')
    print()
    assert path[-1]==path[0][::-1]

def main():
    upper()
    census()
    seen=set()
    marks=0
    for label,n in [('17',1),('21A',2),('23',6),('29A',1)]:
        d=json.loads((P/f'survivors{label}.json').read_text(encoding='utf-8-sig'))
        assert d['count']==len(d['profiles'])==n
        for i,z in enumerate(d['profiles'],1):
            assert tuple(z) not in seen
            seen.add(tuple(z))
            count,full=profile(z,d['k'])
            marks+=count
            print('mask',d['k'],'row',i,'bottom choices',count,'full columns',len(full))
            contradiction(full)
    assert len(seen)==10 and marks==23
    print('Verified 10 distinct vectors, 23 bottom choices, 10 contradictions.')
    print('Completeness of this list requires the separate exhaustive search.')
if __name__=='__main__':main()
