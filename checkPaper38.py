"""Check the five tables of the English paper directly from main.tex.

This program needs only the standard library. It runs no external code,
including TeX. It does not establish that the ten rows exhaust the search.
"""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import json
import re

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
NAMES = ("17","21.1","21.2","23a.1","23a.2","23b.1","23b.2","23b.3","23b.4","29")
PAIRS = {
    "17": ((19,34),(34,39),(39,47),(47,60),(60,74)),
    "21": ((72,101),(61,72),(101,108),(74,81)),
    "23a": ((29,32),(32,51),(51,62)),
    "23b": ((63,67),(100,106),(78,100)),
    "29": ((0,31),(31,36),(36,49),(36,52)),
}


def tables(tex):
    parts = re.findall(r"(?s)\\begin\{tabular\*?\}(.*?)\\end\{tabular\*?\}",tex)
    assert len(parts) == 5
    result = []
    for part in parts:
        header = part.split(r"\toprule")[1].split(r"\midrule")[0].strip()
        body = part.split(r"\midrule",1)[1].split(r"\bottomrule")[0]
        rows = []
        for line in [header,*body.splitlines()]:
            line = line.strip()
            if not line or line.startswith((r"\addlinespace",r"\midrule")):
                continue
            assert line.endswith(r"\\")
            rows.append([s.strip() for s in line[:-2].split("&")])
        result.append(rows)
    return result


def coordinates(table,reference):
    assert table[0] == ["$s$","138","139"]*2 and len(table)==20
    layouts = {138:{},139:{}}
    for row in table[1:]:
        assert len(row)==6
        for k in (0,3):
            s = int(row[k])
            for width,field in zip((138,139),row[k+1:k+3]):
                if width == 138 and s == 6:
                    assert field == r"$\cdot$"
                    continue
                x,y = map(int,re.fullmatch(r"\$\((\d+),(\d+)\)\$",field).groups())
                assert 0 <= x <= width-s and 0 <= y <= width-s
                assert s not in layouts[width]
                layouts[width][s] = x,y
    for w,pos in layouts.items():
        assert set(pos)==set(range(1,39))-({6} if w==138 else set())
        if reference:
            assert sorted((s,*v) for s,v in pos.items()) == sorted(
                tuple(map(int,t.split())) for t in (HERE/f"example{w}.txt").read_text().splitlines() if t)
        count = 0
        for a,b in combinations(pos,2):
            x,y = pos[a]
            u,v = pos[b]
            assert x+a<=u or u+b<=x or y+a<=v or v+b<=y
            count += 1
        print(w,len(pos),"squares,",count,"separated pairs, area",sum(x*x for x in pos))
    for s in range(10,39):
        x,y = layouts[138][s]
        assert layouts[139][s] == (x+(x>=59),y+(y>=83))
    assert all(sum(s*s for s in range(a,39))>137**2 for a in (7,8,9))
    assert 19019-15**2>137**2


def census(table,reference):
    def integer(field):
        return int(field.replace(r"\,","").strip("$"))
    counts = [1]+[0]*138
    masks = {}
    for a in range(38,1,-1):
        masks[a] = sum(counts[138-a-g] for g in range(13//a+1))
        for j in range(138,a-1,-1):
            counts[j] += counts[j-a]
    assert sum(masks.values()) == 9700595
    counts = [1]+[0]*138
    for a in range(2,35):
        counts = [n+(counts[i-a] if i>=a else 0) for i,n in enumerate(counts)]
    assert sum(counts) == 24190361
    assert 1+2*sum(counts)*140942936665 < 2**63
    assert table[0] == ["Minimum $a$","Initial sets","Events","Vectors"]
    assert len(table) == 14 and table[-1][0] == "Total"
    if reference:
        layers = json.loads((HERE/"records"/"layers.json").read_bytes())
    current,totals = 2,[0,0,0]
    for label,n,events,leaves in table[1:-1]:
        bounds = [int(x) for x in label.split("--")]
        assert bounds[0]==current and len(bounds) in (1,2) and bounds[-1]>=current
        active = range(current,bounds[-1]+1)
        values = [integer(x) for x in (n,events,leaves)]
        assert values[0] == sum(masks[a] for a in active)
        if reference:
            assert values == [sum(layers[str(a)][k] for a in active) for k in ("roots","events","vectors")]
        totals = [x+y for x,y in zip(totals,values)]
        current = bounds[-1]+1
    assert current==39 and totals == list(map(integer,table[-1][1:])) == [9700595,5561642557236,10]
    print("Twelve parts, totals",*totals,"and counter bound K",sum(counts))


def vectors(first,second,reference):
    for table,lo,hi in ((first,2,21),(second,21,39)):
        assert table[0] == ["ID",*map(str,range(lo,hi))]
        assert tuple(row[0] for row in table[1:]) == NAMES
        assert all(len(row)==hi-lo+1 for row in table)
    groups = defaultdict(list)
    seen = set()
    chains = 0
    for left,right in zip(first[1:],second[1:],strict=True):
        name = left[0].split(".")[0]
        row = tuple(map(int,left[1:]+right[1:]))
        assert row not in seen
        seen.add(row)
        z = dict(enumerate(row,2))
        a = min(s for s,t in z.items() if t==0)
        assert a == int(name[:2]) and all(0<=t<=138-s for s,t in z.items())
        load = [sum(s for s,t in z.items() if t<=j<t+s) for j in range(138)]
        assert max(load)<=138 and 138**2-sum(load)==26 and 69*138-sum(load[:69])<=13
        ways = [1]+[0]*138
        for t in range(138):
            for s in range(a+1,39):
                if z[s]==t:
                    ways[t+s] += ways[t]
        assert ways[138]>0
        chains += ways[138]
        groups[name].append((z,load))
    assert len(seen)==10 and chains==23
    if reference:
        byname = {}
        for key in ("17","21A","23","29A"):
            obj = json.loads((HERE/f"survivors{key}.json").read_bytes())
            byname[key] = obj["profiles"]
        for g,index in (("17","17"),("21","21A"),("23a","23"),("23b","23"),("29","29A")):
            vv = byname[index]
            if g=="23a":
                vv = vv[4:]
            if g=="23b":
                vv = vv[:4]
            assert [list(z.values()) for z,_ in groups[g]]==vv
    print("Ten distinct vectors of length 37 and",chains,"bottom chains.")
    return groups


def sums(A):
    r = {0}
    for s in A:
        r |= {t+s for t in r}
    return r


def orders(sizes):
    out = []
    for order in permutations(sorted(sizes)):
        y = [0]*39
        top = 0
        for s in order:
            y[s] = top
            top += s
        assert top==138
        out.append(tuple(y))
    return out


def conflict(columns):
    # Remove a tiling only if some other full column admits no tiling
    # agreeing on the bottom of every square common to those two columns.
    possible = {j:orders(A) for j,A in columns.items()}
    pairs = [(i,j,sorted(columns[i]&columns[j])) for i,j in permutations(columns,2)
             if columns[i]&columns[j]]
    passes = 0
    while True:
        passes += 1
        change = False
        for i,j,common in pairs:
            signatures = {tuple(y[s] for s in common) for y in possible[j]}
            keep = [y for y in possible[i] if tuple(y[s] for s in common) in signatures]
            if not keep:
                return i,j,passes
            if len(keep)<len(possible[i]):
                possible[i] = keep
                change = True
        if not change:
            return None


def forced(table,groups):
    all_cols = defaultdict(dict)
    assert table[0] == ["Group","$j$","Forced sizes","$m$","$U$"] and len(table)==27
    for name,col,field,m,u in table[1:]:
        j = int(col)
        A = tuple(map(int,field.split(",")))
        assert A==tuple(sorted(set(A))) and sum(A)==138 and 1<=len(A)<=8
        assert 0<=j<138 and j not in all_cols[name]
        losses,limits = [],[]
        for z,load in groups[name]:
            assert set(A)=={s for s,t in z.items() if t<=j<t+s}
            losses.append(min(s*(j+1-z[s]) for s in A))
            limits.append((13 if j<69 else 26)-sum(138-v for v in load[:j+1]))
        assert min(losses)==int(m)>int(u)==max(limits)>=0
        all_cols[name][j] = set(A)
    assert set(groups)==set(all_cols)==set(PAIRS)
    for name,cols in all_cols.items():
        for i,j in PAIRS[name]:
            a,b = cols[i]-cols[j],cols[j]-cols[i]
            assert a and b and sums(a)&sums(b)=={0,sum(a)}
        blocked = conflict(cols)
        print(name,len(cols),"full columns, first empty domain after comparison",blocked)
        assert blocked
    print("All 26 rows, 19 exchanges and five contradictions checked.")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("file",type=Path,nargs="?",default=HERE/"paper"/"main.tex")
    ap.add_argument("--alone",action="store_true",help="use the TeX tables only")
    args = ap.parse_args()
    ref = not args.alone
    raw = args.file.read_bytes()
    print("Source SHA-256",sha256(raw).hexdigest())
    coords,events,left,right,columns = tables(raw.decode("utf-8").replace("\r\n","\n"))
    coordinates(coords,ref)
    census(events,ref)
    forced(columns,vectors(left,right,ref))
    print("Compared with repository records." if ref else "Tables only. No other data files used.")
    print("The exhaustiveness of the horizontal search is a separate computation.")


if __name__=="__main__":
    main()
