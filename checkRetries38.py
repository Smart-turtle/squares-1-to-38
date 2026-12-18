"""Resolve stopped runs by rank directly inside the unmodified ZIP.

Standard library, Python 3.10+, 64-bit little-endian, assertions enabled.
Read only data. No program or binary is extracted or run from the ZIP.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from struct import Struct
from zipfile import ZipFile
import io
import json
import re
import sys
import zlib

HERE = Path(__file__).resolve().parent
TARGET = "47a50c9b6fb756035def62a30a2ffb4a8d795786102c82b5d1a7606c1defaa52"
DAT = Struct("<III10Q")
RAW = Struct("<III32s")
VECTOR = Struct("<I37B")
HISTORY = re.compile(
    r"(s(?:11|13)[bc]|rigidA|other24|directBig|directRetry\d+|mid\d+|high\d+|"
    r"indie(?:14|18|20|22|24|Large|End|B|C|Retry\d+))\.tsv")
POS = {3800039424:"23",156766961664:"17",22017998848:"21A",378493992960:"29A"}


@lru_cache(None)
def ways(a,b,s):
    # Count subsets of [a+1,b] with sum in [s-floor(13/a),s].
    if s<0:
        return 0
    if b<=a:
        return int(a*s<=13)
    if s-13//a>(b-a)*(a+b+1)//2:
        return 0
    return ways(a,b-1,s)+ways(a,b-1,s-b)


def rank(k):
    # A set bit skips the branch in which this side is absent.
    assert type(k) is int and 4<=k<1<<39 and not k&3
    low = k&-k
    a = low.bit_length()-1
    s,j = 138-a,0
    k -= low
    while k:
        b = k.bit_length()-1
        j += ways(a,b-1,s)
        k -= 1<<b
        s -= b
    assert 0<=s*a<=13 and 0<=j<ways(a,38,138-a)
    return a,j


def read_data(z,name):
    return json.loads(z.read("MSE38/"+name+".json"))


def batches(z,build):
    records = [defaultdict(list),defaultdict(list)]
    tables = 0
    for file in z.namelist():
        if not file.startswith("MSE38/"):
            continue
        match = HISTORY.fullmatch(file[6:])
        if not match:
            continue
        tag = match[1]
        meta = read_data(z,tag)
        i = int(tag.startswith("indie"))
        cap = meta["cap"]
        assert meta["name"] in (("Fast","Stream","ChannelB"),("Indie","Rapid"))[i]
        assert 0<cap<=1<<58 and build[meta["name"]]["sha256"]==meta["hash"]
        seen = set()
        for line in z.read(file).decode("utf-8-sig").splitlines():
            k,rc,n,*aux = map(int,line.split())
            assert len(aux)==9 and min(aux)>=0 and rc in (0,1,2)
            assert 0<=n<=cap+1 and (rc==2)==(n==cap+1) and k not in seen
            seen.add(k)
            a,j = rank(k)
            assert meta["mode"]==(894 if a<14 else 1023-i)
            records[i][a,j].append((cap,k,rc,n,tag))
        assert meta["n"]==len(seen)
        assert meta["digest"]==sha256(str([(k,) for k in sorted(seen)]).encode()).hexdigest()
        tables += 1
    assert tables==43
    print("Matched",tables,"batch manifests and input lists by numerical mask.")
    return records


def small(z,i,a,n,build):
    name,lib,mode,cap = (("small","Zero",126,18000000),
                         ("independent","IndiePack",894,56000000))[i]
    meta = read_data(z,name+"/meta")
    assert (meta["lib"],meta["mode"],meta["cap"])==(lib,mode,cap)
    assert meta["hash"]==build[lib]["sha256"]
    pieces = {}
    with z.open(f"MSE38/{name}/a{a}.dat") as src:
        while head:=src.read(DAT.size):
            pos,count,size,total,*aux = DAT.unpack(head)
            assert pos not in pieces and 0<count<=2048 and pos+count<=n
            compressed = src.read(size)
            assert size==len(compressed)>0
            decoder = zlib.decompressobj()
            body = decoder.decompress(compressed)+decoder.flush()
            assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
            data = array("I",body)
            assert len(data)==count and max(data)<=cap+1 and sum(data)==total
            pieces[pos] = data
    cuts = set()
    costs = array("Q")
    for pos,block in sorted(pieces.items()):
        assert pos==len(costs)
        costs.extend(array("Q",block))
        if cap+1 in block:
            cuts.update(j for j,x in enumerate(block,pos) if x==cap+1)
    assert len(costs)==n
    return costs,cuts,len(pieces)


def first_hit(z,tag,k,v):
    # Limited decimal grammar for the old first-witness files.
    line = z.read("MSE38/"+tag+".witness").decode("utf-8-sig").strip()
    key,body = line.split(") ")
    assert key==f"({k}," and body[0]=="{" and body[-1]=="}"
    entries = [tuple(map(int,x.split(":"))) for x in body[1:-1].split(",")]
    coords = dict(entries)
    assert len(entries)==37 and sorted(coords)==list(range(2,39))
    assert [coords[i] for i in range(2,39)]==v


def full_run(z,build,i,k,tag,early):
    if i:
        name = "survivors"+POS[k]
        data = read_data(z,name)
        assert data==json.loads((HERE/(name+".json")).read_bytes())
    else:
        assert k==3800039424
        data = read_data(z,"directLeaves23")
        assert data["profiles"]==read_data(z,"survivors23")["profiles"][4:][::-1]
    assert (data["k"],data["mode"],data["ret"],data["cap"])==(k,1023-i,0,1<<58)
    assert build[("FastExhaust","Exhaust")[i]]["sha256"]==data["hash"]
    profiles = data["profiles"]
    assert 0<data["count"]==len(profiles)==len(set(map(tuple,profiles)))
    first_hit(z,tag,k,profiles[0])
    for row in profiles:
        assert len(row)==37 and all(type(x) is int and 0<=x<=138-s for s,x in enumerate(row,2))
        assert sum(1<<s for s,x in enumerate(row,2) if not x)==k
    n = data["metrics"][0]
    assert 0<=early<=n<=data["cap"] and len(data["metrics"])==10
    return n,profiles


def compare_replay(z,file,a,costs,profiles):
    # Compare individual counters, without a layer hash as intermediary.
    seen = {}
    vectors = set()
    with z.open(file) as raw:
        while head:=raw.read(RAW.size):
            pos,size,m,tag = RAW.unpack(head)
            assert pos not in seen and 0<size<=2048 and pos+size<=len(costs) and m<=10
            block = raw.read(8*size+VECTOR.size*m)
            assert len(block)==8*size+VECTOR.size*m
            assert sha256(head[:12]+block).digest()==tag
            assert block[:8*size]==costs[pos:pos+size].tobytes()
            seen[pos] = size
            for t in range(m):
                j,*row = VECTOR.unpack_from(block,8*size+VECTOR.size*t)
                k = sum(1<<s for s,x in enumerate(row,2) if not x)
                assert pos<=j<pos+size and rank(k)==(a,j)
                assert tuple(row) not in vectors
                vectors.add(tuple(row))
    index = 0
    for pos,size in sorted(seen.items()):
        assert pos==index
        index += size
    assert index==len(costs) and vectors==profiles
    return len(seen)


def resolve(z,build,i,a,n,rows,ref,stats):
    if a<14:
        costs,needed,blocks = small(z,i,a,n,build)
        stats["initial limits"] += len(needed)
        stats["initial blocks"] += blocks
    else:
        costs,needed,blocks = array("Q",[0])*n,range(n),0
    cuts = len(needed) if a<14 else 0
    hits = 0
    profiles = set()
    for j in needed:
        history = sorted(rows.pop((a,j)))
        assert history and len({r[1] for r in history})==1
        for before,after in zip(history,history[1:]):
            assert before[2]==2 and before[0]<after[0]
            cuts += 1
            stats["batch limits"] += 1
        cap,k,rc,events,tag = history[-1]
        assert rank(k)==(a,j) and rc in (0,1)
        if rc==1:
            events,vs = full_run(z,build,i,k,tag,events)
            profiles.update(map(tuple,vs))
            hits += 1
        costs[j] = events
    row = dict(blocks=blocks,cutoffs=cuts,positive=hits,open=0,events=sum(costs),
               sha256=sha256(costs).hexdigest())
    assert row==ref,(a,i,row,ref)
    stats.update({"roots":n,"hit roots":hits,"leaves":len(profiles),"events":row["events"]})
    return costs,profiles


def review(z):
    archived = read_data(z,"both-counts")
    build = read_data(z,"build_record")["binaries"]
    records = batches(z,build)
    # In the small layers only roots reaching a cutoff go to separate jobs.
    for index,folder in enumerate(("small","independent")):
        reported = set()
        for line in z.read(f"MSE38/{folder}/audit2_13.tsv").decode("utf-8-sig").splitlines():
            a,j,k,status = map(int,line.split())
            assert 2<=a<=13 and status==2 and rank(k)==(a,j)
            assert (a,j) not in reported
            reported.add((a,j))
        assert reported=={pair for pair in records[index] if pair[0]<14}
    print("Checked the ranks of all small-root retries using subset counts.")
    reports = [Counter(),Counter()]
    replay = {}
    for name in z.namelist():
        m = re.fullmatch(r"MSE38/whole/a\d\d-\d\d/(\d+)\.raw",name)
        if m:
            a = int(m[1])
            assert a not in replay
            replay[a] = name
    assert set(replay)==set(range(2,39))
    comparisons = 0
    for a in range(2,39):
        n = ways(a,38,138-a)
        layer = archived["layers"][str(a)]
        assert n==layer["roots"]
        for i,key in enumerate(("primary","independent")):
            costs,profiles = resolve(z,build,i,a,n,records[i],layer[key],reports[i])
            if i:
                comparisons += compare_replay(z,replay[a],a,costs,profiles)
            del costs
    assert not any(records)
    expected = [(5049,2941,1,2,4629547316762),(887,10,4,10,5561642557236)]
    for name,r,want in zip(("Earlier search","Projection"),reports,expected,strict=True):
        x,y,h,m,e = want
        assert r["roots"]==9700595 and r["hit roots"]==h and r["leaves"]==m
        assert (r["initial limits"],r["batch limits"],r["events"])==(x,y,e)
        print(name,r["initial blocks"],"initial blocks,",x,"initial limits,",y,"further limits.")
        print(f"{name} had {r['roots']} completed inputs, {h} exhaustive rerun(s) after a first hit, {m} output rows and {e} events.")
    assert archived["roots"]==9700595 and archived["open"]==[0,0]
    assert archived["discarded_cutoffs"]==[7990,897] and comparisons==30615
    assert archived["events"]==[r["events"] for r in reports]
    print("Resolved every stopped input. No duplicate or missing final decision.")
    print("Matched the 12-part replay counter by counter across",comparisons,"blocks and all ten rows.")
    print("This tests the records. It does not repeat the search.")


def main():
    if not __debug__ or sys.byteorder!="little" or array("Q").itemsize!=8 or array("I").itemsize!=4:
        raise RuntimeError("Use little-endian Python with assertions and 32/64-bit unsigned arrays")
    p = ArgumentParser(description=__doc__)
    p.add_argument("archive",type=Path)
    path = p.parse_args().archive
    assert path.stat().st_size==42290630
    data = path.read_bytes()
    assert sha256(data).hexdigest()==TARGET
    with ZipFile(io.BytesIO(data)) as z:
        assert len(z.namelist())==len(set(z.namelist()))==798
        review(z)


if __name__=="__main__":
    main()
