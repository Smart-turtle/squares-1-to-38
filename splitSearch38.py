"""Recompute a root with minimum at least 14 by splitting its first event.

Python 3.10+, 64-bit little endian. Default build uses Clang with traps
for undefined behaviour. Use --plain for a regular generic Clang/GCC build.
All numerical search data is generated before comparison to saved results.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
import ctypes
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
first = runpy.run_path(str(HERE/"checkFirst38.py"))
pr = first["pr"]
I,U,L = (pr[i] for i in ("I","U","L"))
OPTIONS = ["-std=c++20","-O3","-fno-exceptions","-fno-rtti","-shared",
           "-fsanitize=undefined","-fsanitize-trap=all"]


def branches(A):
    if not first["corners"](A):
        return []
    a = A[0]
    return sorted(first["bits"](B) for B in first["choices"](a)
                  if (a-sum(B))*min((A[1]-a,*B)) <= 13)


@contextmanager
def engine(compiler,plain):
    with tempfile.TemporaryDirectory(prefix="square38_") as temp:
        folder = Path(temp)
        if plain:
            lib,opts = pr["build"](folder,SimpleNamespace(compiler=compiler,generic=True))
            ver = "generic"
        else:
            cc = compiler or os.getenv("CXX") or shutil.which("clang++")
            if not cc:
                raise RuntimeError("Specify Clang via --compiler or CXX")
            ver = subprocess.check_output([cc,"--version"],text=True).splitlines()[0]
            if "clang" not in ver.lower():
                raise RuntimeError("Use Clang, or --plain for other compilers")
            src = folder/"search.cpp"
            src.write_bytes(pr["cpp"].encode("ascii"))
            dll = folder/("search.dll" if os.name=="nt" else "search.so")
            opts = OPTIONS + ([] if os.name=="nt" else ["-fPIC"])
            subprocess.run([cc,*opts,str(src),"-o",str(dll)],check=True)
            lib = ctypes.CDLL(str(dll))
            lib.initialize12.argtypes = []
            lib.initialize12.restype = None
            lib.initialize12()
            ptr = ctypes.POINTER
            lib.exhaust.argtypes = [ptr(I),I,ptr(I),ptr(U),I,L,I,I,I,U,I,ptr(L),ptr(I)]
            lib.exhaust.restype = I
        try:
            yield lib,ver,opts
        finally:
            if sys.platform == "win32":
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)


def run(lib,root,second):
    path = [root] if second is None else [root,second]
    n,vs = pr["exhaust"](lib,path)
    assert n >= 1
    return [second,n-1,[list(v) for v in sorted(vs)]]


def combine(A,root,rec):
    # Every run charges the common first event. Keep exactly one copy.
    assert rec["program"] == first["HASH"] and rec["root"] == root
    assert tuple(rec["sides"]) == A and first["bits"](A) == root
    groups = branches(A) or [None]
    rows = rec["rows"]
    assert [row[0] for row in rows] == groups
    total,vs = 1,[]
    for group,cost,outputs in rows:
        assert type(cost) is int and 0 <= cost < pr["LIMIT"]
        assert type(outputs) is list and outputs == sorted(outputs)
        if group is None:
            assert cost == 0 and outputs == []
        total += cost
        for v in outputs:
            assert len(v) == 37 and all(type(x) is int for x in v)
            pr["validate"](root,v)
            assert min(t for t in v if t > 0) == A[0]
            assert sum(1 << s for s,t in enumerate(v,2) if t == A[0]) == group
            assert not pr["compatible"](tuple(pr["sections"](v)))
            vs.append(tuple(v))
    assert len(set(vs)) == len(vs)
    return total,sorted(vs)


def second_groups(A,second):
    # A starts at zero. B starts at a. The next ending u is no later
    # than A[1], and the following ending is no later than A[2] <= 38.
    a = A[0]
    B = tuple(s for s in range(2,a) if second >> s & 1)
    assert B and first["bits"](B) == second
    dates = [(s,s) for s in A[1:]]+[(a+s,s) for s in B]
    u = min(end for end,s in dates)
    delay = min(end-u for end,s in dates if end > u)
    q = a-sum(B)
    space = q + sum(s for end,s in dates if end == u)
    budget = 13-q*(u-a)
    assert 0 <= q and 0 <= budget <= 13 and u+delay <= 38
    stock = tuple(s for s in range(2,39) if s not in A and s not in B and s <= space)

    def choose(i,free,dt,mask):
        if free*dt <= budget:
            yield mask
        for j in range(i,len(stock)):
            s = stock[j]
            if s > free:
                break
            yield from choose(j+1,free-s,min(dt,s),mask+(1 << s))
    yield from choose(0,space,delay,0)


def refined(lib,root,A,groups,threads):
    from concurrent.futures import FIRST_COMPLETED, wait
    from struct import pack

    assert groups != [None]
    totals,outputs,base,children = {},{}, {},{}
    for b in groups:
        # Asking to reuse A is guaranteed to fail before the third group
        # can be started. This measures exactly the shared prefix.
        n,v = pr["exhaust"](lib,[root,b,root])
        assert n in (1,2) and not v
        base[b] = n
        totals[b] = n-1
        outputs[b] = []
        children[b] = {}
    def jobs():
        for b in reversed(groups):
            if base[b] == 2:
                for c in sorted(second_groups(A,b),reverse=True):
                    yield b,c
    it = iter(jobs())
    tick = time.monotonic()
    calls = 0
    pending = {}
    with ThreadPoolExecutor(max_workers=threads) as pool:
        while True:
            while len(pending) < 8*threads:
                job = next(it,None)
                if job is None:
                    break
                b,c = job
                pending[pool.submit(pr["exhaust"],lib,[root,b,c])] = job
            if not pending:
                break
            done,_ = wait(pending,return_when=FIRST_COMPLETED)
            for f in done:
                b,c = pending.pop(f)
                n,vs = f.result()
                assert n >= base[b] and c not in children[b]
                children[b][c] = n-base[b]
                totals[b] += n-base[b]
                outputs[b].extend(list(v) for v in vs)
                calls += 1
            if time.monotonic()-tick >= 60:
                print("Refined",calls,"calls",sum(totals.values()),"suffix events",flush=True)
                tick = time.monotonic()
    digest = sha256()
    for b in groups:
        digest.update(pack("<QQ",b,base[b]))
        assert sorted(children[b]) == (sorted(second_groups(A,b)) if base[b]==2 else [])
        for c,n in sorted(children[b].items()):
            digest.update(pack("<QQ",c,n))
    print("Refined",calls,"calls",sum(totals.values()),"suffix events",digest.hexdigest(),flush=True)
    return [[b,totals[b],sorted(outputs[b])] for b in groups]


def recompute(root,A,args):
    groups = branches(A) or [None]
    print("Root",root,"sides",*A,"calls",len(groups),flush=True)
    start = time.monotonic()
    with engine(args.compiler,args.plain) as (lib,version,flags):
        print(version,*flags,flush=True)
        rows = refined(lib,root,A,groups,args.threads) if args.refine else []
        if not args.refine:
            with ThreadPoolExecutor(max_workers=args.threads) as pool:
                futures = [pool.submit(run,lib,root,b) for b in reversed(groups)]
                for task in as_completed(futures):
                    rows.append(task.result())
                    if len(rows)%20 == 0 or len(rows)==len(groups):
                        print(len(rows),"of",len(groups),"suffix events",sum(r[1] for r in rows),
                              "seconds",round(time.monotonic()-start,2),flush=True)
    data = dict(program=first["HASH"],compiler=version,flags=flags,
                root=root,sides=list(A),rows=sorted(rows))
    return data


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("root",type=int)
    ap.add_argument("--compiler")
    ap.add_argument("--plain",action="store_true")
    ap.add_argument("--refine",action="store_true",help="also partition the second event")
    ap.add_argument("--threads",type=int,default=4)
    ap.add_argument("--out",type=Path,required=True,help="path of new JSON result")
    args = ap.parse_args()
    assert args.threads > 0 and not args.out.exists()
    a = pr["minimum"](args.root)
    assert a >= 14
    A = tuple(s for s in range(2,39) if args.root >> s & 1)
    assert sum(A) == 138
    data = recompute(args.root,A,args)
    total,vs = combine(A,args.root,data)
    body = (json.dumps(data,sort_keys=True,separators=(",",":"))+"\n").encode("ascii")
    with args.out.open("xb") as f:
        f.write(body)
    print("Root",args.root,"events",total,"vectors",len(vs))
    print("Result SHA-256",sha256(body).hexdigest())


if __name__ == "__main__":
    main()
