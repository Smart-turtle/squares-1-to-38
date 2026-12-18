"""Audit the browser examples and reproduce the embedded WebAssembly.

The default check recompiles the native solver and compares all ten cases.
Add --out fresh.html to compile a replacement module with Clang and LLD.
The new file retains the original HTML, script and inputs.
"""
from argparse import ArgumentParser
from base64 import b64encode,b64decode
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
import ctypes
import json
import os
import re
import runpy
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
SOURCE = HERE/"prove38.py"
ORIGINAL = "8d05d9499cb2bc4874cffbebbe59eae19e2ac5b00c0ace4ed0654f07dcbd37fd"
assert sha256(SOURCE.read_bytes()).hexdigest() == ORIGINAL
solver = runpy.run_path(str(SOURCE))
I, U, L = (solver[k] for k in ("I","U","L"))
BRIDGE = r"""
static int table[37*256],count;
static Word path38[40];
static N record38[10];
static int spare[64];
API int collect38(Word root,int n,N budget){
  path38[0]=root;
  if(n<1 || n>38 || !root || budget<1)return -99;
  return exhaust(table,256,&count,path38,n,budget,lsb(root)<14?894:1022,
                 138,138,(1ull<<39)-4,13,record38,spare);
}
API int pathptr(){return int((unsigned long)path38);}
API int dataptr(){return int((unsigned long)table);}
API int result38(){return count;}
API int statptr(){return int((unsigned long)record38);}

// Two compiler support routines for variable shifts, using two 64-bit halves.
struct Pair38 { Word low,high; };
static_assert(sizeof(Pair38)==sizeof(Grid));
API Grid __ashlti3(Grid x,int k){
  if(!k)return x;
  Pair38 a=__builtin_bit_cast(Pair38,x);
  Pair38 b=k<64 ? Pair38{a.low<<k,(a.high<<k)|(a.low>>(64-k))}
                : Pair38{0,a.low<<(k-64)};
  return __builtin_bit_cast(Grid,b);
}
API Grid __lshrti3(Grid x,int k){
  if(!k)return x;
  Pair38 a=__builtin_bit_cast(Pair38,x);
  Pair38 b=k<64 ? Pair38{(a.low>>k)|(a.high<<(64-k)),a.high>>k}
                : Pair38{a.high>>(k-64),0};
  return __builtin_bit_cast(Grid,b);
}
API void shift38(int k){
  Pair38 p={path38[0],path38[1]};
  Grid v=__builtin_bit_cast(Grid,p);
  Pair38 b=__builtin_bit_cast(Pair38,__ashlti3(v,k));
  Pair38 c=__builtin_bit_cast(Pair38,__lshrti3(v,k));
  path38[2]=b.low;path38[3]=b.high;path38[4]=c.low;path38[5]=c.high;
}
"""
FLAGS = ["--target=wasm32","-std=c++20","-O3","-fno-rtti","-fno-exceptions",
         "-ffreestanding","-nostdlib","-mbulk-memory","-c","verify.cpp","-o","verify.o"]
EXPORTS = ["initialize12","collect38","pathptr","dataptr","result38","statptr","shift38"]
LINK = ["verify.o","--no-entry","--strip-all","--export-memory","-z","stack-size=1048576",
        *["--export="+name for name in EXPORTS],"-o","verify.wasm"]


def native(lib,path):
    rows = (I*(37*256))()
    n,metrics = I(),(L*10)()
    a = solver["minimum"](path[0])
    rc = lib.exhaust(rows,256,ctypes.byref(n),(U*len(path))(*path),len(path),
                     20_000_000,1022 if a >= 14 else 894,138,138,solver["FULL"],
                     13,metrics,(I*64)())
    assert rc == 0
    vs = sorted(list(rows[j:j+37]) for j in range(0,n.value*37,37))
    return list(metrics),vs


def path_of(z):
    at = dict(enumerate(z,2))
    dates = sorted({0} | {t+s for s,t in at.items() if t+s <= max(z)})
    assert set(z) <= set(dates)
    return [sum(1<<s for s,t in at.items() if t == j) for j in dates]


def verify(lib,samples):
    known = []
    for label in ["17","21A","23","29A"]:
        obj = json.loads((HERE/("survivors"+label+".json")).read_bytes())
        known.extend(obj["profiles"])
    assert len(samples) == len(known) == 10
    assert [len(row["path"]) for row in samples] == [6,6,5,3,3,6,1,1,1,1]
    assert len({tuple(row["path"]) for row in samples}) == 10
    found = []
    total = 0
    for row in samples:
        path = row["path"]
        metrics,vs = native(lib,path)
        expected = sorted(z for z in known if path_of(z)[:len(path)] == path)
        assert vs == expected
        assert metrics == row["metrics"] and len(vs) == row["n"]
        assert sha256(b"".join(bytes(z) for z in vs)).hexdigest() == row["hash"]
        assert bool(vs) == (len(path)>1)
        total += metrics[0]
        print(path[0],len(path),metrics[0],len(vs))
        for z in vs:
            solver["validate"](path[0],z)
            assert not solver["compatible"](tuple(solver["sections"](z)))
            found.append(z)
    assert total == 28271357 and sorted(found) == sorted(known)
    print("Ten cases,",total,"events, ten known vectors, no compatible tiling.")


def compile_module(folder,cc,ld):
    (folder/"verify.cpp").write_bytes((solver["cpp"]+BRIDGE).encode("ascii"))
    subprocess.run([cc,*FLAGS],cwd=folder,check=True)
    args = ["-flavor","wasm"] if Path(ld).stem == "lld" else []
    subprocess.run([ld,*args,*LINK],cwd=folder,check=True)
    return (folder/"verify.wasm").read_bytes()


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,help="new file for a locally compiled page")
    ap.add_argument("--cc",default=os.getenv("CXX") or "clang++")
    ap.add_argument("--ld",default="wasm-ld")
    args = ap.parse_args()
    template = (HERE/"replay38.html").read_text(encoding="utf-8")
    payload, = re.findall(r'<script type="application/octet-stream" id="module38">([^<]+)</script>',template)
    raw, = re.findall(r'<script type="application/json" id="samples38">([^<]+)</script>',template)
    binary = b64decode(payload,validate=True)
    digest = sha256(binary).hexdigest()
    assert digest == "d3bf2b4b17b33346060df154c7a924f868656c6b904c34c4463018fcfa6df153"
    assert template.count(digest) == template.count(payload) == 1
    print("Published WebAssembly SHA-256",digest)
    print("Root mask, prefix groups, events, outputs")
    with tempfile.TemporaryDirectory(prefix="replay38_") as tmp:
        folder = Path(tmp)
        lib,_ = solver["build"](folder,SimpleNamespace(compiler=None,generic=True))
        try:
            verify(lib,json.loads(raw))
        finally:
            if sys.platform == "win32":
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)
        if args.out is not None:
            new = compile_module(folder,args.cc,args.ld)
            fresh = sha256(new).hexdigest()
            print("Rebuilt WebAssembly SHA-256",fresh)
            print("Byte-identical module",new == binary)
            modified = template.replace(payload,b64encode(new).decode("ascii")).replace(digest,fresh)
            with args.out.open("x",encoding="utf-8",newline="\n") as f:
                f.write(modified)


if __name__ == "__main__":
    main()
