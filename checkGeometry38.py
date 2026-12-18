"""Recompute the two leaves of the earlier search, with a control.

Supply an extracted MSE38 directory from the v1.0.0 archive. Only two
verified C++ files are compiled. No archived binary is loaded. The saved
JSON result is read after the computation, for comparison only.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
import ctypes as c
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile

if not __debug__ or sys.byteorder != "little" or c.sizeof(c.c_void_p) != 8:
    raise RuntimeError("Use 64-bit little-endian Python with assertions")
HERE = Path(__file__).resolve().parent
HASHES = {
    "FastExhaust.cpp":"7b5fbbf1fde7ba849775b9d926825ad3807e9c9bfb193d062511f85c43595f27",
    "Geo.inc":"75478d20224277a4630e77f71fec34fd76b1b757ccab9c5925bcc8204282af88",
    "directLeaves23.json":"1c15335cbc09a54f487b0ec7ee3522371f616e0df1141b56df3c4c4365b4c923",
}
MASK = sum(1<<s for s in (23,25,29,30,31))
assert MASK == 3800039424
SAVED = "450c9504344f32f52b4970615bfdee950890bc6b8689ad1ac59270b66f57bc7a"
I,U,L = c.c_int32,c.c_uint64,c.c_int64


def checked(folder,name):
    data = (folder/name).read_bytes()
    assert sha256(data).hexdigest()==HASHES[name],name
    return data


@contextmanager
def build(folder,compiler):
    with tempfile.TemporaryDirectory(prefix="geometry38_") as tmp:
        root = Path(tmp)
        for name in ("FastExhaust.cpp","Geo.inc"):
            src = checked(folder,name)
            if os.name != "nt" and name=="Geo.inc":
                old = b'extern "C" __declspec(dllexport)'
                assert src.count(old)==1
                src = src.replace(old,b'extern "C"')
            (root/name).write_bytes(src)
        compiler = compiler or os.environ.get("CXX") or shutil.which("clang++") or shutil.which("g++")
        if not compiler:
            raise RuntimeError("Set CXX to a C++20 compiler")
        flags = ["-std=c++20","-O3","-shared","-fno-exceptions","-fno-rtti"]
        if os.name!="nt":
            flags += ["-fPIC"]
        dll = root/("geo.dll" if os.name=="nt" else "geo.so")
        print(subprocess.check_output([compiler,"--version"],text=True).splitlines()[0],*flags,flush=True)
        subprocess.run([compiler,*flags,"FastExhaust.cpp","-o",str(dll)],cwd=root,check=True)
        lib = c.CDLL(str(dll))
        try:
            lib.initialize12.argtypes = []
            lib.initialize12.restype = None
            lib.initialize12()
            ptr = c.POINTER
            lib.exhaust.argtypes = [ptr(I),I,ptr(I),ptr(U),I,L,I,I,I,U,I,ptr(L),ptr(I)]
            lib.exhaust.restype = I
            yield lib
        finally:
            if sys.platform=="win32":
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)


def run(lib,mode,cap=1<<58):
    size = 2048
    out,count,stats = (I*(37*size))(),I(),(L*10)()
    rc = lib.exhaust(out,size,c.byref(count),(U*1)(MASK),1,cap,mode,
                     138,138,(1<<39)-4,13,stats,(I*64)())
    if cap < 1<<58:
        assert rc==2 and stats[0]==cap+1
        return
    assert rc==0 and 0<=count.value<=size and stats[0]<=cap
    profiles = [list(out[37*i:37*(i+1)]) for i in range(count.value)]
    assert len(set(map(tuple,profiles)))==len(profiles)
    assert all(sum(1<<s for s,t in enumerate(v,2) if t==0)==MASK for v in profiles)
    print("Completed",mode,"events",stats[0],"leaves",count.value,flush=True)
    return dict(mode=mode,ret=rc,k=MASK,cap=cap,count=count.value,metrics=list(stats),profiles=profiles)


def compare(rows,folder):
    ref = json.loads(checked(folder,"directLeaves23.json"))
    src = json.loads((HERE/"survivors23.json").read_bytes())
    assert ref["k"]==src["k"]==MASK and ref["count"]==2 and src["count"]==6
    assert ref["profiles"]==src["profiles"][4:][::-1]
    assert rows[0]["mode"]==1023
    assert [v["mode"] for v in rows] in ([1023],[1023,1022])
    for item in rows:
        assert set(item)=={"mode","ret","k","cap","count","metrics","profiles"}
        assert (item["ret"],item["k"],item["cap"])==(0,MASK,1<<58)
        assert item["count"]==len(item["profiles"]) and len(item["metrics"])==10
        if item["mode"]==1023:
            assert all(value==ref[key] for key,value in item.items())
            assert item["metrics"][0]==9163460648
            print("All ten counters and both output rows match the archived geometric run.")
        else:
            assert item["mode"]==1022
            assert item["metrics"]==[10907444087,0,0,0,0,6035228200,1386240,405616189,139351870,196237729]
            assert item["profiles"]==src["profiles"][::-1]
            print("Turning off the early geometry check recovers all six projection rows.")
    print("Indices in survivors23.json, numbering from one",
          *[src["profiles"].index(v)+1 for v in ref["profiles"]])
    paper = runpy.run_path(str(HERE/"checkPaper38.py"))
    tables = paper["tables"]((HERE/"paper"/"main.tex").read_text(encoding="utf-8"))
    groups = paper["vectors"](tables[2],tables[3],True)
    paper["forced"](tables[4],groups)
    print("The two geometric leaves are 23a.2 and 23a.1. Neither can give a packing.")
    print("One root only. The rest of the enumeration is separate.")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("archive",type=Path,help="directory containing FastExhaust.cpp and Geo.inc")
    ap.add_argument("--compiler")
    ap.add_argument("--control",action="store_true",help="also disable early geometry, in a second worker")
    ap.add_argument("--saved",action="store_true",help="check saved data only, no compiler")
    ap.add_argument("--out",type=Path,help="new output file for a fresh computation")
    args = ap.parse_args()
    if args.saved:
        assert not args.control and not args.out
        print("Saved data check only.")
        for name in HASHES:
            checked(args.archive,name)
        data = (HERE/"records"/"geometry38.json").read_bytes()
        assert sha256(data).hexdigest()==SAVED
        rows = json.loads(data)
        assert [v["mode"] for v in rows] == [1023,1022]
    else:
        if args.out:
            assert not args.out.exists()
        modes = [1023,1022] if args.control else [1023]
        with build(args.archive,args.compiler) as lib:
            for mode in modes:
                run(lib,mode,10000)
            print("Cutoff tests passed. Starting the complete root.",flush=True)
            with ThreadPoolExecutor(max_workers=len(modes)) as pool:
                rows = list(pool.map(lambda mode:run(lib,mode),modes))
    compare(rows,args.archive)
    if args.out:
        with args.out.open("x",encoding="utf-8",newline="\n") as f:
            f.write(json.dumps(rows,separators=(",",":"),sort_keys=True)+"\n")


if __name__=="__main__":
    main()
