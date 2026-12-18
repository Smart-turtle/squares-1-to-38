"""Recompile Census38.lean in bounded-size pieces. No cached project oleans.

Use 'lake env python -I -S -B -X utf8 buildCensus38.py' in a project with
the pinned Mathlib, or supply the equivalent LEAN_PATH and --lean manually.
No network access is needed once Lean and Mathlib are installed.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

if not __debug__:
    raise RuntimeError("Enable assertions")

ENDS = (16,39,62,84,105,126,147,169,190,213,233,253,274,294,314,334,354,376,
        402,426,453,485,505,542,576,607,648,694,746,775,796,816,836,856,
        876,896,916,939,964,992,1024,1070,1100)
CORE = "PackAuditCore38"
FINAL = "PackAuditFinal38"
HERE = Path(__file__).resolve().parent
SRC = HERE/"lean"/"Census38.lean"
FLAGS = ["--trust=0","-j1","-DElab.async=false","-M7600"]


def split(source):
    # Remove no declarations. Repeat only the namespace, open and options.
    t = source.index("namespace Short18\n")
    a = source.index("def input0 : List Entry", t)
    b = source.index("def N0_1 := N0_0", a)
    header = source[t:a]
    base = source[:t]
    assert "end Fresh38" in base and source.count("namespace Short18\n") == 1
    locations = [source.index(f"def input{i} : List Entry", a) for i in range(1101)]
    assert locations == sorted(locations)
    parts, bodies = {}, []
    start = a
    for n,stop in enumerate(ENDS):
        end = locations[stop+1] if stop < 1100 else b
        body = source[start:end]
        assert body.rstrip().endswith("Fresh38.bundle (by decide +kernel) (by decide +kernel)")
        bodies.append(body)
        parts[f"PackAudit38Part{n:02d}"] = f"import {CORE}\n\n"+header+body+"end Short18\n"
        start = end
    assert base+header+"".join(bodies)+source[b:] == source
    imports = "".join("import "+n+"\n" for n in parts)
    tail = imports+"\n"+header+source[b:]
    return base,parts,tail


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean",default="lean",help="executable, preferably an absolute path")
    ap.add_argument("--jobs",type=int,default=1)
    ap.add_argument("--out",type=Path,help="new directory for axiom reports and timings")
    ap.add_argument("--temp",type=Path,help="parent directory for temporary objects")
    args = ap.parse_args()
    assert args.jobs > 0
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
    src = SRC.read_bytes()
    base,parts,tail = split(src.decode("utf-8"))
    version = subprocess.check_output([args.lean,"--version"],text=True).strip()
    assert "version 4.33.1" in version
    print(version,flush=True)
    print("Census38.lean SHA-256",sha256(src).hexdigest(),flush=True)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(dir=args.temp,prefix="pack38_") as root:
        dest = Path(root).resolve()
        env = dict(os.environ)
        dirs = [Path(p).resolve() for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join(map(str,[dest,*dirs]))
        def build(item):
            name,body = item
            path = dest/(name+".lean")
            content = body.encode("utf-8")
            path.write_bytes(content)
            tick = time.monotonic()
            p = subprocess.run([args.lean,*FLAGS,"-o",name+".olean",path.name],
                               env=env,cwd=dest,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            elapsed = round(time.monotonic()-tick,2)
            text = p.stdout.decode("utf-8",errors="replace").replace("\r\n","\n")
            if p.returncode or not (dest/(name+".olean")).is_file():
                raise RuntimeError((name,p.returncode,text[-2400:]))
            if name in parts and text.strip():
                raise RuntimeError((name,text[-1800:]))
            print(name,elapsed,"s",flush=True)
            return dict(name=name,seconds=elapsed,source=sha256(content).hexdigest(),
                        exit_code=p.returncode),text
        reports = [build((CORE,base))]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            reports.extend(pool.map(build,parts.items()))
        reports.append(build((FINAL,tail)))
    log = "".join(t for rec,t in reports).encode("utf-8")
    lines = log.decode("utf-8").splitlines()
    assert len(lines) == 615 and len({line.split("'")[1] for line in lines}) == 615
    for line in lines:
        if "does not depend on any axioms" in line:
            continue
        assert set(line.split("depends on axioms: [")[1].strip("]").split(", ")) <= {
            "propext","Classical.choice","Quot.sound"}
    expected = HERE/"records"/"Census38.log"
    if expected.exists():
        assert sorted(lines) == sorted(expected.read_text(encoding="utf-8").splitlines())
    elapsed = round(time.monotonic()-start,2)
    data = dict(lean=version,options=FLAGS,source=sha256(src).hexdigest(),
                output=sha256(log).hexdigest(),jobs=args.jobs,seconds=elapsed,
                modules=[r for r,t in reports])
    if args.out:
        (args.out/"Census38.log").write_bytes(log)
        (args.out/"split38.json").write_text(json.dumps(data,indent=2)+"\n",
                                             encoding="utf-8",newline="\n")
    print("Checked",len(reports),"modules and",len(lines),"axiom reports in",elapsed,"seconds.")


if __name__ == "__main__":
    main()
