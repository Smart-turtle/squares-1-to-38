"""Check the published evidence for the 38-square problem offline.

Python 3.10+, 64-bit little endian. Run in an unmodified source checkout.
All modes stop on a failed check. None rerun the multi-trillion event proof.
"""
from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
SOLVER = "8d05d9499cb2bc4874cffbebbe59eae19e2ac5b00c0ace4ed0654f07dcbd37fd"
ARCHIVE = "47a50c9b6fb756035def62a30a2ffb4a8d795786102c82b5d1a7606c1defaa52"
LOGS = {
    "checkHand":"checkHand.log", "touch38":"touchCases.log",
    "prefixProof":"prefixProof.log", "checkLow38":"records/low38.log",
    "checkFirst38":"records/first38.log", "checkSecond38":"records/second38.log",
    "checkSmall38":"records/small38.log", "checkSmallSecond38":"records/smallSecond38.log",
    "checkRecursion38":"records/recursion.log", "checkArchive38":"records/archive38.log",
    "checkResults":"records/comparison.log",
}


def run(name,*args):
    """Execute a local script in an isolated interpreter and check its output."""
    print("Checking",name,flush=True)
    cmd = [sys.executable,"-I","-S","-B","-X","utf8",name+".py",*args]
    ret = subprocess.run(cmd,cwd=HERE,stdout=subprocess.PIPE)
    got = ret.stdout.decode("utf-8").splitlines()
    if ret.returncode:
        print("\n".join(got[-8:]),file=sys.stderr)
        raise RuntimeError(f"{name} exited with status {ret.returncode}")
    log = HERE/LOGS.get(name,"records/"+name+".log")
    expected = log.read_text(encoding="utf-8").splitlines()
    if name=="checkSmallRun38":
        # No second set of binary files is included in the repository.
        assert expected[-1] == "All individual counters agree in the two binary runs."
        expected[-1] = "Transcript check only. No binary files read."
    if name=="checkCensus38" and not args:
        expected = [s for s in expected if not s.startswith(
            ("Retained events in the archived run","Retained counters SHA-256"))]
    if got!=expected:
        for i,(a,b) in enumerate(zip(got,expected),1):
            if a!=b:
                raise ValueError(f"{name}, line {i}\nObserved {a}\nExpected {b}")
        raise ValueError(f"{name} wrote {len(got)} lines, expected {len(expected)}")
    return 1


def from_zip(data):
    # Only the immutable ZIP is accepted. Copy just the records and three
    # inputs for the geometry check into private temporary storage.
    with TemporaryDirectory(prefix="verify38_") as tmp:
        root = Path(tmp)
        with ZipFile(BytesIO(data)) as z:
            allowed = {"MSE38/"+name for name in ("FastExhaust.cpp","Geo.inc","directLeaves23.json")}
            pattern = r"MSE38/whole/(?:a\d\d-\d\d(?:\.log|/(?:\d+\.raw|[\w-]+\.json))|[\w-]+\.json)"
            names = [n for n in z.namelist() if n in allowed or re.fullmatch(pattern,n)]
            assert len(names)==len(set(names))==65 and allowed.issubset(names)
            for name in names:
                path = root/name
                path.parent.mkdir(exist_ok=True,parents=True)
                with path.open("xb") as f:
                    f.write(z.read(name))
        folder = root/"MSE38"
        n = run("checkResults",folder/"whole")
        n += run("checkCensus38",folder/"whole")
        n += run("checkGeometry38",folder,"--saved")
        return n


def main():
    if not __debug__ or sys.version_info < (3,10) or sys.maxsize < 2**32 or sys.byteorder!="little":
        raise RuntimeError("Use Python 3.10 or later, 64-bit little endian, with assertions enabled")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--zip",type=Path,help="original v1.0.0 MSE-2049089-grid-1218-unified.zip")
    ap.add_argument("--compile",action="store_true",help="also exercise C++ pruning and branch generation")
    args = ap.parse_args()
    if sha256((HERE/"prove38.py").read_bytes()).hexdigest()!=SOLVER:
        raise ValueError("Projection source hash mismatch")
    n = 0
    if args.zip:
        path = args.zip.resolve(strict=True)
        if path.stat().st_size!=42290630:
            raise ValueError("Expected the original 42,290,630-byte ZIP")
        data = path.read_bytes()
        if sha256(data).hexdigest()!=ARCHIVE:
            raise ValueError("Supplementary archive SHA-256 mismatch")
        n += run("checkArchive38",path)
        n += run("checkRetries38",path)
        n += from_zip(data)
    for script in ("checkPaper38","quick38","checkHand","prefixProof","touch38","checkGeneric38",
                   "checkLow38","checkSmallRun38","checkDelay","checkSplit38"):
        n += run(script)
    if not args.zip:
        n += run("checkCensus38")
    if args.compile:
        for script in ("checkPredicates38","checkRecursion38","checkFirst38","checkSecond38",
                       "checkSmall38","checkSmallSecond38","checkPinned"):
            n += run(script)
        n += run("checkStrip38","--replay")
    print("Completed",n,"checks. All requested comparisons matched.")
    print("Construction and ten listed projections checked.")
    if args.zip:
        print("Read 37 layers and resolved cutoffs for both runs. Matched 9,700,595 projection counters and ten vectors.")
    if args.compile:
        print("Compiled and checked pruning rules, small instances, early decisions and strip cases.")
    print("This review does not compile Lean or establish that no projection is missing.")
    print("For a fresh exhaustive search see README.md, Reproduce the results.")


if __name__ == "__main__":
    main()
