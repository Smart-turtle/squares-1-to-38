"""Compute the directory identifier of the unpacked evidence from its ZIP."""
import hashlib
import zipfile
import argparse
from pathlib import Path
from collections import Counter

if not __debug__:
    raise RuntimeError('Enable assertions')


def gitid(kind, data):
    return hashlib.sha1(kind+b" "+str(len(data)).encode()+b"\0"+data).digest()


def tree(node):
    entries = []
    for name,item in node.items():
        label = name.encode("utf-8")
        if isinstance(item, dict):
            perm,digest,key = b"40000",tree(item),label+b"/"
        else:
            perm,digest = item
            key = label
        entries.append((key, perm+b" "+label+b"\0"+digest))
    return gitid(b"tree",b"".join(payload for key,payload in sorted(entries)))


def content(file):
    full = {}
    cnt = Counter()
    with zipfile.ZipFile(file) as z:
        for entry in z.infolist():
            assert not entry.is_dir()
            path = entry.filename.split("/")
            assert all(n and n not in (".","..") and "\\" not in n for n in path)
            node = full
            for item in path[:-1]:
                node = node.setdefault(item,{})
            assert path[-1] not in node
            perm = b"100755" if entry.external_attr >> 16 & 0o111 else b"100644"
            body = z.read(entry)
            node[path[-1]] = (perm,gitid(b"blob",body))
            cnt[perm.decode()] += 1
    return full,cnt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zip",type=Path)
    args = parser.parse_args()
    assert args.zip.stat().st_size == 42290630
    digest = hashlib.sha256(args.zip.read_bytes()).hexdigest()
    assert digest == "47a50c9b6fb756035def62a30a2ffb4a8d795786102c82b5d1a7606c1defaa52"
    print("ZIP SHA-256",digest)
    node,counts = content(args.zip)
    assert counts == Counter({"100644":798})
    assert list(node) == ["MSE38"]
    root = tree(node)
    assert root.hex() == "fd60d08f3825021e95dd8a7e3b449d1224878446"
    inner = tree(node["MSE38"])
    assert inner.hex() == "b8cad9a01a2f5b908386c3e845f698cd368e7fd4"
    program = node["MSE38"]["prove38.py"][1]
    assert program.hex() == "af75b5e3b5b9537cc82dc766270c7fc6046f5b98"
    assert program == gitid(b"blob",(Path(__file__).resolve().parent/"prove38.py").read_bytes())
    # The snapshot points straight to one directory, with branch name HEAD.
    snapshot = gitid(b"snapshot",b"directory HEAD\0" + b"20:" + root)
    assert snapshot.hex() == "480ec00bec22b4261b6b20d965f25c5eda06e5ff"
    print("Snapshot            swh:1:snp:"+snapshot.hex())
    print("Root directory      swh:1:dir:"+root.hex())
    print("MSE38 directory     swh:1:dir:"+inner.hex())
    print("Projection program  swh:1:cnt:"+program.hex())
    print("Verified directory and file identifiers for all 798 entries.")


if __name__ == "__main__":
    main()
