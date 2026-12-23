"""Check the static site and proof links, optionally comparing a Lean kernel export.

Run with Python 3.10+ from anywhere. No network or third-party packages required.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
LEAN = ROOT / "lean"


def check(ok, what):
    if not ok:
        raise ValueError(what)


def read(p):
    return p.read_text(encoding="utf-8")


def inputs(lean):
    """Hash filenames and file contents with LF line endings, excluding cached dependencies."""
    files = [lean / "lean-toolchain", lean / "lake-manifest.json", *lean.glob("*.lean"),
             *(lean / "Spectral").rglob("*.lean"), *(lean / "OAI").rglob("*.lean")]
    sha = hashlib.sha256()
    for path in sorted(files, key=lambda p: p.relative_to(lean).as_posix()):
        key = path.relative_to(lean).as_posix().encode("utf-8")
        digest = hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).digest()
        sha.update(key + b"\x00" + digest)
    return len(files), sha.hexdigest()


def site():
    proof = read(DOCS / "proof.js")
    graph = json.loads(re.search(r"const alternate=(.*);", proof)[1])["graph"]
    refs = {k: json.loads(v) for k, v in re.findall(
        r'^    (\w+): (\{"technical": .*?\}),?$', proof, re.M)}
    check(set(graph) == set(refs) and len(graph) == 18, "Missing proof step")
    anchors = {}
    links = []
    for p in DOCS.rglob("*.html"):
        s = read(p)
        anchors[p] = set(re.findall(r'\bid="([^"]+)"', s))
        links.extend((p, u) for u in re.findall(r'(?:href|src)="([^"]+)"', s))
    for p in [DOCS / "proof-map.html", DOCS / "index.html"]:
        anchors[p].update("proof-node-" + k for k in graph)
    for p in [*ROOT.glob("*.md"), *DOCS.glob("*.md"), LEAN / "README.md"]:
        links.extend((p, u) for u in re.findall(r'\]\(([^)]+)\)', read(p)))
    for p, u in links:
        if u.startswith(("https:", "http:", "mailto:", "data:")):
            continue
        url = urlsplit(u)
        path = (p.parent / unquote(url.path)).resolve() if url.path else p
        check(path.is_relative_to(ROOT) and path.exists(), f"{p.name}: missing {u}")
        if url.fragment and path in anchors:
            check(unquote(url.fragment) in anchors[path], f"{p.name}: missing anchor {u}")
    short = anchors[DOCS / "paper/hilbert-polya-short-proof.html"]
    tech = anchors[DOCS / "paper/hilbert-polya-technical-proof.html"]
    for k, n in graph.items():
        check(n["anchor"] in short and set(n["needs"]) <= graph.keys(), k)
        check(refs[k]["technical"] and refs[k]["lean"], k)
        for a, _ in refs[k]["technical"]:
            check(a in tech, a)
        for file, name, line in refs[k]["lean"]:
            code = read(LEAN / file).splitlines()[line-1]
            check(re.search(r'\b(?:theorem|def|lemma|abbrev)\s+' + re.escape(name) + r'\b', code),
                  f"{file}:{line} expected {name}")
    audit = json.loads(read(DOCS / "audit/kernel-summary.json"))
    data = json.loads(read(DOCS / "audit/completed-proof.json"))
    check(data["graph_sha256"] == audit["sha256"], "Proof graph digest mismatch")
    for k, n in data["nodes"].items():
        check("completed-" + k in tech, k)
        check((LEAN / (n["module"].replace(".", "/") + ".lean")).is_file(), n["module"])
    check(read(LEAN / "lean-toolchain").strip() == audit["lean"], "Lean pin mismatch")
    deps = json.loads(read(LEAN / "lake-manifest.json"))["packages"]
    check(next(p["rev"] for p in deps if p["name"] == "mathlib") == audit["mathlib"], "Mathlib pin mismatch")
    receipt = json.loads(read(DOCS / "audit/release-build.json"))
    check(receipt["graph_sha256"] == audit["sha256"], "Release graph mismatch")
    check(inputs(LEAN) == (receipt["input_files"], receipt["inputs_sha256"]),
          "Lean sources or configuration changed since the recorded release build")
    print(f"Local links, {len(graph)} map steps and {len(data['nodes'])} milestone references passed.")
    return audit


def kernel(file, expected):
    # A matching serialized graph fixes all nodes and edges, including the three roots.
    sha = hashlib.sha256()
    rows = 0
    roots = set()
    with file.open("rb") as f:
        for line in f:
            sha.update(line)
            row = json.loads(line)
            if len(row) == 2 and row[0] == "root":
                roots.add(row[1])
            else:
                rows += 1
    check(roots == set(expected["roots"]), "Audit roots changed")
    check(rows == expected["declarations"], f"Declaration count changed to {rows}")
    check(sha.hexdigest() == expected["sha256"],
          f"Export digest {sha.hexdigest()} differs. Check the pins, serialization and dependencies.")
    print(f"Exact graph match for {rows} declarations and {len(roots)} roots.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph", type=Path, help="JSONL from OpenAIIdentificationConstants.lean")
    args = parser.parse_args()
    expected = site()
    if args.graph:
        kernel(args.graph, expected)
