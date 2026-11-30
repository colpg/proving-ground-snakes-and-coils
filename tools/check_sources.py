#!/usr/bin/env python3
"""check_sources.py [--registry-snake FILE] [--registry-coil FILE] [--page FILE]

Has a record moved? Each problem `snake_<n>_gt_<L>` or `coil_<n>_gt_<L>` of this goal says that L is the length of
the longest snake or coil known in the n-dimensional cube. This script reads the two sources again:

  * the registry Leaps in Bounds: literature/bounds/snake-in-the-box.csv and coil-in-the-box.csv at the head of
    its main branch;
  * the page "Snake-in-the-Box lower bounds" kept by Tom Ace, which lists the longest known for each dimension;

and compares. It prints one line for each problem. It exits 0 when no source has a larger number than a problem
names, 1 when one has (the problem then asks a question that somebody has answered, and the maintainer has to
add its successor and say so), and 2 when a source could not be read or understood, which is not a clean bill.

With the options it reads saved copies instead of fetching, which is how it is tested.
Standard library only. The page is read as text; nothing in it is run."""
import csv, glob, io, os, re, sys, urllib.request

REGISTRY = "https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/main/literature/bounds/%s-in-the-box.csv"
PAGE = "https://www.minortriad.com/snake/"
HERE = os.path.dirname(os.path.abspath(__file__))


def fetch(url):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (compatible; generic-client)"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return r.read().decode("utf-8", errors="replace")


def arg(name):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else None


def registry_records(text, kind):
    best = {}
    for row in csv.DictReader(io.StringIO(text)):
        m = re.fullmatch(r"%s-in-the-box-(\d+)" % kind, row.get("constant", ""))
        if m and row.get("lower_bound", "").strip().isdigit():
            best[int(m.group(1))] = max(best.get(int(m.group(1)), 0), int(row["lower_bound"]))
    return best


def page_records(html):
    """The page's table links each length to a sample: load_snake('sn9') for the snake in dimension 9, 'co9' for
    the coil. The number shown in the link is the record."""
    best = {"snake": {}, "coil": {}}
    for m in re.finditer(r"load_snake\('(sn|co)(\d+)'\)\"\s*>\s*(\d+)\s*</a>", html, flags=re.I):
        best["snake" if m.group(1) == "sn" else "coil"][int(m.group(2))] = int(m.group(3))
    return best


def main():
    problems = []
    for path in sorted(glob.glob(os.path.join(HERE, "..", "proving-ground", "problems", "*_gt_*.toml"))):
        m = re.fullmatch(r"(snake|coil)_(\d+)_gt_(\d+)\.toml", os.path.basename(path))
        if m: problems.append((m.group(1), int(m.group(2)), int(m.group(3))))
    if not problems:
        print("no record problem found: nothing was compared"); return 2
    try:
        reg = {kind: registry_records(open(arg("--registry-" + kind), encoding="utf-8").read() if arg("--registry-" + kind) else fetch(REGISTRY % kind), kind)
               for kind in ("snake", "coil")}
        page = page_records(open(arg("--page"), encoding="utf-8", errors="replace").read() if arg("--page") else fetch(PAGE))
    except Exception as e:
        print("a source could not be read: %s" % e); return 2
    if min(len(reg["snake"]), len(reg["coil"]), len(page["snake"]), len(page["coil"])) < 10:
        print("a source was read but not understood: %d and %d dimensions from the registry, %d and %d from the page" % (
            len(reg["snake"]), len(reg["coil"]), len(page["snake"]), len(page["coil"]))); return 2
    moved = 0
    # the longest record this goal names for a dimension: a successor problem supersedes its predecessor
    top = {}
    for kind, n, length in problems: top[(kind, n)] = max(top.get((kind, n), 0), length)
    for (kind, n), length in sorted(top.items()):
        r, p = reg[kind].get(n), page[kind].get(n)
        state = "as stated"
        if (r or 0) > length or (p or 0) > length: state = "MOVED"; moved += 1
        elif r is None and p is None: state = "in neither source"
        print("%s, dimension %d: this goal says %d, the registry %s, the page %s: %s" % (kind, n, length, r if r is not None else "has no row", p if p is not None else "has no entry", state))
    print("%d of %d records moved" % (moved, len(top)))
    return 1 if moved else 0


if __name__ == "__main__":
    sys.exit(main())
