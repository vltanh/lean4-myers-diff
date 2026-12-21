"""Check the published statements, proof dependencies, results and figure."""

import json
import re
from pathlib import Path

from figure import render


def same(label, actual, expected):
    if actual != expected:
        raise SystemExit(f"{label}\nFound {actual}\nExpected {expected}")


def text(file):
    return Path(file).read_text(encoding="utf-8")


def manuscript():
    def include(match):
        return text(f"docs/paper/{match[1]}.tex")

    return re.sub(r"\\input\{([^}]+)\}", include, text("docs/paper/main.tex"))


def comparison(labels):
    config = json.loads(text("Palomar/comparator.json"))
    targets = config["theorem_names"]
    same("Duplicate targets", len(targets), len(set(targets)))
    same(
        "Permitted axioms",
        set(config["permitted_axioms"]),
        {"propext", "Quot.sound", "Classical.choice"},
    )
    definitions = text("Myers/Defs.lean")
    challenge = text("Palomar/Challenge.lean")
    solution = text("Palomar/Solution.lean")
    same("Standalone imports", challenge.split("/-!")[0], definitions.split("/-!")[0])
    shared = definitions[definitions.index("@[expose]") :].strip()
    same(
        "Shared definitions",
        challenge[challenge.index("@[expose]") :]
        .split("namespace MyersChallenge")[0]
        .strip(),
        shared,
    )
    holes = re.sub(r" := by\n(?:  [^\n]*\n)+", " := by sorry\n", solution)
    same(
        "Challenge signatures",
        challenge.split("namespace MyersChallenge")[1],
        holes.split("namespace MyersChallenge")[1],
    )
    for key, module, code in [
        ("challenge_module", "Challenge", challenge),
        ("solution_module", "Solution", solution),
    ]:
        same(key, config[key], "Palomar." + module)
        names = re.findall(r"^theorem (\w+)", code, re.MULTILINE)
        same(module, ["MyersChallenge." + n for n in names], targets)

    audit = text("scripts/Audit.lean")
    modules = {"Myers", "Palomar.Solution"} | {
        ".".join(f.with_suffix("").parts) for f in Path("Myers").rglob("*.lean")
    }
    same(
        "Proof imports",
        set(re.findall(r"^import all (\S+)", audit, re.MULTILINE)),
        modules,
    )
    same("Audited targets", re.findall(r"``(MyersChallenge\.\w+)", audit), targets)

    metadata = text("Palomar/formalization.yaml")
    entries = re.findall(
        r'    - source: "([^"]+)"\n      lean: (\S+)\n'
        r"      module: Palomar.Solution\n      status: proved",
        metadata,
    )
    same("Metadata alignment", [n for _, n in entries], targets)
    same("Unknown source labels", {src for src, _ in entries} - labels, set())
    for file in ("README.md", "docs/results.md"):
        names = set(re.findall(r"`(\w+)`", text(file)))
        same(
            f"Missing comparison in {file}",
            {n.split(".")[-1] for n in targets} - names,
            set(),
        )


def rows(path):
    for line in text(path).splitlines():
        if line and not line.startswith("#"):
            yield line.split("\t")


def reachable(graph, node):
    pending, seen = list(graph[node]), set()
    while pending:
        other = pending.pop()
        if other not in seen:
            seen.add(other)
            pending.extend(graph[other])
    return seen


def routes(tex):
    pattern = r"\\begin\{(theorem|lemma|example|remark|corollary|proposition)\}(?:\[.*?\])?\\label\{([^}]+)\}"
    statements = {}
    results = text("docs/results.md")
    for section, source in enumerate(tex.split(r"\section{")[1:], 1):
        kinds = re.findall(
            r"\\begin\{(theorem|lemma|example|remark|corollary|proposition)\}", source
        )
        found = re.findall(pattern, source)
        same(f"Labels in section {section}", [kind for kind, _ in found], kinds)
        for index, (kind, label) in enumerate(found, 1):
            heading = f"{kind.title()} {section}.{index}"
            if label in statements or heading not in results:
                raise SystemExit(
                    f"Duplicate label or missing result for {heading} ({label})"
                )
            statements[label] = kind
    statements["sec:moments"] = "example"
    paper = {}
    for label, kind, proved, *deps in rows("docs/paper_routes.tsv"):
        same(label, statements[label], kind)
        same(f"Manuscript argument for {label}", proved, "1")
        paper[label] = set(deps[0].split(",")) if deps else set()
    same("Manuscript coverage", paper.keys(), statements.keys())

    lean = {}
    audit = list(rows(".lake/route_deps.tsv"))
    labels = {name: src for _, name, src, _ in audit}
    for number, name, src, uses in audit:
        if src not in paper or number not in results:
            raise SystemExit(f"Missing result for {name} ({number}, {src})")
        lean.setdefault(src, set()).update(
            labels[u] for u in uses.split(",") if u and labels[u] != src
        )

    differences = set()
    for src, uses in lean.items():
        differences.update((src, "+" + t) for t in uses - reachable(paper, src))
        differences.update((src, "-" + t) for t in paper[src] - reachable(lean, src))
    same(
        "Proof dependencies",
        differences,
        {
            (s, d)
            for s, d, reason in rows("docs/route_differences.tsv")
            if reason.strip()
        },
    )


def links():
    for path in [Path("README.md"), *Path("docs").rglob("*.md")]:
        for url in re.findall(r"\]\(([^)]+)\)", path.read_text()):
            if "://" in url:
                continue
            file, _, fragment = url.partition("#")
            target = path.parent / file if file else path
            if not target.exists():
                raise SystemExit(f"{path} links to missing {url}")
            if fragment and target.suffix == ".md":
                headings = re.findall(r"^#+ (.+)$", target.read_text(), re.MULTILINE)
                anchors = {
                    re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-")
                    for h in headings
                }
                if fragment not in anchors:
                    raise SystemExit(f"{path} links to missing section {url}")


if __name__ == "__main__":
    paper = manuscript()
    comparison(set(re.findall(r"\\label\{([^}]+)\}", paper)))
    routes(paper)
    links()
    same("Worked triangle", text("docs/figures/triangle.svg"), render())
    print("Statements, proof dependencies, documentation and diagram agree.")
