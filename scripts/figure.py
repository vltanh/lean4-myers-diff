"""Render the worked triangle using the state counts in the finite check."""

import re
from ast import literal_eval
from pathlib import Path


def render():
    log = Path("scripts/finite/uniform_checks.txt").read_text()
    groups = [literal_eval(g) for g in re.findall(r"states (\[.*?\]) sum", log)]
    rows = [line.split() for line in log.splitlines() if re.match(r"^\d+/\d+", line)]
    cells = {
        (i, j): int(v.split("/")[1])
        for i, row in enumerate(rows)
        for j, v in enumerate(row)
    }
    path = cells.keys() - set().union(*groups)
    main = sum(cells[p] for p in path)
    totals = [sum(cells[p] for p in group) for group in groups]
    ink, teal, pale = "#163543", "#00666a", "#ddf1ef"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 780 304" role="img" aria-labelledby="title desc">',
        '<title id="title">Successful comparisons by deletion and insertion count</title>',
        f'<desc id="desc">The optimum contributes {main} successes. The other lists contribute {sum(totals)}.</desc>',
        '<rect width="780" height="304" rx="12" fill="#f7faf9"/>',
        f'<g font-family="DejaVu Sans, sans-serif" font-size="16" fill="{ink}">',
    ]

    def label(x, y, text, color=ink, size=16, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{color}" '
            f'font-size="{size}" font-weight="{weight}">{text}</text>'
        )

    def box(x, y, w, h, color, stroke="none"):
        svg.append(
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="6" fill="{color}" stroke="{stroke}"/>'
        )

    label(213, 25, "Insertions", size=14, weight=600, anchor="middle")
    svg.append('<g transform="translate(23,173) rotate(-90)">')
    label(0, 0, "Deletions", size=14, weight=600, anchor="middle")
    svg.append("</g>")
    for t in range(len(rows)):
        label(84 + 52 * t, 49, t, size=14, anchor="middle")
        label(43, 82 + 38 * t, t, size=14, anchor="middle")
    for group in groups:
        (i, j), (k, last) = group[0], group[-1]
        box(
            60 + 52 * j,
            61 + 38 * i,
            48 + 52 * (last - j),
            32 + 38 * (k - i),
            pale,
            "#71b6b0",
        )
    for (i, j), value in cells.items():
        x, y = 84 + 52 * j, 77 + 38 * i
        if (i, j) in path:
            box(x - 24, y - 16, 48, 32, teal)
        label(x, y + 6, value, "white" if (i, j) in path else ink, 17, 600, "middle")
    svg.append('<path d="M400 34V270" stroke="#c6d9da"/>')
    label(440, 57, "Successful comparisons", size=21, weight=600)
    box(441, 89, 20, 20, teal)
    label(474, 105, "Optimal path")
    label(725, 105, main, teal, 20, 600, "end")
    box(441, 134, 20, 20, pale, "#71b6b0")
    label(474, 150, "Other lists")
    label(725, 150, sum(totals), teal, 20, 600, "end")
    label(474, 176, " + ".join(map(str, totals)), "#48626d", 15)
    svg.append('<path d="M440 202H728" stroke="#c6d9da"/>')
    label(440, 244, "Entire search", size=18, weight=600)
    label(725, 244, sum(cells.values()), teal, 26, 700, "end")
    return "\n".join(svg + ["</g>", "</svg>", ""])


if __name__ == "__main__":
    print(render(), end="")
