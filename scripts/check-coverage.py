"""Reconcile a check-geometry.sh log with every project Lean library source."""

import argparse
from pathlib import Path
import re


def audit(log):
    root = Path(__file__).resolve().parents[1]
    expected = set()
    lines = theorems = 0
    for library in ("PoissonPolygons", "PardonAudit"):
        for path in sorted((root / library).rglob("*.lean")):
            module = ".".join(path.relative_to(root).with_suffix("").parts)
            expected.add(module)
            source = path.read_text(encoding="utf-8")
            lines += len(source.splitlines())
            # A source-level cross-check only. Kernel dependencies are audited
            # separately by GeometryAudit.txt on the elaborated declarations.
            code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
            token = re.search(r"\b(sorry|axiom|admit|unsafe|sorryAx|native_decide|axioms)\b", code)
            if token:
                raise ValueError(f"{module} needs source inspection at {token[0]}")
            theorems += len(re.findall(
                r"^(?:(?:private|protected|noncomputable|public) )*(?:theorem|lemma) ",
                code, re.M))

    entries = re.findall(r"^([\w.]+): (\d+) declarations$", log, re.M)
    seen = {name for name, _ in entries}
    if not seen or seen != expected or len(entries) != len(seen):
        raise ValueError(f"Check duplicate or missing audit entries. Difference {expected ^ seen}")
    count = sum(int(n) for _, n in entries)
    if f"Checked {count} declarations. Axioms:" not in log:
        raise ValueError("Missing or inconsistent final declaration count")
    print(f"{len(seen)} modules, {lines} source lines, {theorems} explicit theorems and lemmas")
    print(f"All modules covered by the transitive audit of {count} declarations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    audit(parser.parse_args().log.read_text(encoding="utf-8"))
