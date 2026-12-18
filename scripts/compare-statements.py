"""Compare the two-input printout with a previous unmodified project export."""
import argparse
from pathlib import Path
import re


def read_export(path):
    text = path.read_text(encoding="utf-8")
    main, marker, _ = text.partition("PoissonPolygons.Body.lemma3_1")
    if not marker or not all("PoissonPolygons.Body." + name in main for name in
                             ("uniform_berry_esseen_realization", "uniform_berry_esseen ",
                              "unit_berry_esseen")):
        raise ValueError(f"Missing theorem signatures in {path}")
    # Restrict normalization to the precise binder/type pairs previously used.
    old = {"h14": "Equation14", "h73": "Lemma73", "h36": "Lemma36",
           "h37": "Lemma37", "hs": "StandardPosition", "h67": "Equation67",
           "h52": "Equation52"}
    removed = {}
    for arg, prop in old.items():
        binder = f"({arg} : PoissonPolygons.Pardon.{prop})"
        count = main.count(binder)
        if count:
            removed[prop] = count
        main = main.replace(binder, "")
    sections = re.split(r"^(?:\d+\. )?(?:PoissonPolygons|PardonAudit)\.[\w.]+$",
                        text.split("\nII. ", 1)[1], flags=re.MULTILINE)[1:]
    blocks = {}
    for section in sections:
        block = section.split("\nIII. ", 1)[0].strip()
        match = re.search(r"\bPoissonPolygons[.\w]*\w", block)
        if not match or match[0] in blocks:
            raise ValueError(f"Unrecognized or duplicate declaration in {path}: {block[:90]}")
        blocks[match[0]] = block
    return "".join(main.split()), removed, blocks


def compare(reference, current):
    before, dropped, old = read_export(reference)
    after, extra, new = read_export(current)
    if extra or before != after:
        raise ValueError("Principal theorem mismatch")
    shared = new.keys() & old.keys()
    changed = sorted(name for name in shared if new[name] != old[name])
    if len(shared) < 110 or changed:
        raise ValueError(f"Only {len(shared)} shared blocks or changed declarations: {changed}")
    print("Three principal signatures agree after whitespace and binder normalization.")
    print("Removed binder counts", dropped)
    print("Matching printouts", len(shared))
    print("Previous export only", sorted(old.keys() - new.keys()))
    print("Current export only", sorted(new.keys() - old.keys()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("current", nargs="?", type=Path,
                        default=Path(__file__).resolve().parents[1] /
                        "docs/PoissonPolygons/Statements.txt")
    args = parser.parse_args()
    compare(args.reference, args.current)
