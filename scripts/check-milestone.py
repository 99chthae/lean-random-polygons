"""Cross-check the reference snapshot against the output of the serial build."""
import hashlib
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
log = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


modules = sorted(p for directory in ("PardonAudit", "PoissonPolygons")
                 for p in (root / directory).rglob("*.lean"))
imports = ["import " + ".".join(p.relative_to(root).with_suffix("").parts) for p in modules]
require(len(modules) == 290, "Unexpected number of Lean modules")
require((root / "PoissonPolygons.lean").read_text().splitlines() == imports,
        "Root import list differs from the module inventory")
require(sum(" reaches " in line and " registered interfaces" in line for line in log) == 78,
        "Missing named dependency checks")
require(any(line.startswith("Checked 2505 declarations. Axioms:") for line in log),
        "Unexpected transitive audit size")
require("Verified statements, proof graph and model inputs" in log,
        "Missing final comparison")
references = root / "docs/PoissonPolygons"
files = modules + [references / n for n in ("Statements.txt", "ProofGraph.tsv")]
hashes = [hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.relative_to(root).as_posix()
          for p in files]
require(hashes == (references / "Reviewed.sha256").read_text().splitlines(),
        "Source or reference files differ from the independently rebuilt snapshot")
print("290 reference modules, two reference files, root imports and 78 dependency checks confirmed")
