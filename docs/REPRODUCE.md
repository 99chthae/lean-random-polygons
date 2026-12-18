# Reproduction

Use a case-sensitive checkout where available and preserve UTF-8 and LF line endings. The project requires Bash, Git, Python 3.9 or later and Lean 4.28.0 with Lake. The [toolchain](../lean-toolchain) and [manifest](../lake-manifest.json) pin the environment. Mathlib corresponds to commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The external repository name is separate from the Lake package identifier `leanRandomPolygons`.

## Full check

Run these commands from the unpacked project root. With [Elan](https://lean-lang.org/install/) the toolchain is selected by the local file. Dependencies and their binary cache require network access on first use. This distribution contains project sources only.

```sh
export LEAN_NUM_THREADS=1
lean --version
lake exe cache get
bash scripts/verify.sh
```

Leave the manifest in place. Do not run `lake update` for reproduction. The build is serial and requires writable temporary space. A failed stage returns a nonzero exit status. To retain a log, use Bash with `set -o pipefail` and pipe the last command to `tee`.

The [verification driver](../scripts/verify.sh) runs the following checks.

1. Compile the 219 polygon and 71 geometric modules in dependency order to a new temporary directory. Compile [the root import](../PoissonPolygons.lean) against those outputs.
2. Run [CheckCap](../scripts/CheckCap.lean), [CheckMain](../scripts/CheckMain.lean) and [CheckDependencies](../scripts/CheckDependencies.lean). These include an expanded statement check and 78 named dependency checks.
3. Traverse the transitive axioms of every project module declaration. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Recompute the direct project graph and inspect the registered inputs of the principal signatures and their proof dependencies.
4. Compare the graph and regenerated [export](../scripts/Export.lean) byte for byte with their reference files. Reconcile all modules with the source inventory, check root import completeness and verify source digests.

Expected counts are 290 library modules, 23,668 library source lines, 1,273 explicit theorems and lemmas, 2,505 declaration entries, 2,482 distinct graph names and 80 manuscript routes. The root file contains imports only. It adds no mathematical declarations. Tooling, the root and documentation are excluded from library counts.

## Working with the library

```sh
export LEAN_NUM_THREADS=1
lake build PoissonPolygons
```

A downstream Lean file can then use

```lean
import PoissonPolygons

#check PoissonPolygons.Body.uniform_berry_esseen_realization
#check PoissonPolygons.Body.remark4_1_poisson
#check PoissonPolygons.Body.binomial_sample
```

The ordinary Lake target builds importable artifacts. Use the full check above for the audit. For a quick offline inspection of the supplied graph and hashes, run

```sh
python3 scripts/check-graph.py
shasum -a 256 -c docs/PoissonPolygons/Reviewed.sha256
```

On Linux the checksum command may be replaced by `sha256sum -c docs/PoissonPolygons/Reviewed.sha256`. These two commands alone do not recompile Lean. The included [workflow](../.github/workflows/verify.yml) runs the full check on Linux using the [official Lean distribution](https://github.com/leanprover/lean4/releases/tag/v4.28.0).
