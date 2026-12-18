# Uniform Berry–Esseen bounds for random polygons

*A formalization in Lean 4*

**Christoph Thäle** · Ruhr University Bochum, Germany · [ORCID 0009-0003-4554-1847](https://orcid.org/0009-0003-4554-1847)

[lean-random-polygons](https://github.com/99chthae/lean-random-polygons) · Version **1.0.0**

The project treats the number of vertices and the missed area of a random convex hull in an arbitrary planar convex body. It also contains an independent geometric supplement on cap intersections, rotation and sharpness.

For either functional, the Kolmogorov and Wasserstein distances from its standardized law to the standard normal law are bounded by

$$
\frac{C}{\sqrt{\mathbb E N}},
$$

where $N$ is the number of vertices in the corresponding model. The same rate applies to missed area. The constants are uniform over the body. The Poisson bound holds for sufficiently large expected point count and the fixed-sample bound holds for sufficiently large sample size.

**Both model results are conditional.** The Poisson statements have two explicit literature inputs. The binomial statement has five. The [verification scope](docs/SCOPE.md) identifies every input and separates the independent proofs from the conditional conclusions.

## Check the project

With Git, Bash, Python 3 and the Lean toolchain specified in [lean-toolchain](lean-toolchain), run from this directory

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
bash scripts/verify.sh
```

The audit compiles 290 library modules and the root import, checks transitive axioms and proof dependencies, and compares the statement export and proof graph byte for byte. See [reproduction instructions](docs/REPRODUCE.md) for ordinary Lake builds and verification details.

## Read the results

| Question | Entry point |
|---|---|
| What are the mathematical arguments? | [Mathematical overview](docs/OVERVIEW.md) |
| What does Lean prove? | [Exact statements and definitions](docs/PoissonPolygons/Statements.txt) · [Manuscript correspondence](docs/PoissonPolygons/CORRESPONDENCE.md) |
| Where do the external results enter? | [Source register](docs/EXTERNAL.md) · [Dependency graph](docs/DEPENDENCIES.md) |
| Where are the Poisson bounds? | [Kolmogorov](PoissonPolygons/Preliminaries/Realization.lean) · [Wasserstein](PoissonPolygons/Preliminaries/WassJoint.lean) |
| Where is the fixed-sample bound? | [Both distances for an independent sample](PoissonPolygons/Preliminaries/BinSample.lean) |
| What is the geometric supplement? | [Notes, corrected cap argument and Lean proofs](docs/geometry/README.md) |

## Source manuscript

Christoph Thäle, *Uniform Berry–Esseen bounds for random polygons*. The [correspondence](docs/PoissonPolygons/CORRESPONDENCE.md) refers to the exact TeX source identified by the following SHA-256 digest.

```text
1f5bfa80d391ec6690d13c221c924e608db1ef3f1578d19fe15ef11b9bac8bc1
```

The unpublished manuscript is excluded from this distribution.

## Citation and scientific responsibility

Christoph Thäle. *Uniform Berry–Esseen bounds for random polygons. A formalization in Lean 4.* Version 1.0.0. Software.

[Citation metadata](CITATION.cff) · [Zenodo metadata](.zenodo.json) · [Contributing](CONTRIBUTING.md)

Christoph Thäle takes scientific responsibility for the formalization and its mathematical content. The [AI disclosure](docs/AI.md) describes the assistance of ChatGPT and Codex and the independent Linux rebuild.

## Licensing

Copyright © 2026 Christoph Thäle.

* [Apache License 2.0](LICENSES/Apache-2.0.txt) covers the software, Lean sources and verification scripts.
* [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt) covers the original mathematical exposition and documentation.

See [LICENSE](LICENSE) for the scope of each license and [NOTICE](NOTICE) for attribution. Third-party sources and dependencies retain their own terms.
