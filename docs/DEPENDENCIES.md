# Dependencies and verification evidence

## Mathematical structure

The arrows display the main uses of results. The letters in the [scope table](SCOPE.md) identify all external parameters.

```mermaid
flowchart TD
  A[Cap geometry and rotation] --> B[Angular decomposition]
  A --> C[Intersection and integral decay]
  B --> D[Local differences]
  C --> E[Weight integrals]
  D --> F[Normal approximation estimates]
  E --> F
  T[Marked inequality T] --> F
  F --> G[Poisson rates]
  P[Comparison P] --> G
  H[Full comparison F] --> P
  H --> I[Moment transfer]
  J[Growth G and moment input M] --> I
  K[Count comparison D] --> L[Coupling of hulls]
  A --> L
  G --> N[Fixed sample rates]
  L --> N
  I --> N
```

The projection from the full comparison is used in the fixed-sample proof. The Poisson statements accept the smaller proposition directly. The independent proof of the smaller proposition lies outside these proof paths.

## Machine-readable files

* [Mathematical routes](PoissonPolygons/paper_routes.tsv) gives 80 grouped manuscript nodes in prerequisite order. The third field concerns the written argument. [Routes](PoissonPolygons/Routes.tsv) supplies a separate coverage classification and the principal declaration names. Historical entries have no proof obligation here.
* [ProofGraph](PoissonPolygons/ProofGraph.tsv) has 2,482 distinct project names. Columns give the name, immediate project references in its type, and references in its value or inductive structure. A dash denotes an empty set. Names in the last two columns are separated by spaces. The graph omits Mathlib edges. The axiom traversal follows transitive dependencies through imported declarations.
* [Statements](PoissonPolygons/Statements.txt) exposes the principal signatures, literature inputs and underlying definitions. [Reference hashes](PoissonPolygons/Reviewed.sha256) bind all 290 mathematical source files and the two reference files to the independently rebuilt snapshot.

The [Lean audit](../scripts/GeometryAudit.txt) counts 2,505 module declaration entries before duplicate names across modules are merged for the graph. [CheckDependencies](../scripts/CheckDependencies.lean) checks 78 selected declarations. The [graph checker](../scripts/check-graph.py) checks all route identifiers, resolves the listed names, and checks the exact set of registered propositions in each of seven principal signatures. It also checks that the proof terms reach each expected proposition and exclude the separate comparison proof. Auxiliary propositions can occur internally with their own proofs. A reference can occur in an instantiated type. Reachability alone does not establish logical necessity or prove that a bound is optimal.
