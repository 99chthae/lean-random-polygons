# Verification scope

A body is a compact convex subset of the Euclidean plane with nonempty interior. The score is either the number of extreme points of the finite hull or the area of its complement inside the body. A segment has two vertices and an empty hull has none. The distribution-function comparison uses closed lower rays. The standardization uses the actual mean and variance in each model.

## Principal results

Names in this table belong to `PoissonPolygons.Body`. The [elaborated statements](PoissonPolygons/Statements.txt) specify the probability laws and the exact definitions of the scores and distances.

| Manuscript | Declaration | External inputs |
|---|---|---|
| Theorem 1.1 | `uniform_berry_esseen_realization`, `uniform_berry_esseen`, `unit_berry_esseen` | P, T |
| Remark 4.1, Poisson | `remark4_1_poisson` | P, T |
| Corollary 1.2 and Remark 4.1, fixed sample | `binomial_sample`, with `binomial_realization` and `corollary1_2` | F, G, M, D, T |

| Key | Proposition | Mathematical use |
|---|---|---|
| P | `Pardon.Section9` | Compare the means with total affine mass and bound the variances from below. |
| F | `Pardon.Section9Full` | Include both upper and lower variance comparisons. This implies P. |
| G | `Pardon.Equation14` | Bound expected missed area at unit intensity between logarithmic and cube-root orders. |
| M | `Pardon.Moment2012` | Transfer first and second moments between the two laws. |
| D | `Pardon.Equation39` | Control the sum of absolute differences of binomial and Poisson count probabilities. |
| T | `TY.Theorem21Remark22` | Apply the marked second-order Poincaré inequalities of Trauthwein–Yukich, preprint version 1. |

These are explicit hypotheses. The [source register](EXTERNAL.md) gives their statements, references, representations and applications. A separate [proof of P](../PoissonPolygons/Preliminaries/SectionNine.lean) is available. The dependency check excludes that proof from the principal results. The seven audited signatures count F as one proposition, including its upper comparison. T includes both distances.

In the Poisson model, positive constants are chosen before the body, positive real intensity, probability space and process. The threshold applies to intensity times area. The fixed-sample theorem chooses a positive constant and integer threshold before the sample size, body, probability space and independent uniform draws. Both prove variance positivity. Neither model requires a smooth boundary or a general-position assumption.

## Unconditional and auxiliary results

* The cap geometry, the corrected integral bound, the equality characterization and the examples in the [geometric supplement](geometry/README.md) have no literature premises.
* The local decomposition, stochastic localization, weight estimates, Efron identities and depth-process disintegration are proved from their mathematical hypotheses. Proposition 3.3 uses T.
* Shape-specific sharp orders and extrema use the additional `Pardon.Equation14Sharp` comparison. Separate general affine covariance uses `Pardon.Proposition41`. The older argument through `Equation67` remains conditional. The main proofs use the direct depth comparison.
* For the cited almost polygonal examples the project proves implications from specified expectation growth. It does not establish existence of the examples or those growth hypotheses. Historical comparisons, the full quotient compactness claims in the literature and verification of the cited publications themselves are outside scope.

The [correspondence](PoissonPolygons/CORRESPONDENCE.md) records interpretations, changes of proof route and the limits of each claim. Kernel checking establishes the Lean implications. Agreement of formal definitions with a written mathematical text requires mathematical review.
