# Mathematical overview

Let $K$ be a planar convex body. The random polygon is the convex hull of a homogeneous Poisson process restricted to $K$, or of $n$ independent uniform points in $K$. Write $N$ for its vertex count and $A$ for the missed area. The rate parameter in both normal approximations is the expected value of $N$.

## How geometry controls localization

Dilating the Poisson model by the square root of the intensity reduces the argument to unit intensity. For a point $p$ and a direction $u$, the depth is the area of the cap through $p$ with outward normal $u$. At each fixed direction this map sends planar area on the body to ordinary length measure on the interval from zero to the area of the body. This is [equation (2.2)](../PoissonPolygons/Preliminaries/CapIntegration.lean).

A continuously rotating unit-area cut defines angular mass by integrating the squared chord length. Consecutive cuts sharing half their area delimit steps of uniformly bounded mass, bounded away from zero. Each step turns by less than a half-circle. Consequently there are at least three steps. If $b$ bounds the mass of each complete step from below, the total mass $L$ satisfies $L\ge b(m-1)\ge 2bm/3$. This avoids a separate lower growth assumption in the Poisson rate.

The [geometry notes](geometry/README.md) explain the rotation estimate, equality and sharpness, the explicit directional depth comparison and exponential decay of cap intersections. No boundary regularity is imposed.

## From local scores to the Poisson bounds

Half-open intervals assign sides by their normal directions and exterior points by the initial direction of their visible arc. Local scores sum to the geometric functionals. Degenerate configurations are treated separately. The depth law controls the first occupied cap and the number of points in its enlargement. An empty process contributes its own atom.

The first and second insertion differences have localized fourth-moment bounds. The weight integrals in Lemma 3.2 control overlap between intervals. The marked Poisson inequality is applied with a singleton mark space. The expectation and variance comparisons then convert the estimates into the stated rate. See [Main](../PoissonPolygons/Preliminaries/Main.lean) and [WassMain](../PoissonPolygons/Preliminaries/WassMain.lean).

## Returning to fixed sample size

In a body normalized to unit area, a deterministic boundary region consists of points in small caps. A finite directional grid and void estimates bound the probability that the hull fails to contain the inner region. A coupling of the two counts in the boundary region uses the common probability mass. Shared boundary points then give identical hulls on the good event.

The argument transfers the moments and accounts for the different centering and scaling of the two laws. Kolmogorov distance uses distribution-function estimates, while Wasserstein distance uses the coupling cost. The final [sample theorem](../PoissonPolygons/Preliminaries/BinSample.lean) returns to arbitrary area and the hull of the sample range. Its hypotheses on the sample are measurability, independence and uniform distribution.

See the [source comparison](PoissonPolygons/CORRESPONDENCE.md) for precise route changes, constants and exceptional cases.
