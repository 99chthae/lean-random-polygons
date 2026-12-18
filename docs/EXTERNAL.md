# External mathematical assumptions

## Reading the register

The external propositions are explicit theorem parameters. Names refer to the namespaces under `PoissonPolygons`. The [scope table](SCOPE.md) separates the two model statements from auxiliary results. The [export](PoissonPolygons/Statements.txt) contains the principal statements and underlying definitions. Source checks refer to the versions identified below. Lean verifies the implications, including local applications, without checking the cited articles themselves.

## Poisson theorem

[Theorem 1.1](../PoissonPolygons/Preliminaries/Realization.lean) is conditional on **two** mathematical propositions. The exact Lean printouts, including project definitions, are in [Statements.txt](PoissonPolygons/Statements.txt). See the [dependency boundary](#exact-final-dependency-boundary) for the application checks.

|Active input|Source and application|
|---|---|
|[TY.Theorem21Remark22](../PoissonPolygons/Preliminaries/TrauthweinYukich.lean)|[Trauthwein–Yukich v1, Theorem 2.1 with Remark 2.2](#ty-v1-and-proposition-33). Marked Poisson inequality used in Proposition 3.3.|
|[Pardon.Section9](../PoissonPolygons/Preliminaries/Comparison.lean)|Opening of §9 and (9.1), used for the uniform rate.|

### Independent companion comparison

[Pardon.Section9](../PoissonPolygons/Preliminaries/Comparison.lean) — [J. Pardon, Ann. Probab. 39 (2011), 881–903, opening of §9 and (9.1)](https://arxiv.org/pdf/1003.4209v3#page=18). Unit-process mean comparisons and lower variance bounds for both scores.

[Body.section9](../PoissonPolygons/Preliminaries/SectionNine.lean) proves the
entire registered proposition, at threshold 2, using no external premises.
The proposition is included in the statement export.
The main proof takes this comparison explicitly. The dependency check excludes the companion proof from that chain.
The separate Section9Full assertion includes upper variance estimates.

### Disposition of earlier geometric inputs

|Pardon passage|Current status|
|---|---|
|Lemmas 3.6 and 3.7|[Growth](../PardonAudit/Growth.lean) proves both via parallel sections and complementary cap areas.|
|§6 before (6.3)|[Standard](../PardonAudit/Standard.lean) proves the complete StandardPosition assertion.|
|(5.2)|[Sweep](../PardonAudit/Sweep.lean) proves the mass bounds, including the independent lower bound 4.|
|(6.7) and adjacent bounds|Bypassed by [CapPlanar](../PardonAudit/CapPlanar.lean) and independently by [Extra](../PardonAudit/Extra.lean). A separate mathematical proof of the registered numerical statement appears in [Geometry §6](geometry/Geometry.tex). The original Lean route via Equation67 remains conditional.|
|Lemmas 7.3 and 7.4|[Intersection](../PardonAudit/Intersection.lean) proves both without external inputs.|
|Proposition 4.1|Used for a separate general covariance result.|
|(1.4) and the upper variance comparison of §9|Used for fixed sample size and supplementary moment bounds.|

## Pardon · orientation-preserving affine covariance

**Proposition41.** J. Pardon, [Central limit theorems for random polygons in an arbitrary convex set](https://doi.org/10.1214/10-AOP568), Annals of Probability 39 (2011), 881–903. [Prop. 4.1 (4.1), reprint p. 7](https://arxiv.org/pdf/1003.4209#page=7), primary published reprint v3 and journal metadata checked 2026-12-18. No pinned Mathlib result located. For any bounded convex K, g in Aff(2) = ℝ² ⋊ SL₂(ℝ), and x in [0,1] of Definition 3.5, the pullback under the oriented line action r_g of f_{gK}(x,θ)² dθ equals f_K(x,θ)² dθ. No implicit constants. The Lean proposition [PoissonPolygons.Pardon.Proposition41](../PoissonPolygons/Preliminaries/Invariance.lean) expresses the equality as pushforward from K to gK in the fixed rotated coordinate θ+π/2. Carries means preservation of projection order on every pair. It characterizes the transported oriented half-planes and selects the sign of the image normal. The full range of x is retained.

**Applications.** Manuscript L698–706. In mu_positive_det the volume condition V≥2 and x=exp(−1) allow chordLength_eq for both bodies. The proof checks boundedness, convexity, determinant and parameter range. The image volume is handled by translation invariance and Haar scaling in volume_affine. The induced normal homeomorphism normalAction comes from applying the adjoint of the inverse linear part to the unit normal and taking its argument in the angle group. Its nonvanishing, continuity, inverse and Carries property are all verified. For negative determinant the composition with the horizontal reflection has determinant +1. A direct proof from radian Haar invariance under negation and chord isometry supplies mu_mirror, and injectivity of pushforward by negation finishes mu_affine. Theorems affine_invariance and total_invariance specialize the measure equality to every Borel set and to L. The only literature premise is Proposition41.

**Lean statement · Proposition41**

```lean
def Proposition41 : Prop :=
  ∀ (T : Transform), (lin T).det = 1 → ∀ (φ : Angle ≃ₜ Angle),
    (∀ a, Carries T a (φ a)) → ∀ (S : Set Plane), BoundedConvex S →
    ∀ x ∈ Icc (0 : ℝ) 1,
      (volume : Measure Angle).withDensity
        (fun a => ENNReal.ofReal ((chordLength (T '' S) x a)^2)) =
      ((volume : Measure Angle).withDensity
        (fun a => ENNReal.ofReal ((chordLength S x a)^2))).map φ
```

## TY v1 and Proposition 3.3

**Status**. Explicit preprint hypothesis. The [arXiv record](https://arxiv.org/abs/2605.23292) lists v1. A title search and the [institutional listing](https://cris.uni-muenster.de/portal/en/organisation/59570844) did not establish journal publication as of 18 December 2026. T. Trauthwein and J. E. Yukich, *Second-order Poincaré inequalities and localization on the Poisson space*, [arXiv:2605.23292v1](https://arxiv.org/abs/2605.23292v1), 22 May 2026. Checked [§2, Theorem 2.1, Remark 2.2, pp. 4–5](https://arxiv.org/pdf/2605.23292v1#page=4) and [the v1 HTML formulas](https://arxiv.org/html/2605.23292v1#S2.SS1). The result is a proposition in TrauthweinYukich.lean with no proof or global axiom. Source verification here covers the statement, not an audit of its proof.

**External proposition**. See TY.Theorem21Remark22 and its named definitions for exact Lean formulas. For arbitrary σ-finite (X,ν), arbitrary mark probability (M,Q), a Poisson measure of intensity ν⊗Q and its real measurable functional F with EF = 0, EF² finite and square-integrable add-one derivative over marked intensity times process probability, write v = Var(F). U(x), T(x) are the fourth and third absolute first-difference moments. W(x,y) is the absolute fourth second-difference moment. All expectations integrate fresh independent marks with Q as well as the process law. With the integrals in x,y taken over ν, the seven coefficients are

- γ₀ = |1−v|, the expectation of the same constant.
- γ₁ = 2√∫(∫U(y)^(1/4) W(x,y)^(1/4) dy)² dx.
- γ₂ = 2√∫(∫W(x,y)^(1/2) dy)² dx.
- γ₃ = 2∫T(y) dy.
- γ₄ = √(4∫U(y) dy).
- γ₅ = √(8∫∫W(x,y) dy dx).
- γ₆ = √(32∫∫W(x,y)^(1/2) U(x)^(1/2) dy dx).

Write a = √(2/π), b = 1/√(2π), J = γ₁ + γ₂/2 + γ₄ + γ₅ + γ₆. For standard normal Z, dW(F,Z) ≤ aγ₀ + aγ₁ + bγ₂ + γ₃ and dK(F,Z) ≤ γ₀ + J. For v > 0 and G = (F−EF)/√v, dW(G,Z) ≤ aγ₁/v + bγ₂/v + γ₃/v^(3/2) and dK(G,Z) ≤ J/v. The manuscript uses only this last conclusion at L1338–1350. The normalized application is to the centered sum.

**Representation**. PoissonLaw.lean describes σ-finite integer-valued measures with evaluation σ-field, the Poisson masses on finite-intensity sets, infinite counts on infinite-intensity sets, and independence for every finite disjoint family. The ambient measurable space Y is a coordinatization of X × M by a measurable equivalence e. Its intensity is exactly the pushforward of ν⊗Q. Taking the identity gives the printed coordinates. The functional is represented by a map on measures required to be measurable only on the counting subspace. This permits arbitrary extensions. Dirac addition is used for the source's union notation on counting measures, in accordance with its explicit add-one formula on p. 2. TY.D₂ has the order Dₓ(Dᵧ F). No diffuseness or finiteness of the base measure is assumed in the source proposition. Nonnegative expectations, integrals and bounds are extended-valued because fourth moments need not be finite. Mark independence is encoded by iterated integration. Even over a base atom, each insertion draws its mark separately. The manuscript's singleton marks and diffuse intensity avoid this convention issue. Probability distances use closed lower rays and the supremum over all 1-Lipschitz real functions.

**Application**. TY.unmarked uses a singleton with Dirac law and the projection equivalence. TY.unmarked_intensity checks the intensity. TY.kNumerator_eq and TY.unmarked_real justify all conversions to finite real integrals using actual integrability, including the inner integrals, and cancellation of the factor two in γ₂. Counting.lean provides the measurable counting map and extension of the score. SimplePoisson.lean proves the finite-state count law implies IsPoisson, checks Dirac addition on collision-free states, compares the second differences in the two operator orders, and removes all collisions and the diagonal in the product measures. Body.normal_poisson transports the domain, moments and centered functional and supplies the open antecedent of Body.analytic_bound. Body.proposition3_3 then concludes the manuscript proposition, using only Pardon.Equation52, Pardon.Lemma74 and TY.Theorem21Remark22 as inputs at this checkpoint. The local bounds are the hypotheses of Proposition 3.3 and must be proved for the concrete scores before using it. The constant depends only on M once the absolute ε has been fixed. Existence of a probability model is separate from the implication for any process with the specified law.

## Large-body estimates used in Theorem 1.1

**Source verification**. John Pardon, [Central limit theorems for random polygons in an arbitrary convex set](https://doi.org/10.1214/10-AOP568), Ann. Probab. 39 (2011), 881–903. Checked the [published electronic reprint v3, pp. 1–2](https://arxiv.org/pdf/1003.4209v3#page=1), [§3, p. 5](https://arxiv.org/pdf/1003.4209v3#page=5), [Definition 4.2, p. 8](https://arxiv.org/pdf/1003.4209v3#page=8) and [§§8–9, p. 18](https://arxiv.org/pdf/1003.4209v3#page=18). §3 fixes bounded convex sets, unit intensity and absolute implied constants. No source proof is taken as a project theorem.

**Pardon.Section9Full**. The first comparison of §9 and (9.1) through the conclusion after (9.2) give, for each X = N, A, both E[X] and Var X comparable to μₖ(ℝ/2π). In Lean, there exist absolute positive c,C,V₀ such that for every bounded convex S of area ≥V₀, every probability space carrying the stated unit process on S, and either X, both quantities lie in [cL,CL] for L equal to the full tangent-circle mass. A common threshold and constants cover the two choices and comparisons. Theorem 1.2 (1.3) alone omits the affine mass. No distinct Theorem 1.2, Proposition 8.1 or Bárány–Reitzner assumption is used, since the argument takes the conclusions explicitly stated in §9.

**Pardon.Equation14**. With its own absolute positive c,C,V₀, every such S of area V≥V₀ and unit process obeys c log V ≤ E[A] ≤ C V^(1/3). This is (1.4) on p. 2 and specifically concerns missed area. The use of economic cap covering, Bárány–Larman and Groemer is internal to the literature.

**Applications**. Exact Lean declarations in Comparison.lean. Pardon.PolygonProcess uses a measurable finite configuration η with support in S almost surely and its counting measure satisfying IsPoisson for restricted Lebesgue intensity. This directly models the finite point set in the paper. Pardon.tangent_total converts (4.2's definition of) tangent density to the normal density over the full circle. Body.IsUnitPoisson.polygonProcess proves the application hypotheses for the actual process, and Body.pardon_comparison verifies boundedness, convexity and all large-area hypotheses. In the separate comparison at L825–835 the threshold includes 2, both source thresholds, and exp(C/a) with C the upper §9 constant and a the lower (1.4) constant. Thus a log V ≤ E[A] ≤ CL forces L ≥ 1. At L1390–1408 Body.main_unit_reduction uses only Section9 for the statistical comparison. It takes the threshold max(2,V₀) with V₀ from Section9, derives positivity from complete angular steps and uses the variance lower bounds and the mean comparison for N. The resulting constant is B√(D C)/c, where B comes from Proposition 3.3 and D bounds m/L.

**Small configurations**. Pardon p. 1 defines N as the number of vertices of the convex hull of all process points and A as area of its complement inside K. No conditioning or alternative convention for zero, one or two points appears in the source. We read vertices as extreme points, hence counts 0,1,2. A is the full area for hulls of dimension below two. This is the ordinary geometric interpretation, not a quoted explicit degenerate rule. The local edge counts on p. 3 are distinct from the total variables used in §9. We make no appeal to exact source identities involving a random support vertex on the empty event. The source's silence on such exceptional events should remain visible.

**Scaling**. Scaling.lean, ScalingLaw.lean and MainScaling.lean prove L526–530 via the homothety of factor √r for r > 0. Haar scaling in dimension two yields the factor r. The proof checks measurability of the transported states, disjoint count independence, Poisson parameters, unchanged vertex count, scaled missed area, expected vertex count, variance, and equality of the standardized Kolmogorov distances. No point-process mapping theorem is assumed. The law of the process is a hypothesis, as in the manuscript.

## Exact final dependency boundary

[Main](../PoissonPolygons/Preliminaries/Main.lean) and [Realization](../PoissonPolygons/Preliminaries/Realization.lean) require Pardon.Section9 and TY.Theorem21Remark22. The parameterized reductions remain available. The dependency checker inspects direct signatures and transitive proof terms, verifying the presence of the local proofs whenever their geometric interfaces occur. The exact proof graph is described in [DEPENDENCIES.md](DEPENDENCIES.md).

**Section9** in [Comparison](../PoissonPolygons/Preliminaries/Comparison.lean) uses just the opening assertion and (9.1) on [reprint p. 18](https://arxiv.org/pdf/1003.4209v3#page=18). For the same objects and absolute constants as Section9Full, cL ≤ E[X] ≤ CL and cL ≤ Var X for X=N,A. Theorem pardon_lower checks the same hypotheses as pardon_comparison. MainUnit uses the opening comparisons directly, avoiding the upper variance proof after (9.2), which appeals to Proposition 7.5 and therefore indirectly to (7.6). Section9Full remains registered for the full manuscript comparison (2.8). The mathematical content of each excerpt has been compared with the reprint.

**Realization**. Realization.lean transports a given measurable finite-set process η on any probability space to its law. Body.poisson_law verifies the finite-dimensional independent count law under the pushforward, including all finite-intensity probabilities and the impossibility of infinite intensity on the bounded body. Body.statistics_measurable uses scaling to area two solely to produce an admissible angular subdivision and obtain measurability on arbitrary bodies. Body.uniform_berry_esseen_realization transfers the canonical-law theorem back to the original sample space, with the same two dependencies. It requires no additional theorem from point-process theory.

**Rate comparison.** MainUnit now uses Division.three_le_count and Division.size_without_cutoff. Theorem 1.1 does not need Equation14. Its separate use for growth and the comparison threshold remains available.

### Wasserstein input for Remark 4.1

**Source and status.** T. Trauthwein and J. E. Yukich, *Second-order Poincaré inequalities and localization on the Poisson space*, [arXiv:2605.23292v1](https://arxiv.org/abs/2605.23292), 22 May 2026, [§2, Theorem 2.1 and Remark 2.2, pp. 4–5](https://arxiv.org/pdf/2605.23292#page=4). The arXiv record showed only v1 at this check. The hypotheses, distance, coefficients and normalized formula were rechecked against the PDF. No journal status or verification of the general proof is asserted.

**Original Wasserstein conclusions.** On a σ-finite measure space (X,ν) with probability mark space (M,Q), let the marked Poisson measure have intensity ν⊗Q. Let F be a measurable functional on σ-finite counting measures, centered with finite second moment and square integrable first difference under marked intensity times process law. Set v = Var F and a = √(2/π), b = 1/√(2π). Let Z be standard Gaussian. Use the supremum of absolute expectation differences over all real 1-Lipschitz functions. For independently sampled marks define U(y) and T(y) as the fourth and third absolute first-difference moments and W(x,y) as the fourth absolute second-difference moment, with the expectation also over the process. Integrals in x,y are against ν.

* γ₀ = |1−v|, γ₁ = 2√∫(∫U(y)^(1/4) W(x,y)^(1/4) dy)² dx.
* γ₂ = 2√∫(∫W(x,y)^(1/2) dy)² dx, γ₃ = 2∫T(y) dy.
* Theorem 2.1 gives dW(F,Z) ≤ aγ₀ + aγ₁ + bγ₂ + γ₃.
* For v > 0, Remark 2.2 gives dW((F−EF)/√v,Z) ≤ aγ₁/v + bγ₂/v + γ₃/v^(3/2).

**Lean statement.** [WassTY.lean](../PoissonPolygons/Preliminaries/WassTY.lean) defines TY.Wasserstein21Remark22. It uses precisely the two Wasserstein conjuncts of TY.Theorem21Remark22 and the same marked configuration representation, moments and distance. TY.Wasserstein21Remark22.of_joint verifies the projection. No manuscript-specific estimate occurs in the assumption. The Wasserstein proof uses the separate argument directly. Its extended nonnegative supremum agrees with the real formulation when finite, which follows from the proved bound. The Lipschitz tests are integrable for the standardized square-integrable scores and standard Gaussian by |h(x)| ≤ |h(0)| + |x|.

**Application.** Manuscript L1520–1539, Poisson part. TY.unmarked_wass supplies singleton marks and checks their intensity. Body.wass_poisson checks the measurable counting extension and transfers the first and second differences using the almost-everywhere collision identities. Body.wass_estimate obtains centering, square integrability and the marked derivative domain from the reduction of Proposition 3.3. TY.gamma_pair uses a ≤ 1 and b ≤ 1/2 to dominate the first two terms by the already controlled five-integral expression divided by v. This numerical domination uses no Kolmogorov conclusion. TY.third_le uses the monotone L³ to L⁴ comparison after Minkowski. TY.cubic_integral proves γ₃ ≤ 2M³(ε⁻¹ + D)m using q³ ≤ q + q⁴, summation of the m individual integrals and the fourth-moment part of Lemma 3.2 with constant D.

Body.unit_wasserstein uses Lemma 3.1 for both scores and Pardon.Section9 as an explicit premise. Given m ≤ D₀L and v ≥ cL, the cubic rate term m/v^(3/2) is at most √(D₀/c)√m/v. The expectation bounds then give the claimed denominator for both scores. An upper variance estimate is unnecessary. Body.wasserstein_push transports each Lipschitz expectation under pushforward and positive scaling. Body.uniform_wasserstein and Body.uniform_wasserstein_realization quantify the constants before the body, intensity, law and score.

Body.remark4_1_poisson uses the two accepted inputs verbatim.
TY.Wasserstein21Remark22.of_joint projects the two Wasserstein assertions
from TY.Theorem21Remark22. The projected proposition is internal to that
proof and supplies no additional assumption.

## Section 4 and Corollary 1.2

In addition to the joint TY assertion the binomial theorem explicitly takes
Section9Full, Equation14, Moment2012 and Equation39. The first implies
Section9 by projection in RateJoint. The two binomial estimates do not feed
back into Theorem 1.1.

### Pardon.Equation39

J. Pardon, *Central limit theorems for uniform model random polygons*,
J. Theor. Probab. 25 (2012), 823–833, [equation (3.9), p. 7 of the author
version](https://arxiv.org/pdf/1110.5656#page=7). For n trials of success
probability p in [0,1], the sum over all nonnegative k of the absolute
differences of the binomial and Poisson(np) probability masses is at most
2p. The binomial coefficient vanishes above n. Pardon credits W. Vervaat,
Statistica Neerlandica 23 (1969), 79–86. The registered input is the
display in Pardon, checked directly, with no separate appeal to the
negative binomial case or to a coupling theorem. See CountTV.lean for the
Lean type. The zero-trial case gives identical point masses.

Body.WetCoupling.tv_defect passes to half the sum via the
common minimum. BinMix couples residual mass, BinJoint shares the draws
and BinThin identifies the Poisson mixture. Body.wet_coupling
uses p equal to the wet area in a body of area one. Body.wet_hulls
proves the deterministic conclusion on the intersection of the good events.

### Binomial moment and distance transfer

John Pardon, *Central limit theorems for uniform model random polygons*, Journal of Theoretical Probability **25** (2012), 823–833. Checked [arXiv:1110.5656v1](https://arxiv.org/pdf/1110.5656v1), p. 1 for the models, p. 9 immediately before (3.26) for the relative expectation estimate in the proof of Lemma 3.2 and p. 10 for (3.31) in the proof of Lemma 3.3. These are proof-level bounds. For each δ>0 there exist positive Cδ and nδ such that, for all integers n≥nδ, every planar convex K of area n, and X=N or A, compare X(P_K) from n iid uniforms with X(Π_K) from a unit intensity Poisson process. Writing x,u and y,v for their means and variances respectively, |x−y| ≤ Cδ n^(−1+δ)y and |u−v| ≤ Cδ n^(−1+δ) max(y²,v). Constants simultaneous for two choices follow by taking maxima.

`Pardon.Moment2012` in `RateComparison` uses arbitrary bounded convex S of positive integer area, a body representing its closure for the finite configuration type, the original S for both laws and missed area, and a general realization for the Poisson law. The definitions on p. 1 give vertex count and complement area, interpreted literally in Lean via extreme points and set difference also on empty and lower-dimensional hulls. The text does not separately spell out all such events. No identity from the proof conditioning on a boundary point in degenerate cases is an input.

`Body.moment2012_body` applies the statements to a compact K, `Body.moment2012_scaled` transports laws and statistics and uses δ=1/6. `Body.poisson_moments_unit` and `Body.poisson_moments` derive (4.1) from `Pardon.Section9Full` and `Pardon.Equation14`. `Body.binomial_moments` chooses simultaneous constants and thresholds, with log n ≥ 1 and √n ≥ 2 C⁵. `Rate.moments`, `Rate.comparable`, `Rate.relative` supply (4.3), the comparisons and (4.4). `Rate.wasserstein_cost` includes the intermediate logarithmic estimate. `Rate.kolmogorov` and `Rate.wasserstein` give explicit factors relative to the binomial count. `Body.binomial_estimates` combines the conditional moment estimates with `TY.Theorem21Remark22` via `Body.poisson_joint_unit`, the two marginal transfer inequalities, the hull coupling and identification of the Poisson mixture. `Body.binomial_rescale` transports both distances back to arbitrary positive area and removes the positive normalization factor on the area score. The hull rate and mixture law are internal premises of this reduction and require separate proofs.

Body.hull_rate and Body.poissonLaw_isPoisson discharge those two internal
premises in Body.corollary1_2. Body.binomial_realization verifies the iid
law from independence and the uniform marginal distributions. The two
metrics share one constant and one threshold for both scores.

### I1, I3 and I5

The uniform part of I1 and the simultaneous Poisson moment comparison of I3 are proved in `Body.intro_moments` from `Pardon.Section9Full` and `Pardon.Equation14`. Intensity r is positive real and the threshold applies to r|K|. Both comparisons for the area score are displayed with factors r and r². The earlier central limit theorems mentioned for historical background are not premises.

**Fixed shapes.** John Pardon, *Central limit theorems for random polygons in an arbitrary convex set*, Ann. Probab. 39 (2011), 881–903, DOI 10.1214/10-AOP568. Checked [electronic reprint, arXiv:1003.4209v3, p. 2](https://arxiv.org/pdf/1003.4209#page=2), the remark following (1.4). This explicitly identifies the two classes achieving the lower and upper missed-area orders. `Pardon.Equation14Sharp` in `ExtremalShape` records the sharp directions of this remark, separately from the already registered universal bounds of (1.4). For each fixed planar body S, at large area V of D=√r S, r>0, the unit-intensity missed area in D satisfies E[A]≥c(S)V^(1/3) if ∂S is C² with nonvanishing curvature, and E[A]≤C(S) log V if S is polygonal. The threshold may depend on S. Constants are chosen before the dilation, probability space and process. The statement concerns orders, without leading coefficients. Using the cited Poisson formulation avoids importing a binomial asymptotic as if it directly concerned Poisson samples. The remark itself is an external input, without a verification of its underlying classical proofs.

The representation is by compact convex sets with nonempty interior. `Curved` uses regular local C² defining functions and the usual positive second fundamental form condition on nonzero tangent vectors. For a sublevel defining function the second fundamental form with convex sign is the Hessian on tangent vectors divided by the positive gradient length. `Polygonal` uses finite intersections of closed half-planes. These are geometric definitions, without moment or rate assumptions. `curved_exists` and `polygonal_exists` verify a disk and a triangle of area one. `shape_moments` transports the unit-process input to the original body. `shape_order` absorbs fixed volume into constants, including the additive log-volume term. Both use the Poisson expectation comparison of I3.

**Extrema.** `Body.vertexRange` is the image over all area-one bodies. `vertex_extrema` proves boundedness in both directions and uses actual sInf and sSup. `extremal_transfer` combines the universal estimates with the two verified shape witnesses. `poisson_extrema` and `binomial_extrema` use the respective two-sided Kolmogorov estimates and explicit laws to establish the infimum of order r^(−1/6) and supremum of order (log r)^(−1/2), with r real for Poisson and integer for binomial. Neither asserts attainment. The sharp shape input does not enter the main theorem, the binomial corollary or the uniform comparison.

**Fixed-body conclusions.** `Body.poisson_shape` for every fixed positive-area body and `Body.binomial_shape` for every fixed area-one body use `shapeScale` and `shapeEstimates`. With q=r^(1/3) for the smooth class or q=log r for the polygonal class they give vertex means of order q, missed-area means of order q/r, two-sided vertex Kolmogorov bounds of order 1/√q and upper area bounds of that order. In the binomial case r=n. The smooth rates q/r and 1/√q are written as ratios equivalent to r^(−2/3) and r^(−1/6). These statements give two-sided orders and do not establish convergence of a leading coefficient.

### Conditional consequences for other growth profiles

The existence of the particular almost polygonal examples is outside this verification. The cited [Thäle–Winter preprint](https://arxiv.org/abs/2611.16052) supplies no assumption in the main theorems. The statements below concern transfer from specified growth hypotheses.

**Verified transfer.** In namespace `PoissonPolygons.Body.Growth`, `Comparable` is eventual positive two-sided comparison by constants, `Rates` combines that conclusion for the standardized vertex distance with the upper bound for standardized missed area, and `Exponent` is convergence of a log ratio to a real number. All rate implications use the corresponding normal approximation and expectation inputs explicitly. Constants may depend on the fixed body and its expectation comparison. The intensity-indexed probability laws need only satisfy the stated Poisson condition at each positive intensity. There is no joint law in the intensity parameter.

1. `unique` identifies Poisson laws on a unit body by probabilities of finite disjoint count profiles. Finite families of Borel sets are refined by Boolean atoms. Approximating in symmetric difference under the sum of the two measures extends equality to the configuration sigma field. The independent companion result `domination` gives \(P_r\le eP_t\) for \(0\le r\le t\le r+1\) by the same count profiles. It yields `sandwich` but the manuscript route uses `sandwich_mecke`.
2. `mecke_compare` uses uniqueness, the exact identity for the Poisson mixture and monotonicity of expected missed area to obtain \(\nu_t\le 2\nu_r\) for \(r\le t\le 2r\). At unit area this bounds the real-intensity expectation below by a constant times the binomial expectation at the **ceiling**, and above by a constant times the binomial expectation at the **floor**, after the integer comparison. `normalize_law` and `sandwich_body` rescale a general body, replacing intensity by intensity times its area and preserving the vertex count.
3. `prescribed` transfers any growth profile stable under these two roundings. `intermediate` proves stability and evaluates the reciprocal square root for every power-log product \(x^b(\log x)^c\). Its rate exponents are \(-b/2,-c/2\). Substituting \((\beta,-\gamma),(0,1+\beta),(1/3,-\gamma)\) yields the three displayed orders with their stated signs.
4. `oscillating` proves both nonexistence claims from the binomial expectation hypothesis. Restricting the real intensity to \(n/v\) makes the two rounded integers agree. A real-intensity exponent would then force the binomial one. Since multiplicative factors bounded above and below by positive constants contribute vanishing normalized logarithms, any distance exponent would force a vertex expectation exponent equal to minus twice that exponent. The argument does not assert a lower bound for missed-area distances.

**General deficit criterion.** The new analytic bridge for Theorem 3.7 uses only the positivity and differentiability of \(h\) on its specified interval, monotonicity of \(v_h\) sufficiently near zero, and \(v_h(t)/t\to\infty\). The extra concavity and limit-zero conditions in the realization theorem remain requirements when invoking *existence*. They are unnecessary for this separate stability implication. Define
\[
w(y)=y^3h(y^{-3}),\qquad g(x)=x h(1/x)=w(x^{1/3}).
\]
By the chain rule \(w'(y)=v_h(1/y)\). This is positive and nonincreasing for large \(y\), so \(w\) is eventually increasing and concave. If positivity, monotonicity and concavity hold on \([a,\infty)\), with \(a>0\), and \(x,y\ge2a\), \(y\le Cx\), \(C>0\), the adjacent secants at \(a,x,y\) for \(y>x\) yield \(w(y)\le (1+2C)w(x)\). For \(y\le x\) monotonicity suffices. Comparing in both directions proves stability after replacing the argument of \(g\) with any positive comparable argument, including both roundings of \(vx\) and the Efron shift. Theorems `transform_concavity`, `concave_bound`, `growth_compare`, `growth_stable`, `shifted` and `deficit_rates` formalize these steps. In particular a binomial vertex expectation of order \((n/v)h(v/(n-1))\) yields a Poisson expectation of order \(g(\lambda)\) and the corresponding rate \(1/\sqrt g\) in both models.

`efron_body` rescales the unit-body identity to arbitrary area. For \(n\ge1\), the vertex expectation is exactly \(n/v\) times the expected missed area at sample size \(n-1\). Accordingly `efron_order` and `deficit_area_rates` allow one to start directly from a binomial expected missed-area comparison with \(h(v/n)\). This last comparison remains an explicit premise in the application to a prescribed body. None of these proofs assumes the existence of an almost polygonal body with a given deficit.
