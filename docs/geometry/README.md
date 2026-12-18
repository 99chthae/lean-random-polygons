# Geometric supplements

The notes are project-authored LaTeX sources. Compile each twice with a standard LaTeX installation including AMS packages, geometry, hyperref and microtype. They are independent of the Lean build.

| Note | Content | Lean entry points |
|---|---|---|
| [Cap rotation, equality and moment bounds](Consolidated.tex) | Directional depth comparison, equality cases, nonsymmetric example and moment estimates | [Depth](../../PardonAudit/CapPlanar.lean), [equality](../../PardonAudit/CapEquality.lean), [comparison](../../PoissonPolygons/Preliminaries/SectionNine.lean) |
| [Geometric estimates](Geometry.tex) | Section growth, affine normalization, quarter-mass inequality and adjacent caps | [Growth](../../PardonAudit/Growth.lean), [standard position](../../PardonAudit/Standard.lean), [sweep](../../PardonAudit/Sweep.lean), [sharpness](../../PardonAudit/Sharp.lean) |
| [A cap inclusion and the integral estimate in Pardon's Lemma 7.4](Note.tex) | Counterexample to an intermediate inference and independent proofs of the estimates | [Example](../../PardonAudit/TriangleMass.lean), [intersection estimate](../../PardonAudit/Intersection.lean), [repair](../../PardonAudit/Repair.lean) |

The independent derivation of the bound associated with (6.7) in Section 6 of *Geometric estimates* is a paper argument only. The principal Lean proofs use the direct depth comparison with constant 136. The equality characterization appears in the consolidated note.

## The inference following (7.7)

In [Pardon, Annals of Probability 39 (2011), pp. 881–903](https://doi.org/10.1214/10-AOP568), the proof of Lemma 7.4 uses witnesses in the first and last thirds of an angular interval, divided by affine mass. If their two depths are each below one, the union inclusion controls an intermediate depth by their sum. That sum can exceed one. The desired membership in both intermediate unit caps does not follow.

Section 2 of [the detailed note](Note.tex) uses triangles $|x|\le y\le R$ with $R\ge2$. The endpoint depths are strictly below one while both trisection depths exceed one. Since the area is $R^2$, an arbitrarily large area threshold does not exclude the example. The example concerns the inference. The union identity and the conclusion of Lemma 7.4 remain valid.

For the corrected proof use witnesses below **one half**. Their sum is below one. If one outer third contains no such sampled witness, the corresponding half-unit caps supply a lower bound for the sum of endpoint depths. The intersection estimate controls the second moment of their multiplicity function, and Cauchy–Schwarz bounds the area of their union from below. Integrating gives the required decay. The proof of Lemma 7.3 is independent of the disputed step. The question about a compactness argument near (7.5) is separate and is not needed here.

## Equality

For a fixed cap area strictly between zero and total area, on a nonzero arc of length at most π equality in the rotation bound is equivalent to concurrence of the cutting lines. The common point bisects the chords. The semicircle case characterizes central symmetry at half area. On longer arcs equality is impossible. The library treats the optimal coefficient 1/4 and the sharp lower mass bound 4, including a nonsymmetric example of area greater than two. The precise hypotheses are in [CapEquality](../../PardonAudit/CapEquality.lean).
