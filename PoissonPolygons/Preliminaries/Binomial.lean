module
public import PoissonPolygons.Preliminaries.RateBin
public import PoissonPolygons.Preliminaries.HullBound
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

/-- Corollary 1.2 and the binomial assertion of Remark 4.1. -/
theorem corollary1_2 (h9 : Pardon.Section9Full.{0}) (h14 : Pardon.Equation14.{0})
    (h12 : Pardon.Moment2012.{0}) (hTY : TY.Theorem21Remark22.{0,0,0,0})
    (h39 : Pardon.Equation39) :
    ∃ C : ℝ, ∃ m : ℕ, 0 < C ∧ 2 ≤ m ∧ ∀ n : ℕ, m ≤ n → ∀ (K : Body) (F : K.States → ℝ),
      F = K.vertices ∨ F = K.areaMissed →
      let P := K.iidLaw K.uniformDraw n
      let ν := ∫ s, K.vertices s ∂P
      0 < ν ∧ 0 < variance F P ∧ normalDistance P (standardized P F) ≤ C/√ν ∧
        TY.wasserstein P (standardized P F) ≤ ENNReal.ofReal (C/√ν) :=
  binomial_estimates h9 h14 h12 hTY (hull_rate h9 h14 h39) poissonLaw_isPoisson

end
end PoissonPolygons.Body
