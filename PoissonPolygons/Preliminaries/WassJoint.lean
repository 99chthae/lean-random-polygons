module
public import PoissonPolygons.Preliminaries.WassMain
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

theorem remark4_1_poisson
    (h9 : Pardon.Section9.{0})
    (hTY : TY.Theorem21Remark22.{0,0,0,0}) :
    ∃ C V₀ : ℝ, 0 < C ∧ 0 < V₀ ∧ ∀ (K : Body) (r : ℝ), 0 < r → V₀ ≤ r*K.V →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (η : Ω → K.States), Measurable η →
      IsPoisson P (K.counting ∘ η) (ENNReal.ofReal r • volume.restrict K.carrier) →
      ∀ F : Ω → ℝ, F = K.vertices ∘ η ∨ F = K.areaMissed ∘ η →
        0 < variance F P ∧ TY.wasserstein P (standardized P F) ≤
          ENNReal.ofReal (C / √(∫ ω, K.vertices (η ω) ∂P)) :=
  uniform_wasserstein_realization h9 (TY.Wasserstein21Remark22.of_joint hTY)

end
end PoissonPolygons.Body
