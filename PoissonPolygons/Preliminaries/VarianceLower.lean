module
public import PoissonPolygons.Preliminaries.VariancePacking
public import PoissonPolygons.Preliminaries.VarianceTests
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Pardon


/-- Uniform reduction to centered bounded tests indexed by cap normals.
Orthogonality is needed only below a fixed overlap threshold. -/
theorem variance_lower {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (P : Measure K.States)
    [IsProbabilityMeasure P] (F : K.States → ℝ), MemLp F 2 P →
    ∀ T : Angle → K.States → ℝ, (∀ a, Measurable (T a)) → (∀ a s, |T a s| ≤ 1) →
    (∀ a, (∫ s, T a s ∂P) = 0) → (∀ a, c ≤ ∫ s, F s * T a s ∂P) →
    (∀ a b, volume.real (K.unitCap hv a ∩ K.unitCap hv b) < ε →
      (∫ s, T a s * T b s ∂P) = 0) → δ * K.L hv ≤ variance F P := by
  obtain ⟨D,hD,H⟩ := separated_directions hε
  refine ⟨c^2 / D,by positivity,?_⟩
  intro K hv P _ F hf T hm hb hz hcov ho
  obtain ⟨n,u,hn,hu⟩ := H K hv
  refine le_trans ?_ (variance_tests hc hf (fun i => T (u i)) (fun i => hm _)
    (fun i => hb _) (fun i => hz _) (fun i => hcov _) (fun i j h => ho _ _ (hu i j h)))
  rw [div_mul_eq_mul_div,div_le_iff₀ hD,mul_assoc,mul_comm _ D]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

end
end PoissonPolygons.Body
