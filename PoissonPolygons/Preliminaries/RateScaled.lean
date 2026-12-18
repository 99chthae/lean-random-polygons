module
public import PoissonPolygons.Preliminaries.RatePoisson
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Pardon

/-- Equation (4.1) for the actual intensity n in a body of area one. -/
theorem poisson_moments (h9 : Section9Full.{0}) (h14 : Equation14.{0}) :
    ∃ H n₀ : ℝ, 1 ≤ H ∧ 2 ≤ n₀ ∧ ∀ (K : Body), K.V = 1 → ∀ n : ℝ, n₀ ≤ n →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal n • volume.restrict K.carrier) →
    let ν := ∫ s, K.vertices s ∂P
    1 ≤ ν ∧ log n / H ≤ ν ∧ ν ≤ H * n^(1/3:ℝ) ∧
    ∀ F, F = K.vertices ∨ F = (fun s => n * K.areaMissed s) →
    (∫ s, F s ∂P) ∈ Icc (ν/H) (H*ν) ∧ variance F P ∈ Icc (ν/H) (H*ν) := by
  obtain ⟨H,n₀,hH,h₀,G⟩ := poisson_moments_unit h9 h14
  refine ⟨H,n₀,hH,h₀,?_⟩
  intro K hV n hn P _ hp
  have hr : 0 < n := by linarith
  let T := K.scaled hr
  let t := K.scaleState hr
  have ht : Measurable t := K.scaleState_meas hr
  letI : IsProbabilityMeasure (P.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  have hVT : T.V = n := by rw [show T.V = n*K.V from K.scaled_volume hr,hV,mul_one]
  obtain ⟨d⟩ := T.division_exists ((h₀.trans hn).trans_eq hVT.symm) equation52
  obtain ⟨hm,ha⟩ := T.global_measurable d
  have he : (∫ s, T.vertices s ∂P.map t) = ∫ s, K.vertices s ∂P := by
    rw [integral_map ht.aemeasurable hm.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall (K.scaleState_vertices hr))
  have hg := G T (hn.trans_eq hVT.symm) (P.map t) (scaled_poisson hr hp)
  dsimp only at hg ⊢
  rw [hVT,he] at hg
  refine ⟨hg.1,hg.2.1,hg.2.2.1,?_⟩
  intro F hF
  obtain ⟨Y,hY,hmeas,rfl⟩ : ∃ Y : T.States → ℝ, (Y = T.vertices ∨ Y = T.areaMissed) ∧
      Measurable Y ∧ F = Y ∘ t := by
    rcases hF with rfl|rfl
    · exact ⟨_,Or.inl rfl,hm,(funext (K.scaleState_vertices hr)).symm⟩
    exact ⟨_,Or.inr rfl,ha,(funext (K.scaleState_area hr)).symm⟩
  have h := hg.2.2.2 Y hY
  rw [variance_map hmeas.aemeasurable ht.aemeasurable,
    integral_map ht.aemeasurable hmeas.aestronglyMeasurable] at h
  exact h

end
end PoissonPolygons.Body
