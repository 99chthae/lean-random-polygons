module
public import PoissonPolygons.Preliminaries.RateDraw
public import PoissonPolygons.Preliminaries.RateScaled
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section

/-- Pardon (2012), proof of Lemma 3.2 and equation (3.31).
T bundles the closure only to host finite configurations. The draws,
intensity, area and scores are defined using the original set S. -/
def Moment2012 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < n₀ ∧
  ∀ n : ℕ, n₀ ≤ n → ∀ S : Set Plane, BoundedConvex S → volume.real S = n →
    ∀ T : Body, T.carrier = closure S →
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (η : Ω → Config), PolygonProcess S P η →
    ∀ F, F = polygonN ∨ F = polygonA S →
    let I := T.iidLaw ((volume S)⁻¹ • volume.restrict S) n
    let X := F ∘ (Subtype.val : T.States → Config)
    let Y := F ∘ η
    |(∫ s, X s ∂I) - ∫ s, Y s ∂P| ≤ C * (n:ℝ)^(-1+δ) * (∫ s, Y s ∂P) ∧
    |variance X I - variance Y P| ≤ C * (n:ℝ)^(-1+δ) * max ((∫ s, Y s ∂P)^2) (variance Y P)

end
end PoissonPolygons.Pardon

namespace PoissonPolygons.Body
public section
open Pardon

theorem moment2012_body (h : Moment2012.{0}) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 2 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ (K : Body), K.V = n →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P], K.IsUnitPoisson P →
    ∀ F, F = K.vertices ∨ F = K.areaMissed →
    let I := K.iidLaw K.uniformDraw n
    |(∫ s, F s ∂I) - ∫ s, F s ∂P| ≤ C * (n:ℝ)^(-5/6:ℝ) * (∫ s, F s ∂P) ∧
    |variance F I - variance F P| ≤ C * (n:ℝ)^(-5/6:ℝ) * max ((∫ s, F s ∂P)^2) (variance F P) := by
  obtain ⟨C,m,hC,_,H⟩ := h (1/6) (by norm_num)
  refine ⟨C,max 2 m,hC,le_max_left _ _,?_⟩
  intro n hn K hV P _ hp F hF
  have hh := H n ((le_max_right _ _).trans hn) K.carrier ⟨K.compact.isBounded,K.convex⟩
    hV K K.compact.isClosed.closure_eq.symm K.States P Subtype.val hp.polygonProcess
  rw [show (-1:ℝ)+1/6 = -5/6 by norm_num] at hh
  rcases hF with rfl|rfl
  · exact hh _ (Or.inl rfl)
  exact hh _ (Or.inr rfl)

theorem moment2012_scaled (h : Moment2012.{0}) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 2 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ (K : Body), K.V = 1 →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal n • volume.restrict K.carrier) →
    ∀ F, F = K.vertices ∨ F = (fun s => (n:ℝ) * K.areaMissed s) →
    |(∫ s, F s ∂K.binLaw n) - ∫ s, F s ∂P| ≤ C * (n:ℝ)^(-5/6:ℝ) * (∫ s, F s ∂P) ∧
    |variance F (K.binLaw n) - variance F P| ≤
      C * (n:ℝ)^(-5/6:ℝ) * max ((∫ s, F s ∂P)^2) (variance F P) := by
  obtain ⟨C,m,hC,hm,G⟩ := moment2012_body h
  refine ⟨C,m,hC,hm,?_⟩
  intro n hn K hV P _ hp F hF
  have hr' : 2 ≤ (n:ℝ) := by exact_mod_cast hm.trans hn
  have hr : 0 < (n:ℝ) := by linarith
  let T := K.scaled hr
  let t := K.scaleState hr
  have ht : Measurable t := K.scaleState_meas hr
  letI : IsProbabilityMeasure (P.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  letI := K.bin_prob hV n
  have hVT : T.V = n := by rw [show T.V = (n:ℝ)*K.V from K.scaled_volume hr,hV,mul_one]
  obtain ⟨d⟩ := T.division_exists (hr'.trans_eq hVT.symm) equation52
  obtain ⟨hN,hA⟩ := T.global_measurable d
  obtain ⟨Y,hY,hmeas,rfl⟩ : ∃ Y : T.States → ℝ, (Y = T.vertices ∨ Y = T.areaMissed) ∧
      Measurable Y ∧ F = Y ∘ t := by
    rcases hF with rfl|rfl
    · exact ⟨_,Or.inl rfl,hN,(funext (K.scaleState_vertices hr)).symm⟩
    exact ⟨_,Or.inr rfl,hA,(funext (K.scaleState_area hr)).symm⟩
  have hh := G n hn T hVT (P.map t) (scaled_poisson hr hp) Y hY
  dsimp only at hh
  have he : T.iidLaw T.uniformDraw n = (K.binLaw n).map t := (K.bin_scale hr hV n).symm
  rw [he,variance_map hmeas.aemeasurable ht.aemeasurable,
    variance_map hmeas.aemeasurable ht.aemeasurable,
    integral_map ht.aemeasurable hmeas.aestronglyMeasurable,
    integral_map ht.aemeasurable hmeas.aestronglyMeasurable] at hh
  exact hh

end
end PoissonPolygons.Body
