module
public import PoissonPolygons.Preliminaries.ExtremalShape
public import PoissonPolygons.Preliminaries.RateAssembly
public import PoissonPolygons.Preliminaries.RateRescale
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Pardon

/-- Uniform comparison in the introduction, allowing any positive area. -/
theorem intro_moments (h9 : Section9Full.{0}) (h14 : Equation14.{0}) :
    ∃ H v : ℝ, 1 ≤ H ∧ 2 ≤ v ∧ ∀ (K : Body) (r : ℝ), 0 < r → v ≤ r*K.V →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
    let ν := ∫ s, K.vertices s ∂P
    1 ≤ ν ∧ log (r*K.V) / H ≤ ν ∧ ν ≤ H * (r*K.V)^(1/3:ℝ) ∧
    variance K.vertices P ∈ Icc (ν/H) (H*ν) ∧
    r * (∫ s, K.areaMissed s ∂P) ∈ Icc (ν/H) (H*ν) ∧
    r^2 * variance K.areaMissed P ∈ Icc (ν/H) (H*ν) := by
  obtain ⟨H,v,hH,hv,G⟩ := poisson_moments_unit h9 h14
  refine ⟨H,v,hH,hv,?_⟩
  intro K r hr ha P _ hp
  let T := K.scaled hr
  let t := K.scaleState hr
  have ht : Measurable t := K.scaleState_meas hr
  letI : IsProbabilityMeasure (P.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  have hVT : T.V = r*K.V := K.scaled_volume hr
  obtain ⟨hm,hA⟩ := T.statistics_measurable
  have hg := G T (ha.trans_eq hVT.symm) (P.map t) (scaled_poisson hr hp)
  have he : (∫ s, T.vertices s ∂P.map t) = ∫ s, K.vertices s ∂P := by
    rw [integral_map ht.aemeasurable hm.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall (K.scaleState_vertices hr))
  dsimp only at hg ⊢
  rw [hVT,he] at hg
  have hvx := (hg.2.2.2 _ (Or.inl rfl)).2
  have hax := hg.2.2.2 _ (Or.inr rfl)
  rw [variance_map hm.aemeasurable ht.aemeasurable,
    show T.vertices ∘ t = K.vertices from funext (K.scaleState_vertices hr)] at hvx
  rw [variance_map hA.aemeasurable ht.aemeasurable,
    show T.areaMissed ∘ t = fun s => r*K.areaMissed s from funext (K.scaleState_area hr),
    variance_const_mul,integral_map ht.aemeasurable hA.aestronglyMeasurable] at hax
  simp_rw [show ∀ s, T.areaMissed (t s) = r*K.areaMissed s from K.scaleState_area hr,
    integral_const_mul] at hax
  exact ⟨hg.1,hg.2.1,hg.2.2.1,hvx,hax⟩

/-- Fixed shape bounds, with the growth variable equal to total intensity. -/
theorem shape_moments (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (hs : Equation14Sharp.{0}) (K : Body) :
    ∃ c C v : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ v ∧ ∀ (r : ℝ), 0 < r → v ≤ r*K.V →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
    let ν := ∫ s, K.vertices s ∂P
    (Curved K.carrier → c*(r*K.V)^(1/3:ℝ) ≤ ν) ∧
    (Polygonal K.carrier → ν ≤ C*log (r*K.V)) := by
  obtain ⟨a,A,u,ha,hA,_,S⟩ := hs K.carrier K.compact K.convex K.full
  obtain ⟨H,v,hH,hv,G⟩ := intro_moments h9 h14
  have hh : 0 < H := by linarith
  refine ⟨a/H,H*A,max v u,by positivity,by positivity,hv.trans (le_max_left _ _),?_⟩
  intro r hr hr' P _ hp
  obtain ⟨hv',hu⟩ := max_le_iff.mp hr'
  have hg := (G K r hr hv' P hp).2.2.2.2.1
  let T := K.scaled hr
  let t := K.scaleState hr
  have ht : Measurable t := K.scaleState_meas hr
  letI : IsProbabilityMeasure (P.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  have hVT : T.V = r*K.V := K.scaled_volume hr
  have hP : T.IsUnitPoisson (P.map t) := scaled_poisson hr hp
  have h := S r hr (hu.trans_eq hVT.symm) T.States (P.map t) Subtype.val hP.polygonProcess
  change (Curved _ → a*T.V^(1/3:ℝ) ≤ ∫ s, T.areaMissed s ∂P.map t) ∧
    (Polygonal _ → (∫ s, T.areaMissed s ∂P.map t) ≤ A*log T.V) at h
  rw [hVT,integral_map ht.aemeasurable T.statistics_measurable.2.aestronglyMeasurable] at h
  simp_rw [show ∀ s, T.areaMissed (t s) = r*K.areaMissed s from K.scaleState_area hr,
    integral_const_mul] at h
  constructor
  · intro hx
    rw [div_mul_eq_mul_div,div_le_iff₀ hh,mul_comm _ H]
    exact (h.1 hx).trans hg.2
  intro hx
  rw [mul_assoc,mul_comm H]
  exact (div_le_iff₀ hh).mp (hg.1.trans (h.2 hx))

end
end PoissonPolygons.Body
