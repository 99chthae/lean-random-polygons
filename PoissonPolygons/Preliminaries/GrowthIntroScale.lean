module
public import PoissonPolygons.Preliminaries.GrowthIntroMecke
public import PoissonPolygons.Preliminaries.GrowthIntroOrder
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open scoped NNReal Classical symmDiff
open MeasurableSpace Outside
namespace Growth
open Pardon

def mean (K : Body) (P : Measure K.States) := ∫ s, K.vertices s ∂P
def bin (K : Body) (n : ℕ) := K.iidLaw K.uniformDraw n
def binMean (K : Body) (n : ℕ) := mean K (bin K n)

theorem normalize_law (K : Body) {r : ℝ} (hr : 0 < r)
    {P : Measure K.States} [IsProbabilityMeasure P]
    (hp : IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier)) :
    let h := inv_pos.mpr K.V_pos
    IsPoisson (P.map (K.scaleState h)) (K.scaled h).counting
      (ENNReal.ofReal (r*K.V) • volume.restrict (K.scaled h).carrier) := by
  let h := inv_pos.mpr K.V_pos
  let J := K.scaled h
  have hV : J.V = 1 := (K.scaled_volume h).trans (inv_mul_cancel₀ K.V_pos.ne')
  haveI := J.uniform_prob hV
  have he (A : Set Plane) (ha : MeasurableSet A) :
      (ENNReal.ofReal (r*K.V) • volume.restrict J.carrier) A =
      (ENNReal.ofReal r • volume.restrict K.carrier) (dilate h ⁻¹' A) := by
    rw [Measure.smul_apply,K.scaled_intensity h A ha,Measure.smul_apply,Measure.smul_apply,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul (mul_pos hr K.V_pos).le,
      mul_inv_cancel_right₀ K.V_pos.ne']
  apply poisson_law (K.scaleState_meas h)
  refine ⟨J.counting_meas.comp (K.scaleState_meas h),
    fun s => ⟨show SigmaFinite (J.counting (K.scaleState h s)) from inferInstance, fun A hA => Or.inr ⟨_,J.counting_apply _ A hA⟩⟩,?_,?_,?_⟩
  · intro n A ha hd
    simp only [Function.comp_apply,K.scaleState_counting h]
    exact hp.independent n _ (fun i => (dilate h).continuous.measurable (ha i))
      (fun i j hij => (hd hij).preimage _)
  · intro A ha hf k
    rw [he A ha] at hf ⊢
    simp only [Function.comp_apply,K.scaleState_counting h]
    exact hp.finite _ ((dilate h).continuous.measurable ha) hf k
  intro A _ hA
  exact False.elim ((ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top (volume.restrict J.carrier) A)) hA)

theorem sandwich_body (h9 : Section9Full.{0}) (h14 : Equation14.{0}) (h12 : Moment2012.{0})
    (K : Body) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      ∀ (P : Measure K.States) [IsProbabilityMeasure P],
      IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
      mean K P ∈ Icc (binMean K ⌈r*K.V⌉₊ / C) (C * binMean K ⌊r*K.V⌋₊) := by
  let h := inv_pos.mpr K.V_pos
  let J := K.scaled h
  have hV : J.V = 1 := (K.scaled_volume h).trans (inv_mul_cancel₀ K.V_pos.ne')
  have ht := K.scaleState_meas h
  have he (P : Measure K.States) :
      (∫ s, J.vertices s ∂P.map (K.scaleState h)) = mean K P := by
    rw [integral_map ht.aemeasurable J.statistics_measurable.1.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall (K.scaleState_vertices h))
  have hb (n : ℕ) : (∫ s, J.vertices s ∂J.binLaw n) = binMean K n := by
    have e : J.uniformDraw = volume.restrict J.carrier := by
      rw [uniformDraw,J.unit_volume hV,inv_one,one_smul]
    have H := he (bin K n)
    unfold bin at H
    rw [K.iid_scale h,K.uniform_scale h,e] at H
    exact H
  obtain ⟨C,hC,H⟩ := sandwich_mecke h9 h14 h12
  refine ⟨C,hC,?_⟩
  have hh : Tendsto (fun r : ℝ => r*K.V) atTop atTop :=
    tendsto_id.atTop_mul_const K.V_pos
  filter_upwards [hh.eventually H,eventually_gt_atTop 0] with r hr h₀
  intro P _ hp
  haveI : IsProbabilityMeasure (P.map (K.scaleState h)) :=
    Measure.isProbabilityMeasure_map ht.aemeasurable
  have hs := hr J hV _ (normalize_law K h₀ hp)
  rwa [he,hb,hb] at hs

end Growth
end
end PoissonPolygons.Body
