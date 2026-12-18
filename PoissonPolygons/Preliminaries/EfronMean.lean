module
public import PoissonPolygons.Preliminaries.EfronCount
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem efron (hv : K.V = 1) (n : ℕ) :
    (∫ s, K.vertices s ∂K.binLaw (n+1)) =
      (n+1:ℝ) * ∫ s, K.areaMissed s ∂K.binLaw n := by
  let μ := volume.restrict K.carrier
  let Q := Measure.pi (fun _ : Fin (n+1) => μ)
  haveI : IsProbabilityMeasure μ := K.uniform_prob hv
  haveI := K.bin_prob hv n
  let f := K.uncovered.indicator (fun _ => (1:ℝ))
  have hm : Measurable f := measurable_const.indicator K.uncovered_meas
  have hj : Integrable f (μ.prod (K.binLaw n)) := (integrable_const _).indicator K.uncovered_meas
  have he (i : Fin (n+1)) :
      (∫ x, f (K.splitPoint i x) ∂Q) = ∫ s, K.areaMissed s ∂K.binLaw n := by
    have H := K.splitPoint_law hv i
    rw [← integral_map H.measurable.aemeasurable hm.aestronglyMeasurable,H.map_eq,
      ← K.uncovered_prob hv n]
    simp [f, integral_indicator K.uncovered_meas]
  unfold binLaw
  rw [← K.sample_map _ (n+1),integral_map (K.sample_meas _).aemeasurable
    K.statistics_measurable.1.aestronglyMeasurable]
  refine (integral_congr_ae ((K.sample_good hv n).mono (fun x hx => K.sample_count x hx))).trans ?_
  rw [integral_finset_sum _ (f := fun i x => f (K.splitPoint i x))
      (fun i _ => (K.splitPoint_law hv i).integrable_comp_of_integrable hj)]
  change (∑ i : Fin (n+1), ∫ x, f (K.splitPoint i x) ∂Q) = _
  simp_rw [he]
  simp [binLaw]
end
end PoissonPolygons.Body
