module
public import PoissonPolygons.Preliminaries.MixSingle
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical ComplexConjugate RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem poisson_char (r : ℝ≥0) (t : ℝ) :
    charFun ((poissonPMF r).toMeasure.map (fun k : ℕ => (k:ℝ))) t =
      Complex.exp (r * (waves t-1)) := by
  have H : Integrable (fun k : ℕ => waves (t*k)) (poissonPMF r).toMeasure :=
    Integrable.mono' (integrable_const (1:ℝ)) (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun k => (waves_norm _).le)
  rw [charFun_apply,integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  change (∫ k : ℕ, waves (t*k) ∂(poissonPMF r).toMeasure) = _
  rw [integral_countable' H,← poisson_series]
  refine tsum_congr fun k => ?_
  rw [Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  congr 1
  unfold waves
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem mix_finite (hv : K.V = 1) (n : ℝ≥0) {A : Set Plane} (ha : MeasurableSet A) (k : ℕ) :
    K.poiMix (volume.restrict K.carrier) n {s | K.counting s A = k} =
      poissonPMF (((ENNReal.ofReal (n:ℝ) • volume.restrict K.carrier) A).toNNReal) k := by
  haveI := K.uniform_prob hv
  let r := ((ENNReal.ofReal (n:ℝ) • volume.restrict K.carrier) A).toNNReal
  have he : (K.poiMix (volume.restrict K.carrier) n).map (K.number A) =
      (poissonPMF r).toMeasure.map (fun k : ℕ => (k:ℝ)) := by
    apply Measure.ext_of_charFun
    ext1 t
    rw [K.char_number hv n ha, poisson_char]
    simp [r,Measure.smul_apply,Measure.real,ENNReal.coe_toNNReal_eq_toReal,mul_assoc]
  have h := congrArg (fun m : Measure ℝ => m {(k:ℝ)}) he
  dsimp only at h
  rw [Measure.map_apply (K.number_meas ha) (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show (fun j : ℕ => (j:ℝ)) ⁻¹' {(k:ℝ)} = {k} by ext; simp,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
  refine Eq.trans (congrArg (K.poiMix (volume.restrict K.carrier) n) ?_) h
  ext s
  simp [number,K.counting_apply _ A ha]
end
end PoissonPolygons.Body
