module
public import PoissonPolygons.Preliminaries.BinThin
public import Mathlib.Probability.Independence.CharacteristicFunction
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical ComplexConjugate RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem poisson_series (r : ℝ≥0) (z : ℂ) :
    (∑' k, (poissonPMF r k).toReal • z^k) = Complex.exp (r * (z-1)) := by
  rw [show (r:ℂ)*(z-1) = -(r:ℂ) + r*z by ring,Complex.exp_add,
    show Complex.exp ((r:ℂ)*z) = NormedSpace.exp ((r:ℂ)*z) by rw [Complex.exp_eq_exp_ℂ], ← (NormedSpace.expSeries_div_hasSum_exp ((r:ℂ)*z)).tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have eq : (poissonPMF r k).toReal = poissonPMFReal r k :=
    ENNReal.toReal_ofReal poissonPMFReal_nonneg
  rw [eq,poissonPMFReal,Complex.real_smul]
  push_cast
  ring

theorem mix_generate (hv : K.V = 1) (n : ℝ≥0) (f : K.States → ℂ) (g : Plane → ℂ)
    (hf : Measurable f) (hn : ∀ s, ‖f s‖ = 1) (hb : f K.blank = 1)
    (hi : ∀ s x, x ∈ K.carrier → x ∉ s.val.pts → f (K.insertAt x s) = g x * f s) :
    (∫ s, f s ∂K.poiMix (volume.restrict K.carrier) n) =
      Complex.exp (n * ((∫ x in K.carrier, g x) - 1)) := by
  let μ := volume.restrict K.carrier
  haveI : IsProbabilityMeasure μ := K.uniform_prob hv
  haveI := K.bin_prob hv
  have e (k : ℕ) : (∫ s, f s ∂K.binLaw k) = (∫ x, g x ∂μ)^k := by
    induction k with
    | zero => change (∫ s, f s ∂Measure.dirac K.blank) = _
              rw [integral_dirac' _ _ hf.stronglyMeasurable,hb,pow_zero]
    | succ k ih =>
      have hi' : Integrable (fun z => f (Function.uncurry K.insertAt z)) (μ.prod (K.binLaw k)) :=
        Integrable.mono' (integrable_const (1:ℝ))
          (hf.comp K.insertAt_meas).aestronglyMeasurable
          (ae_of_all _ (fun z => (hn _).le))
      change (∫ s, f s ∂(μ.prod (K.binLaw k)).map (Function.uncurry K.insertAt)) = _
      rw [integral_map K.insertAt_meas.aemeasurable hf.aestronglyMeasurable,
        integral_prod_symm _ hi',pow_succ',← ih,← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem K.compact.measurableSet,K.collision_null s] with x hx h'
      exact hi s x hx h'
  have H : Integrable f (K.poiMix (volume.restrict K.carrier) n) :=
    Integrable.mono' (integrable_const (1:ℝ)) hf.aestronglyMeasurable
      (ae_of_all _ fun s => (hn s).le)
  unfold poiMix at H ⊢
  rw [integral_sum_measure H]
  unfold binLaw at e
  simp_rw [integral_smul_measure,e]
  simpa [μ] using poisson_series n (∫ x, g x ∂μ)
end
end PoissonPolygons.Body
