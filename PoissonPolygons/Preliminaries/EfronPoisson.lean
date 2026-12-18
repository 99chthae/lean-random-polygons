module
public import PoissonPolygons.Preliminaries.EfronMean
public import PoissonPolygons.Preliminaries.EfronMono
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem bin_vertices_int (hv : K.V = 1) (n : ℕ) :
    Integrable K.vertices (K.binLaw n) := by
  haveI := K.uniform_prob hv
  haveI := K.bin_prob hv n
  apply Integrable.mono' (integrable_const (n:ℝ)) K.statistics_measurable.1.aestronglyMeasurable
  unfold binLaw
  rw [← K.sample_map]
  apply (ae_map_iff (K.sample_meas n).aemeasurable
    (measurableSet_le K.statistics_measurable.1.norm measurable_const)).mpr
  cases n with
  | zero => exact ae_of_all _ fun x => by simp [vertices,sample,blank,Config.pts,vertexCount_empty]
  | succ n =>
    filter_upwards [K.sample_good hv n] with x hx
    rw [vertices,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    apply Nat.cast_le.mpr
    refine (vertexCount_le_card _).trans ?_
    rw [← Set.ncard_coe_finset,K.sample_pts x (fun i => (hx i).1)]
    simpa using Set.ncard_image_le (s := Set.univ) (f := x)

theorem mecke (hv : K.V = 1) (r : ℝ≥0) :
    (∫ s, K.vertices s ∂K.poiMix (volume.restrict K.carrier) r) =
      (r:ℝ) * ∫ s, K.areaMissed s ∂K.poiMix (volume.restrict K.carrier) r := by
  haveI := K.uniform_prob hv
  haveI := K.bin_prob hv
  have hh (f : K.States → ℝ) (hm : Measurable f) (hn : ∀ s, 0 ≤ f s)
      (hi : ∀ k, Integrable f (K.binLaw k)) :
      (∫ s, f s ∂K.poiMix (volume.restrict K.carrier) r) =
        (∑' k, poissonPMF r k * ENNReal.ofReal (∫ s, f s ∂K.binLaw k)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable,
      poiMix,lintegral_sum_measure]
    apply congrArg ENNReal.toReal
    refine tsum_congr fun k => ?_
    rw [lintegral_smul_measure,ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all _ hn)]
    rfl
  have ha (k : ℕ) : Integrable K.areaMissed (K.binLaw k) :=
    Integrable.mono' (integrable_const K.V) K.statistics_measurable.2.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (K.missed_bounds _).1]
                               exact (K.missed_bounds _).2)
  rw [hh _ K.statistics_measurable.1 (fun _ => Nat.cast_nonneg _) (K.bin_vertices_int hv),
    hh _ K.statistics_measurable.2 (fun _ => (K.missed_bounds _).1) ha,
    tsum_eq_zero_add' ENNReal.summable]
  have h0 : (∫ s, K.vertices s ∂K.binLaw 0) = 0 := by
    change (∫ s, K.vertices s ∂Measure.dirac K.blank) = 0
    rw [integral_dirac' _ _ K.statistics_measurable.1.stronglyMeasurable]
    simp [vertices,blank,Config.pts,vertexCount_empty]
  rw [h0,ENNReal.ofReal_zero,mul_zero,zero_add,← ENNReal.coe_toReal r,← ENNReal.toReal_mul,
    ← ENNReal.tsum_mul_left]
  apply congrArg ENNReal.toReal
  refine tsum_congr fun k => ?_
  rw [K.efron hv k,ENNReal.ofReal_mul (by positivity),← mul_assoc,← mul_assoc]
  congr 1
  change ENNReal.ofReal (poissonPMFReal r (k+1)) * _ =
    _ * ENNReal.ofReal (poissonPMFReal r k)
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul poissonPMFReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [poissonPMFReal,poissonPMFReal,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
end
end PoissonPolygons.Body
