module
public import PoissonPolygons.Preliminaries.Binomial
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
public section

private theorem poisson_cross {r s : ℝ≥0} (hrs : r ≤ s) {n m : ℕ} (hm : n ≤ m) :
    poissonPMFReal s n * poissonPMFReal r m ≤ poissonPMFReal r n * poissonPMFReal s m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [poissonPMFReal,div_mul_div_comm,pow_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (r:ℝ)^k ≤ (s:ℝ)^k :=
    pow_le_pow_left₀ r.coe_nonneg (by exact_mod_cast hrs) k
  convert mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ exp (-s)*exp (-r)*(s:ℝ)^n*(r:ℝ)^n) using 1 <;> ring

/-- Pair the count indices in both orders. The products of the Poisson
weights are ordered even if the lower intensity vanishes. -/
theorem poisson_antitone {r s : ℝ≥0} (hrs : r ≤ s) {a : ℕ → ℝ} (ha : Antitone a)
    {R S : ℝ} (hr : HasSum (fun n => poissonPMFReal r n * a n) R)
    (hs : HasSum (fun n => poissonPMFReal s n * a n) S) : S ≤ R := by
  have H (n m : ℕ) :
      poissonPMFReal s n * (poissonPMFReal r m * a n) +
      poissonPMFReal r n * (poissonPMFReal s m * a m) ≤
      poissonPMFReal r n * (poissonPMFReal s m * a n) +
      poissonPMFReal s n * (poissonPMFReal r m * a m) := by
    rcases le_total n m with h|h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (poisson_cross hrs h)) (sub_nonneg.mpr (ha h))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (poisson_cross hrs h)) (sub_nonneg.mpr (ha h))]
  have hh (n : ℕ) := hasSum_le (H n)
    ((((poissonPMFRealSum r).mul_right (a n)).mul_left (poissonPMFReal s n)).add
      (hs.mul_left (poissonPMFReal r n)))
    ((((poissonPMFRealSum s).mul_right (a n)).mul_left (poissonPMFReal r n)).add
      (hr.mul_left (poissonPMFReal s n)))
  simp only [one_mul] at hh
  have hd := hasSum_le hh (hs.add ((poissonPMFRealSum r).mul_right S))
    (hr.add ((poissonPMFRealSum s).mul_right R))
  linarith

variable (K : Body)
theorem missed_bounds (x : K.States) :
    K.areaMissed x ∈ Icc 0 K.V :=
  ⟨measureReal_nonneg,measureReal_mono diff_subset K.compact.measure_ne_top⟩

theorem missed_bin_antitone (hv : K.V = 1) :
    Antitone (fun n : ℕ => ∫ x, K.areaMissed x ∂K.binLaw n) := by
  haveI := K.uniform_prob hv
  haveI := K.bin_prob hv
  have hm := K.statistics_measurable.2
  apply antitone_nat_of_succ_le
  intro n
  let μ := volume.restrict K.carrier
  change (∫ x, K.areaMissed x ∂(μ.prod (K.binLaw n)).map (Function.uncurry K.insertAt)) ≤ _
  rw [integral_map K.insertAt_meas.aemeasurable hm.aestronglyMeasurable]
  have hi : Integrable (fun z => K.areaMissed (Function.uncurry K.insertAt z))
      (μ.prod (K.binLaw n)) :=
    Integrable.mono' (integrable_const K.V) (hm.comp K.insertAt_meas).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (K.missed_bounds _).1]
                               exact (K.missed_bounds _).2)
  rw [integral_prod_symm _ hi]
  apply integral_mono_ae hi.integral_prod_right
    (Integrable.mono' (integrable_const K.V) hm.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (K.missed_bounds _).1]
                               exact (K.missed_bounds _).2))
  filter_upwards [hi.prod_left_ae] with x hx
  have he : (∫ _ : Plane, K.areaMissed x ∂μ) = K.areaMissed x := by simp [μ]
  refine le_trans (integral_mono_ae hx (integrable_const _) ?_) he.le
  filter_upwards [ae_restrict_mem K.compact.measurableSet] with p hp
  apply measureReal_mono _ (measure_ne_top_of_subset diff_subset K.compact.measure_ne_top)
  exact diff_subset_diff_right (convexHull_mono (𝕜 := ℝ)
    (show (x.val.pts : Set Plane) ⊆ ((K.insertAt p x).val.pts : Set Plane) from
      fun _ h => insertAt_subset x hp h))

theorem missed_antitone (hv : K.V = 1) {r s : ℝ≥0} (hrs : r ≤ s) :
    (∫ x, K.areaMissed x ∂K.poiMix (volume.restrict K.carrier) s) ≤
      ∫ x, K.areaMissed x ∂K.poiMix (volume.restrict K.carrier) r := by
  haveI := K.uniform_prob hv
  have h (t : ℝ≥0) : HasSum (fun n => poissonPMFReal t n * ∫ x, K.areaMissed x ∂K.binLaw n)
      (∫ x, K.areaMissed x ∂K.poiMix (volume.restrict K.carrier) t) := by
    have hi : Integrable K.areaMissed (K.poiMix (volume.restrict K.carrier) t) :=
      Integrable.mono' (integrable_const K.V) K.statistics_measurable.2.aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (K.missed_bounds _).1]
                                 exact (K.missed_bounds _).2)
    unfold poiMix at hi ⊢
    have he (n : ℕ) : (poissonPMF t n).toReal = poissonPMFReal t n :=
      ENNReal.toReal_ofReal poissonPMFReal_nonneg
    simpa only [integral_smul_measure,he,smul_eq_mul,binLaw] using hasSum_integral_measure hi
  exact poisson_antitone hrs (K.missed_bin_antitone hv) (h r) (h s)
end
end PoissonPolygons.Body
