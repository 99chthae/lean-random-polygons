module
public import PoissonPolygons.Preliminaries.Scaling

/-! # Transporting the Poisson law and standardization -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

private theorem indep_push {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {t : Ω → Ω'} (ht : Measurable t)
    {n : ℕ} {f : Fin n → Ω' → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (h : iIndepFun (fun i => f i ∘ t) P) : iIndepFun f (P.map t) := by
  letI : IsProbabilityMeasure (P.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)]
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hf i).comp ht).aemeasurable)] at h
  rw [Measure.map_map (measurable_pi_lambda _ hf) ht]
  refine h.trans (congrArg (fun m : Fin n → Measure ℝ≥0∞ => Measure.pi m) ?_)
  funext i
  exact (Measure.map_map (hf i) ht).symm

theorem scaled_poisson {K : Body} {P : Measure K.States} [IsProbabilityMeasure P]
    {r : ℝ} (hr : 0 < r)
    (hP : IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier)) :
    (K.scaled hr).IsUnitPoisson (P.map (K.scaleState hr)) := by
  have ht := K.scaleState_meas hr
  have hm := (dilate hr).continuous.measurable
  constructor
  · intro n A hA hdis
    apply indep_push ht (fun i => (Measure.measurable_coe (hA i)).comp (K.scaled hr).counting_meas)
    have h := hP.independent n (fun i => dilate hr ⁻¹' A i) (fun i => hm (hA i))
      (fun i j hij => (hdis hij).preimage _)
    change iIndepFun (fun i s => (K.scaled hr).counting (K.scaleState hr s) (A i)) P
    simp_rw [K.scaleState_counting hr]
    exact h
  · intro A hA n
    have hc : Measurable (fun s => (K.scaled hr).counting s A) :=
      (Measure.measurable_coe hA).comp (K.scaled hr).counting_meas
    rw [Measure.map_apply ht (measurableSet_eq_fun hc measurable_const),K.scaled_intensity hr A hA]
    have hu : (ENNReal.ofReal r • volume.restrict K.carrier) (dilate hr ⁻¹' A) ≠ ∞ := by
      rw [← K.scaled_intensity hr A hA,Measure.restrict_apply hA]
      exact ((measure_mono inter_subset_right).trans_lt (K.scaled hr).compact.measure_lt_top).ne
    rw [← hP.finite _ (hm hA) hu]
    congr 1
    ext s
    exact iff_of_eq (congrArg (fun z : ℝ≥0∞ => z = n) (K.scaleState_counting hr s A))

theorem standardized_push {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {t : Ω → Ω'} [IsProbabilityMeasure (P.map t)]
    (ht : Measurable t) {G : Ω' → ℝ} (hg : Measurable G)
    {F : Ω → ℝ} {a : ℝ} (ha : 0 < a) (he : ∀ s, G (t s) = a * F s) :
    variance G (P.map t) = a^2 * variance F P ∧
    normalDistance (P.map t) (standardized (P.map t) G) =
      normalDistance P (standardized P F) := by
  have hv : variance G (P.map t) = a^2 * variance F P := by
    rw [variance_map hg.aemeasurable ht.aemeasurable,
      show G ∘ t = fun s => a * F s from funext he,variance_const_mul]
  have hi : (∫ s, G s ∂P.map t) = a * ∫ s, F s ∂P := by
    rw [integral_map ht.aemeasurable hg.aestronglyMeasurable]
    simp_rw [he,integral_const_mul]
  have hz (s : Ω) : standardized (P.map t) G (t s) = standardized P F s := by
    unfold standardized centered
    rw [he,hi,hv,← mul_sub,sqrt_mul (sq_nonneg _),sqrt_sq ha.le,
      mul_div_mul_left _ _ ha.ne']
  have hm : Measurable (standardized (P.map t) G) :=
    (hg.sub measurable_const).div_const _
  refine ⟨hv,?_⟩
  unfold normalDistance
  congr 1
  funext x
  rw [measureReal_def,Measure.map_apply ht (measurableSet_le hm measurable_const)]
  simp only [preimage_setOf_eq,hz]
  rfl

end
end PoissonPolygons.Body
