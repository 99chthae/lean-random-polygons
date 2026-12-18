module
public import PoissonPolygons.Preliminaries.TestMean
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body.TestData
@[expose] public section
variable {K : Body} {c : ℝ} (d : TestData K c) {P : Measure K.States} [IsProbabilityMeasure P]

theorem peel (hp : K.IsUnitPoisson P) {A : Set Plane} (hm : MeasurableSet A)
    {G : K.States → ℝ} (hG : Measurable G) (h : ∀ s, G (K.keep Aᶜ s) = G s) (n : ℝ≥0∞) :
    (∫ s, G s * hit A n s ∂P) = (∫ s, G s ∂P) * prob P A n := by
  have hi : IndepFun G (hit A n) P := independent hp hm hG h (bit_meas n)
  rw [hi.integral_fun_mul_eq_mul_integral hG.aestronglyMeasurable
    (hit_meas hm n).aestronglyMeasurable,hit_integral hm]

theorem success (hp : K.IsUnitPoisson P) :
    (∫ s, d.good s * hit d.D 1 s ∂P) =
      prob P d.A 1 * (prob P d.B 1 * (prob P d.rest 0 * prob P d.D 1)) := by
  have ha : Disjoint d.A d.rest := disjoint_left.mpr fun _ hx hy => hy.2 (Or.inl (Or.inl hx))
  have hb : Disjoint d.B d.rest := disjoint_left.mpr fun _ hx hy => hy.2 (Or.inl (Or.inr hx))
  rw [peel hp d.mD d.good_meas d.good_keep]
  have h : (∫ s, d.good s ∂P) = prob P d.A 1 * (prob P d.B 1 * prob P d.rest 0) := by
    simp only [good,mul_comm (hit d.A 1 _)]
    rw [peel hp d.mA ((hit_meas d.mB 1).mul (hit_meas d.mr 0))
      (fun s => by rw [hit_keep d.mA d.mB d.ab,hit_keep d.mA d.mr ha])]
    simp only [mul_comm (hit d.B 1 _)]
    rw [peel hp d.mB (hit_meas d.mr 0) (hit_keep d.mB d.mr hb 0),hit_integral d.mr]
    ring
  rw [h]
  ring

omit [IsProbabilityMeasure P] in
theorem poisson (hp : K.IsUnitPoisson P) {A : Set Plane} (hm : MeasurableSet A)
    (hs : A ⊆ K.carrier) (n : ℕ) :
    prob P A n = exp (-volume.real A) * (volume.real A)^n / n.factorial := by
  unfold prob Measure.real
  rw [hp.finite A hm n,Measure.restrict_apply hm,inter_eq_self_of_subset_left hs]
  change (ENNReal.ofReal (poissonPMFReal (volume A).toNNReal n)).toReal = _
  rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg,poissonPMFReal]
  rfl

omit [IsProbabilityMeasure P] in
theorem pzero (hp : K.IsUnitPoisson P) {A : Set Plane} (hm : MeasurableSet A)
    (hs : A ⊆ d.U) : exp (-1) ≤ prob P A 0 := by
  have h := poisson hp hm (hs.trans d.sub) 0
  have H := measureReal_mono (μ:=volume) hs (measure_ne_top_of_subset d.sub K.compact.measure_ne_top)
  rw [d.vol] at H
  norm_num at h
  rw [h]
  exact exp_le_exp.mpr (neg_le_neg H)

omit [IsProbabilityMeasure P] in
theorem pone (hp : K.IsUnitPoisson P) {A : Set Plane} (hm : MeasurableSet A)
    (hs : A ⊆ d.U) (_hc : 0 < c) (h : c ≤ volume.real A) :
    c * exp (-1) ≤ prob P A 1 := by
  have he := poisson hp hm (hs.trans d.sub) 1
  have H := measureReal_mono (μ:=volume) hs (measure_ne_top_of_subset d.sub K.compact.measure_ne_top)
  rw [d.vol] at H
  norm_num at he
  rw [he,mul_comm (exp _)]
  exact mul_le_mul h (exp_le_exp.mpr (neg_le_neg H)) (exp_pos _).le measureReal_nonneg

theorem success_lower (hp : K.IsUnitPoisson P) (hc : 0 < c) :
    eps c ≤ c * prob P d.D 0 * (∫ s, d.good s * hit d.D 1 s ∂P) := by
  rw [success d hp,eps]
  have hd := d.pone hp d.mD d.dU hc d.vd
  have ha := d.pone hp d.mA d.aU hc d.va
  have hb := d.pone hp d.mB d.bU hc d.vb
  have hr := d.pzero hp d.mr diff_subset
  have hz := d.pzero hp d.mD d.dU
  have h : 0 < c * exp (-1) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hz hc.le)
    (mul_le_mul ha (mul_le_mul hb (mul_le_mul hr hd h.le measureReal_nonneg)
      (by positivity) measureReal_nonneg) (by positivity) measureReal_nonneg)
    (by positivity) (mul_nonneg hc.le measureReal_nonneg)

end
end PoissonPolygons.Body.TestData
