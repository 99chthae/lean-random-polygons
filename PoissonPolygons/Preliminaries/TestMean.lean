module
public import PoissonPolygons.Preliminaries.TestData
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body.TestData
@[expose] public section
variable {K : Body} {c : ℝ} (d : TestData K c) {P : Measure K.States} [IsProbabilityMeasure P]

theorem hit_eq (A : Set Plane) (n : ℝ≥0∞) :
    hit (K:=K) A n = {s | K.counting s A = n}.indicator (fun _ => (1:ℝ)) := by
  funext s
  simp [hit,bit,Set.indicator]

theorem hit_set {A : Set Plane} (hm : MeasurableSet A) (n : ℝ≥0∞) :
    MeasurableSet {s | K.counting s A = n} :=
  ((Measure.measurable_coe hm).comp K.counting_meas) (measurableSet_singleton n)

theorem hit_integrable {A : Set Plane} (hm : MeasurableSet A) (n : ℝ≥0∞) :
    Integrable (hit A n) P := by
  rw [hit_eq]
  exact (integrable_const _).indicator (hit_set hm n)

omit [IsProbabilityMeasure P] in
theorem hit_integral {A : Set Plane} (hm : MeasurableSet A) (n : ℝ≥0∞) :
    (∫ s, hit A n s ∂P) = prob P A n := by
  rw [hit_eq,integral_indicator (hit_set hm n),setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem independent (hp : K.IsUnitPoisson P) {A : Set Plane} (hm : MeasurableSet A)
    {G : K.States → ℝ} (hG : Measurable G) (h : ∀ s, G (K.keep Aᶜ s) = G s)
    {g : ℝ≥0∞ → ℝ} (hg : Measurable g) :
    IndepFun G (fun s => g (K.counting s A)) P := by
  have H := (hp.indep_keep hm).symm.comp hG hg
  rw [show G ∘ K.keep Aᶜ = G from funext h] at H
  exact H

theorem good_keep (s : K.States) : d.good (K.keep d.Dᶜ s) = d.good s := by
  have h : Disjoint d.D d.rest :=
    disjoint_left.mpr fun _ hx hy => hy.2 (Or.inr hx)
  simp only [good,hit_keep d.mD d.mA d.ad.symm,hit_keep d.mD d.mB d.bd.symm,hit_keep d.mD d.mr h]

theorem ortho (hp : K.IsUnitPoisson P) {G : K.States → ℝ}
    (hG : Measurable G) (h : ∀ s, G (K.keep d.Dᶜ s) = G s) :
    (∫ s, G s * d.T P s ∂P) = 0 := by
  let g := fun x => prob P d.D 0 * bit 1 x - prob P d.D 1 * bit 0 x
  have hg : Measurable g := (measurable_const.mul (bit_meas 1)).sub (measurable_const.mul (bit_meas 0))
  have hi := independent hp d.mD (hG.mul d.good_meas) (fun s => by rw [h,d.good_keep]) hg
  simp only [T,← mul_assoc (G _) (d.good _)]
  change (∫ s, G s * d.good s * g (K.counting s d.D) ∂P) = 0
  rw [hi.integral_fun_mul_eq_mul_integral (hG.mul d.good_meas).aestronglyMeasurable
    (hg.comp ((Measure.measurable_coe d.mD).comp K.counting_meas)).aestronglyMeasurable]
  have H : (∫ s, g (K.counting s d.D) ∂P) = 0 := by
    change (∫ s, prob P d.D 0 * hit d.D 1 s - prob P d.D 1 * hit d.D 0 s ∂P) = 0
    rw [integral_sub ((hit_integrable d.mD _).const_mul _) ((hit_integrable d.mD _).const_mul _),
      integral_const_mul,integral_const_mul,hit_integral d.mD,hit_integral d.mD]
    ring
  rw [H,mul_zero]

theorem mean (hp : K.IsUnitPoisson P) : (∫ s, d.T P s ∂P) = 0 := by
  simpa using d.ortho hp (G:=fun _ => 1) measurable_const (fun _ => rfl)

end
end PoissonPolygons.Body.TestData
