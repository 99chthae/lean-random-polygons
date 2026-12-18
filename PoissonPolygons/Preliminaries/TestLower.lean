module
public import PoissonPolygons.Preliminaries.TestKeep
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body.TestData
@[expose] public section
variable {K : Body} {c : ℝ} (d : TestData K c) {P : Measure K.States} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem compare {F : K.States → ℝ}
    (gain : ∀ s, K.counting s d.A = 1 → K.counting s d.B = 1 → K.counting s d.D = 1 →
      K.counting s d.rest = 0 → F (K.keep d.Dᶜ s) + c ≤ F s) (s : K.States) :
    c * prob P d.D 0 * (d.good s * hit d.D 1 s) ≤
      F s * d.T P s - F (K.keep d.Dᶜ s) * d.T P s := by
  by_cases ha : K.counting s d.A = 1
  · by_cases hb : K.counting s d.B = 1
    · by_cases hr : K.counting s d.rest = 0
      · by_cases hd : K.counting s d.D = 1
        · simp only [T,good,hit,bit,ha,hb,hr,hd,ite_true,one_ne_zero,ite_false,
            mul_one,mul_zero,sub_zero,one_mul]
          have he := mul_le_mul_of_nonneg_right (gain s ha hb hd hr)
            (show 0 ≤ prob P d.D 0 from measureReal_nonneg)
          linarith
        · by_cases hz : K.counting s d.D = 0
          · simp [hit,bit,hd,keep_eq d.mD hz]
          · simp [T,hit,bit,hz,hd]
      · simp [T,good,hit,bit,hr]
    · simp [T,good,hit,bit,hb]
  · simp [T,good,hit,bit,ha]

theorem lower (hp : K.IsUnitPoisson P) (hc : 0 < c) {F : K.States → ℝ}
    (hF : Measurable F) (hi : Integrable F P)
    (gain : ∀ s, K.counting s d.A = 1 → K.counting s d.B = 1 → K.counting s d.D = 1 →
      K.counting s d.rest = 0 → F (K.keep d.Dᶜ s) + c ≤ F s) :
    eps c ≤ ∫ s, F s * d.T P s ∂P := by
  have hh : Integrable (fun s => d.good s * hit d.D 1 s) P :=
    (integrable_const (1:ℝ)).mono' (d.good_meas.mul (hit_meas d.mD 1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by
        change ‖d.good s * hit d.D 1 s‖ ≤ 1
        rw [norm_of_nonneg (mul_nonneg (d.good_mem s).1 (hit_mem _ _ _).1)]
        exact (mul_le_of_le_one_left (hit_mem _ _ _).1 (d.good_mem s).2).trans (hit_mem _ _ _).2)
  have hk := d.weighted P (d.keep_integrable hp hF hi)
  have H := integral_mono (hh.const_mul (c * prob P d.D 0)) ((d.weighted P hi).sub hk)
    (d.compare gain)
  simp only [Pi.sub_apply] at H
  rw [integral_const_mul,integral_sub (d.weighted P hi) hk,
    d.ortho hp (G:=fun s => F (K.keep d.Dᶜ s)) (hF.comp (K.keep_meas d.mD.compl)) (fun s => by simp [keep_twice]),sub_zero] at H
  exact (d.success_lower hp hc).trans H

end
end PoissonPolygons.Body.TestData
