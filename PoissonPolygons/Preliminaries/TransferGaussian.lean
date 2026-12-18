module
public import Mathlib.Analysis.Real.Pi.Bounds
public import PoissonPolygons.Preliminaries.TrauthweinYukich
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Transfer
@[expose] public section

def Φ (t : ℝ) := (gaussianReal 0 1).real (Iic t)

theorem density (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ 1 ∧ |x| * gaussianPDFReal 0 1 x ≤ 1 := by
  have hc : 1 ≤ √(2 * π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have h : gaussianPDFReal 0 1 x ≤ (exp (x^2/2))⁻¹ := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,neg_div,exp_neg]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hc)
  constructor
  · exact h.trans (inv_le_one_of_one_le₀ (one_le_exp (by positivity)))
  · refine (mul_le_mul_of_nonneg_left h (abs_nonneg x)).trans ?_
    rw [← div_eq_mul_inv,div_le_one (exp_pos _)]
    nlinarith [Real.add_one_le_exp (x^2/2),sq_nonneg (|x|-1),sq_abs x]

private theorem step {x y c : ℝ} (h : x < y)
    (H : ∀ t ∈ Icc x y, (y-x) * gaussianPDFReal 0 1 t ≤ c) :
    Φ y - Φ x ≤ c := by
  unfold Φ
  rw [← measureReal_diff (Iic_subset_Iic.mpr h.le) measurableSet_Iic, Iic_diff_Iic,
    Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hxy := sub_pos.mpr h
  have hi := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (C := c/(y-x)) (by simp : volume (Ioc x y) ≠ ⊤))
    measurableSet_Ioc (fun t ht => (le_div_iff₀ hxy).mpr
      (by rw [mul_comm]; exact H t ⟨ht.1.le,ht.2⟩))
  rw [setIntegral_const,Real.volume_real_Ioc_of_le h.le, smul_eq_mul,
    mul_div_cancel₀ _ hxy.ne'] at hi
  exact hi

theorem interval {x y c : ℝ} (hc : 0 ≤ c)
    (H : ∀ t, (x ≤ t ∧ t ≤ y ∨ y ≤ t ∧ t ≤ x) →
      |x-y| * gaussianPDFReal 0 1 t ≤ c) : |Φ x - Φ y| ≤ c := by
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (show Φ x ≤ Φ y from measureReal_mono (Iic_subset_Iic.mpr h.le)))]
    exact step h (fun t ht => by simpa [abs_sub_comm x y,abs_of_pos (sub_pos.mpr h)] using H t (.inl ht))
  · simpa [h]
  · rw [abs_of_nonneg (sub_nonneg.mpr
      (show Φ y ≤ Φ x from measureReal_mono (Iic_subset_Iic.mpr h.le)))]
    exact step h (fun t ht => by simpa [abs_of_pos (sub_pos.mpr h)] using H t (.inr ht))
end
end PoissonPolygons.Transfer
