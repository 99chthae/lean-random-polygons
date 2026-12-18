module
public import PoissonPolygons.Preliminaries.FirstLaw
open MeasureTheory Real ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace PoissonPolygons.Moments
@[expose] public section

def polyC (n : ℕ) : ℝ := n.factorial * (2:ℝ)^n * exp (1/2)

theorem polyC_pos (n : ℕ) : 0 < polyC n := by unfold polyC; positivity

theorem poly_decay (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1+x)^n * exp (-x) ≤ polyC n * exp (-x/2) := by
  calc
    _ = 2^n * ((1+x)/2)^n * exp (-x) := by
      rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    _ ≤ 2^n * ((n.factorial:ℝ) * exp ((1+x)/2)) * exp (-x) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (power_exp (by positivity) n) (by positivity))
        (exp_pos _).le
    _ = _ := by
      unfold polyC
      rw [← mul_assoc, mul_assoc (_ * _ : ℝ), ← exp_add,
        mul_assoc (_ * _ : ℝ), ← exp_add, mul_comm (2^n : ℝ)]
      congr 2
      ring

def tailC (H : ℝ) := poissonC H * polyC 4 * 2

theorem tailC_pos (H : ℝ) : 0 < tailC H := by unfold tailC poissonC; have := polyC_pos 4; positivity

def test (t r m : ℝ) : ℝ≥0∞ :=
  if t ≤ r then ENNReal.ofReal ((1+r+m)^4) else 0

theorem test_meas (t : ℝ) : Measurable (Function.uncurry (test t)) := by
  unfold Function.uncurry test
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
    (by fun_prop) measurable_const

/-- Dominate the conditional fourth moment and retain the tail indicator.
For r ≥ V the first arrival occurs after the observation window. -/
theorem conditional_four {V H r t : ℝ} (hV : 0 ≤ V) (hH : 1 ≤ H) (hr : 0 ≤ r) :
    (if r < V then ∑' n : ℕ,
        ENNReal.ofReal (poissonPMFReal (min V (H*(1+r)) - r).toNNReal n) * test t r (1 + n)
       else test t V 0) ≤
      if t ≤ r then ENNReal.ofReal (poissonC H * (1+r)^4) else 0 := by
  split_ifs with h htr htr
  · simp only [test, if_pos htr]
    apply poisson_four hr
    rw [Real.coe_toNNReal]
    · linarith [min_le_right V (H*(1+r))]
    · exact sub_nonneg.mpr (le_min h.le (by nlinarith))
  · simp [test,htr]
  · unfold test
    split
    · apply ENNReal.ofReal_le_ofReal
      rw [add_zero]
      exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+V ≤ 1+r) 4).trans
        (le_mul_of_one_le_left (by positivity) (poissonC_ge hH))
    · exact zero_le _
  · simp [test,show ¬t ≤ V by linarith]

theorem half_integral (t : ℝ) :
    (∫⁻ r in Ici t, ENNReal.ofReal (exp (-r/2))) =
      ENNReal.ofReal (2*exp (-t/2)) := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  rw [show (fun r : ℝ => ENNReal.ofReal (exp (-r/2))) =
    (fun r : ℝ => ENNReal.ofReal (exp ((-1/2)*r))) by
      funext r; rw [show -r/2 = (-1/2)*r by ring],show -t/2 = (-1/2)*t by ring]
  have h : (-1/2 : ℝ) < 0 := by norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h t)
    (Eventually.of_forall fun _ => (exp_pos _).le), integral_exp_mul_Ioi h]
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R M : Ω → ℝ} {V H : ℝ}

/-- Unconditional truncated fourth moment including the atom at V. -/
theorem truncated_tail (hlaw : FirstLaw P R M V H) (hV : 0 ≤ V) (hH : 1 ≤ H)
    (t : ℝ) :
    (∫⁻ ω, test t (R ω) (M ω) ∂P) ≤
      ENNReal.ofReal (tailC H * exp (-t/2)) := by
  rw [hlaw (test t) (test_meas t)]
  let c := poissonC H * polyC 4
  have hc : 0 < c := mul_pos (lt_of_lt_of_le zero_lt_one (poissonC_ge hH)) (polyC_pos 4)
  have he (r : ℝ) (hr : 0 ≤ r) :
      exp (-r) * (poissonC H * (1+r)^4) ≤ c * exp (-r/2) := by
    calc
      _ = poissonC H * ((1+r)^4 * exp (-r)) := by ring
      _ ≤ _ := by
        unfold c
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (poly_decay 4 hr) (by unfold poissonC; positivity)
  calc
    _ ≤ ∫⁻ r in Ioi (0 : ℝ), (Ici t).indicator
        (fun r => ENNReal.ofReal c * ENNReal.ofReal (exp (-r/2))) r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      have hr' : 0 ≤ r := (mem_Ioi.mp hr).le
      refine (mul_le_mul_right (conditional_four (t := t) hV hH hr') _).trans ?_
      by_cases h : t ≤ r
      · rw [if_pos h,indicator_of_mem (mem_Ici.mpr h),← ENNReal.ofReal_mul (exp_pos _).le,
          ← ENNReal.ofReal_mul hc.le]
        exact ENNReal.ofReal_le_ofReal (he r hr')
      · simp [h]
    _ ≤ ∫⁻ r, (Ici t).indicator
        (fun r => ENNReal.ofReal c * ENNReal.ofReal (exp (-r/2))) r :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ici,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        half_integral,← ENNReal.ofReal_mul hc.le]
      unfold c tailC
      simp only [mul_assoc]

end
end PoissonPolygons.Moments
