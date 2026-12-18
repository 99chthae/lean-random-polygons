module
public import PoissonPolygons.Preliminaries.ConditionDry
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem poisson_dry (hv : K.V = 1) {n : ℕ} (hn : 6 ≤ n)
    (ht : 2*wetLevel n < 1) :
    K.poissonLaw n (K.missesDry (2*wetLevel n)) ≤ ENNReal.ofReal (3080/(n:ℝ)^3) := by
  have hp := wetLevel_pos (show 3 ≤ n by omega)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  haveI := K.bin_prob hv
  have hm := K.missesDry_meas (by positivity : 0 ≤ 2*wetLevel n)
  rw [poissonLaw,Measure.sum_apply _ hm]
  let e := ENNReal.ofReal (8/(n:ℝ)^3)
  refine (ENNReal.tsum_le_tsum (g := fun k =>
    (if 2*k < n then poissonPMF n k else 0) + poissonPMF n k * e) ?_).trans ?_
  · intro k
    rw [Measure.smul_apply,smul_eq_mul]
    dsimp only
    split
    · exact (mul_le_of_le_one_right (zero_le _) prob_le_one).trans (le_add_of_nonneg_right (zero_le _))
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_left (K.large_count_dry hv hn ht (by omega)) (zero_le _)
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_right,(poissonPMF n).tsum_coe,one_mul]
    refine (add_le_add (low_count n) (le_refl e)).trans ?_
    unfold e
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), neg_div, exp_neg]
    apply ENNReal.ofReal_le_ofReal
    have H := Real.pow_div_factorial_le_exp _ (by positivity : (0:ℝ) ≤ n/8) 3
    norm_num [Nat.factorial] at H
    have h : (exp ((n:ℝ)/8))⁻¹ ≤ 3072/(n:ℝ)^3 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity),div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      linarith
    exact (add_le_add_left h _).trans_eq (by ring)
end
end PoissonPolygons.Body
