module
public import PoissonPolygons.Preliminaries.Binomial
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

/-- Exponential tilting on the lower half of a Poisson sample. -/
theorem tilt_low (n k : ℕ) (h : 2*k < n) :
    poissonPMF n k ≤ ENNReal.ofReal (exp (-(n:ℝ)/8)) *
      poissonPMF (⟨n * exp (-1), by positivity⟩ : ℝ≥0) k := by
  change ENNReal.ofReal (poissonPMFReal n k) ≤ _ * ENNReal.ofReal (poissonPMFReal _ k)
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  simp only [poissonPMFReal,NNReal.coe_natCast,NNReal.coe_mk,mul_pow]
  rw [← mul_div_assoc,← mul_assoc,← exp_add]
  have he : exp (-1) ≤ 3/8 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have hk : 2*(k:ℝ) < n := by exact_mod_cast h
  have hh : exp (-(n:ℝ)) ≤ exp (-(n:ℝ)/8 + -(n*exp (-1))) * exp (-1)^k := by
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    nlinarith
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)^k)).trans_eq (by ring)

theorem low_count (n : ℕ) :
    (∑' k : ℕ, if 2*k < n then poissonPMF n k else 0) ≤
      ENNReal.ofReal (exp (-(n:ℝ)/8)) := by
  let r : ℝ≥0 := ⟨n * exp (-1), by positivity⟩
  refine (ENNReal.tsum_le_tsum (g := fun k =>
    ENNReal.ofReal (exp (-(n:ℝ)/8)) * poissonPMF r k) ?_).trans_eq ?_
  · intro k
    split
    · exact tilt_low _ _ ‹_›
    · exact zero_le _
  · rw [ENNReal.tsum_mul_left,(poissonPMF r).tsum_coe,mul_one]

theorem half_threshold {n k : ℕ} (hn : 6 ≤ n) (hk : n ≤ 2*k) :
    wetLevel k ≤ 2*wetLevel n := by
  have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : (n:ℝ) ≤ 2*k := by exact_mod_cast hk
  have hp : (0:ℝ) < n := by linarith
  have hq : (0:ℝ) < k := by linarith
  have hl : 1 ≤ log n := (le_log_iff_exp_le hp).mpr (by linarith [exp_one_lt_three])
  have ht : log k * n ≤ 2 * log n * k := by
    rcases le_total (k:ℝ) n with h|h
    · nlinarith [log_le_log hq h]
    have H := log_le_sub_one_of_pos (div_pos hq hp)
    rw [log_div hq.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at H
    nlinarith
  unfold wetLevel
  rw [← mul_div_assoc, div_le_div_iff₀ hq hp]
  exact (by linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4096*π)])
end
end PoissonPolygons.Body
