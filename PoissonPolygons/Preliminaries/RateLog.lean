module
public import PoissonPolygons.Preliminaries.RatePowers
open Real
noncomputable section
namespace PoissonPolygons.Rate
@[expose] public section

variable {C n ν : ℝ} (hC : 1 ≤ C) (hn : 1 ≤ n) (hν : 1 ≤ ν)
  (hg : ν ≤ C*n^(1/3:ℝ))


include hn in
theorem log_cost :
    (log n/n)^(2/3:ℝ) ≤ 2*n^(-1/3:ℝ) ∧
    (log n/n)^(1/3:ℝ) ≤ 2*n^(-1/6:ℝ) := by
  have hn' : 0 < n := by linarith
  have h : log n/n ≤ 2*n^(-1/2:ℝ) := by
    rw [div_le_iff₀ hn',mul_assoc,← rpow_add_one hn'.ne',
      show (-1/2:ℝ)+1=1/2 by norm_num]
    linarith [log_le_rpow_div hn'.le (show (0:ℝ) < 1/2 by norm_num)]
  have he {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
      (log n/n)^t ≤ 2*n^((-1/2:ℝ)*t) := by
    refine (rpow_le_rpow (div_nonneg (log_nonneg hn) hn'.le) h ht).trans ?_
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),rpow_mul hn'.le]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) ht').trans_eq (rpow_one _)) (by positivity)
  constructor
  · convert he (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) using 2; norm_num
  · convert he (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) using 2; norm_num

include hC hn hν hg in
theorem absorb {t : ℝ} (ht : t ≤ -1/6) : n^t ≤ C/√ν := by
  have hn' : 0 < n := by linarith
  have hν' : 0 < ν := by linarith
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul (rpow_le_rpow_of_exponent_le hn ht) (sqrt_bound hC hn hg)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_left_comm,← rpow_add hn',show (-1/6:ℝ)+1/6=0 by norm_num,rpow_zero,mul_one]

include hC hν in
theorem final_count {z A : ℝ} (hz : z ∈ Set.Icc (ν/(2*C)) (2*C*ν)) (ha : 0 ≤ A) :
    A/√ν ≤ A*(2*C)/√z := by
  have hc : 0 < C := by linarith
  have hν' : 0 < ν := by linarith
  have hz' : 0 < z := (div_pos hν' (by positivity)).trans_le hz.1
  have hh : √z ≤ 2*C*√ν := by
    apply (sqrt_le_iff).mpr
    rw [mul_pow,sq_sqrt hν'.le]
    exact ⟨by positivity,hz.2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hν'.le)⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hh ha

end
end PoissonPolygons.Rate
