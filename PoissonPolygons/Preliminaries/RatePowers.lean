module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
open Real
noncomputable section
namespace PoissonPolygons.Rate
@[expose] public section

variable {C n ν : ℝ} (hC : 1 ≤ C) (hn : 1 ≤ n) (hν : 1 ≤ ν)
  (hg : ν ≤ C*n^(1/3:ℝ))


include hC hn hg in
theorem sqrt_bound : √ν ≤ C * n^(1/6:ℝ) := by
  have hn' : 0 ≤ n := by linarith
  have hc : 0 ≤ C := by linarith
  refine (sqrt_le_sqrt hg).trans ?_
  rw [sqrt_mul hc,sqrt_eq_rpow (n ^ (1/3:ℝ)),← rpow_mul hn',show (1/3:ℝ)*(1/2)=1/6 by norm_num]
  exact mul_le_mul_of_nonneg_right ((sqrt_le_iff).mpr ⟨hc,by nlinarith⟩) (by positivity)

include hn hg in
theorem growth_shift :
    n^(-5/6:ℝ) * ν ≤ C * n^(-1/2:ℝ) := by
  have hn' : 0 < n := by linarith
  calc
    _ ≤ n^(-5/6:ℝ) * (C*n^(1/3:ℝ)) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by
      rw [mul_left_comm,← rpow_add hn']
      norm_num

include hC hn hg in
theorem sqrt_shift :
    n^(-5/6:ℝ) * √ν ≤ C * n^(-2/3:ℝ) := by
  have hn' : 0 < n := by linarith
  calc
    _ ≤ n^(-5/6:ℝ) * (C*n^(1/6:ℝ)) := mul_le_mul_of_nonneg_left (sqrt_bound hC hn hg) (by positivity)
    _ = _ := by
      rw [mul_left_comm,← rpow_add hn']
      norm_num

include hn in
theorem half_power : n ^ (-1/2:ℝ) = (√n)⁻¹ := by
  rw [show (-1/2:ℝ) = -(1/2) by ring,rpow_neg (by linarith : 0 ≤ n),sqrt_eq_rpow]

end
end PoissonPolygons.Rate
