module
public import PoissonPolygons.Preliminaries.RatePowers
open Real
noncomputable section
namespace PoissonPolygons.Rate
@[expose] public section

variable {C n ν : ℝ} (hC : 1 ≤ C) (hn : 1 ≤ n) (hν : 1 ≤ ν)
  (hg : ν ≤ C*n^(1/3:ℝ))

variable {x y u v : ℝ} (hy : y ∈ Set.Icc (ν/C) (C*ν))
  (hv : v ∈ Set.Icc (ν/C) (C*ν))
  (hx : |x-y| ≤ C*n^(-5/6:ℝ)*y)
  (hu : |u-v| ≤ C*n^(-5/6:ℝ)*max (y^2) v)
  (hsize : 2*C^5 ≤ √n)

include hC hn hν hy hv hx hu in
/-- Equation (4.3), with the relative input exponents specialized to δ = 1/6. -/
theorem moments :
    |x-y| ≤ C^2 * n^(-5/6:ℝ) * ν ∧
    |u-v| ≤ C^3 * n^(-5/6:ℝ) * ν^2 := by
  have hc : 0 < C := by linarith
  have hν' : 0 < ν := by linarith
  have hn' : 0 < n := by linarith
  have hY := (div_pos hν' hc).trans_le hy.1
  have hd : max (y^2) v ≤ (C*ν)^2 := by
    refine max_le (pow_le_pow_left₀ hY.le hy.2 _) (hv.2.trans ?_)
    have : 1 ≤ C*ν := one_le_mul_of_one_le_of_one_le hC hν
    nlinarith
  exact ⟨hx.trans ((mul_le_mul_of_nonneg_left hy.2 (by positivity)).trans_eq (by ring)),
    hu.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))⟩

include hC hn hg hsize in
theorem small_error : C^3 * n^(-5/6:ℝ) * ν ≤ 1/(2*C) := by
  have hc : 0 < C := by linarith
  have hn' : 0 < n := by linarith
  calc
    _ ≤ C^3 * (C * n^(-1/2:ℝ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (growth_shift hn hg) (by positivity)
    _ = C^4 / √n := by rw [half_power hn];ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith

include hC hν in
theorem compare {z w : ℝ} (hw : w ∈ Set.Icc (ν/C) (C*ν))
    (hz : |z-w| ≤ 1/(2*C) * ν) : z ∈ Set.Icc (ν/(2*C)) (2*C*ν) := by
  have hc : 0 < C := by linarith
  have hν' : 0 < ν := by linarith
  have hh : ν / (2*C) ≤ C*ν := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ C^2 by nlinarith) hν'.le]
  rw [div_mul_eq_mul_div,one_mul] at hz
  have he : ν/C = 2*(ν/(2*C)) := by field_simp
  exact ⟨by linarith [hw.1,(abs_le.mp hz).1], by linarith [hw.2,(abs_le.mp hz).2]⟩

include hC hn hν hg hsize hy hv hx hu in
theorem comparable :
    x ∈ Set.Icc (ν/(2*C)) (2*C*ν) ∧ u ∈ Set.Icc (ν/(2*C)) (2*C*ν) := by
  obtain ⟨h₁,h₂⟩ := moments hC hn hν hy hv hx hu
  have he := small_error hC hn hg hsize
  have hc : 0 < C := by linarith
  have hν' : 0 < ν := by linarith
  have hn' : 0 < n := by linarith
  refine ⟨compare hC hν hy (h₁.trans ?_),compare hC hν hv (h₂.trans ?_)⟩
  · have hh : C^2 ≤ C^3 := by nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg C)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
      hν'.le).trans (he.trans (le_mul_of_one_le_right (by positivity) hν))
  rw [sq ν,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he hν'.le

end
end PoissonPolygons.Rate
