module
public import PoissonPolygons.Preliminaries.RateMoments
import Mathlib.Tactic.LinearCombination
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

include hC hν in
theorem sqrt_compare {w : ℝ} (hw : ν/(2*C) ≤ w) :
    √ν ≤ 2*C*√w := by
  have hc : 0 < C := by linarith
  have hν' : 0 < ν := by linarith
  have hw' : 0 < w := (div_pos hν' (by positivity)).trans_le hw
  have hh := (div_le_iff₀ (by positivity : 0 < 2*C)).mp hw
  have he : ν ≤ (2*C)^2*w :=
    hh.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (by nlinarith) hw'.le))
  apply (sqrt_le_iff).mpr
  rw [mul_pow,sq_sqrt hw'.le]
  exact ⟨by positivity,he⟩

include hC hn hν hg hy hv hx hu in
theorem relative_aux {w : ℝ} (hw : ν/(2*C) ≤ w) :
    |x-y| / √w ≤ 2*C^4*n^(-2/3:ℝ) ∧ |u-v| / w ≤ 2*C^5*n^(-1/2:ℝ) := by
  obtain ⟨h₁,h₂⟩ := moments hC hn hν hy hv hx hu
  have hc : 0 < C := by linarith
  have hn' : 0 < n := by linarith
  have hν' : 0 < ν := by linarith
  have hw' : 0 < w := (div_pos hν' (by positivity)).trans_le hw
  have hh := (div_le_iff₀ (by positivity : 0 < 2*C)).mp hw
  rw [div_le_iff₀ (by positivity),div_le_iff₀ hw']
  constructor
  · refine h₁.trans ?_
    calc
      _ = C^2 * (n^(-5/6:ℝ) * √ν) * √ν := by
        linear_combination -C^2 * n^(-5/6:ℝ) * sq_sqrt hν'.le
      _ ≤ C^2 * (C * n^(-2/3:ℝ)) * (2*C*√w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_shift hC hn hg) (sq_nonneg _))
          (sqrt_compare hC hν hw) (by positivity) (by positivity)
      _ = _ := by ring
  · refine h₂.trans ?_
    calc
      _ = C^3 * (n^(-5/6:ℝ) * ν) * ν := by ring
      _ ≤ C^3 * (C * n^(-1/2:ℝ)) * (w*(2*C)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (growth_shift hn hg) (by positivity))
          hh hν'.le (by positivity)
      _ = _ := by ring

include hC hn hν hg hy hv hx hu hsize in
/-- Equation (4.4). -/
theorem relative :
    |x-y| / √u ≤ 2*C^4*n^(-2/3:ℝ) ∧ |u-v| / u ≤ 2*C^5*n^(-1/2:ℝ) :=
  relative_aux hC hn hν hg hy hv hx hu (comparable hC hn hν hg hy hv hx hu hsize).2.1

end
end PoissonPolygons.Rate
