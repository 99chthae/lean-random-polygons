module
public import PoissonPolygons.Preliminaries.RateRelative
public import PoissonPolygons.Preliminaries.RateLog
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

include hC hν hv in
theorem lo : ν/(2*C) ≤ v := by
  have hc : 0 < C := by linarith
  exact (div_le_div_of_nonneg_left (by linarith) hc (by linarith : C ≤ 2*C)).trans hv.1

theorem sqrt_diff (hu' : 0 < u) (hv' : 0 < v) :
    |√u-√v| / √v ≤ |u-v| / v := by
  have hh : |u-v| = |√u-√v| * (√u+√v) := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ √u+√v),← abs_mul,mul_comm (√u-√v),← sq_sub_sq,
      sq_sqrt hu'.le,sq_sqrt hv'.le]
  rw [div_le_div_iff₀ (by positivity) hv',hh,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  nlinarith [sq_sqrt hv'.le,mul_nonneg (sqrt_nonneg u) (sqrt_nonneg v)]

include hC hn hν hg hy hv hx hu hsize

theorem shift :
    (|x-y|+|√u-√v|)/√v ≤ (2*C^4 + 2*C^5)*n^(-1/2:ℝ) := by
  have hc : 0 < C := by linarith
  have hν' : 0 < ν := by linarith
  have hv' := (div_pos hν' hc).trans_le hv.1
  have hU := (comparable hC hn hν hg hy hv hx hu hsize).2
  have hu' := (div_pos hν' (by positivity : 0 < 2*C)).trans_le hU.1
  have hr := relative_aux hC hn hν hg hy hv hx hu (lo hC hν hv)
  rw [add_div,add_mul]
  exact add_le_add (hr.1.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity)))
    ((sqrt_diff hu' hv').trans hr.2)

theorem second :
    3 * (u+v+(x-y)^2) ≤ 12*C*ν := by
  have hc : 0 < C := by linarith
  have hn' : 0 < n := by linarith
  have hl := (comparable hC hn hν hg hy hv hx hu hsize).2.2
  have hd : |x-y| ≤ 1 := by
    refine (moments hC hn hν hy hv hx hu).1.trans ?_
    have he := small_error hC hn hg hsize
    have hh : C^2 ≤ C^3 := by nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg C)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
      (show 0 ≤ ν by linarith)).trans (he.trans ?_)
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have he : (x-y)^2 ≤ 1 := by nlinarith [(abs_le.mp hd).1,(abs_le.mp hd).2]
  linarith [hv.2,one_le_mul_of_one_le_of_one_le hC hν]

theorem mismatch_aux {p r : ℝ} (hr : 0 ≤ r) (hp : p ≤ C*r^2) :
    √(3 * (u+v+(x-y)^2) * p)/√v ≤ √(12*C^3)*r := by
  have hc : 0 < C := by linarith
  have hn' : 0 < n := by linarith
  have hν' : 0 < ν := by linarith
  have hv' := (div_pos hν' hc).trans_le hv.1
  have hu' := (div_pos hν' (by positivity : 0 < 2*C)).trans_le
    (comparable hC hn hν hg hy hv hx hu hsize).2.1
  rw [div_le_iff₀ (by positivity),sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hh := (div_le_iff₀ hc).mp hv.1
  have h₂ := second hC hn hν hg hy hv hx hu hsize
  calc
    _ ≤ 12*C*(v*C)*(C*r^2) :=
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 3 * (u+v+(x-y)^2))).trans
        (mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
          (by positivity))
    _ = _ := by
      rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hv'.le]
      ring

theorem mismatch {p : ℝ} (hp : p ≤ C*n^(-1/3:ℝ)) :
    √(3 * (u+v+(x-y)^2) * p)/√v ≤ √(12*C^3)*n^(-1/6:ℝ) := by
  have hn' : 0 < n := by linarith
  apply mismatch_aux hC hn hν hg hy hv hx hu hsize (by positivity)
  rw [← rpow_mul_natCast hn'.le,show (-1/6:ℝ)*(↑(2:ℕ)) = -1/3 by norm_num]
  exact hp

end
end PoissonPolygons.Rate
