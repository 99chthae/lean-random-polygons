module
public import PoissonPolygons.Preliminaries.RateTransfer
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

def kFactor (C : ℝ) := C + 2*C^2 + (2*C^4+2*C^5)*C + 2*C^6
def wFactor (C : ℝ) := C + (√(12*C^3)+(2*C^4+2*C^5))*2*C

include hC hn hν hg hy hv hx hu hsize

theorem kolmogorov {z p : ℝ} (hz : z ∈ Set.Icc (ν/(2*C)) (2*C*ν))
    (hp : p ≤ C*(log n/n)^(2/3:ℝ)) :
    C/√ν + p + (|x-y|+|√u-√v|)/√v + |√u-√v|/√u ≤ kFactor C*(2*C)/√z := by
  have hc : 0 < C := by linarith
  have hν' : 0 < ν := by linarith
  have hv' := (div_pos hν' hc).trans_le hv.1
  have hu' := (div_pos hν' (by positivity : 0 < 2*C)).trans_le
    (comparable hC hn hν hg hy hv hx hu hsize).2.1
  have hh : |√u-√v| / √u ≤ 2*C^5 * (C/√ν) := by
    rw [abs_sub_comm]
    have h := sqrt_diff hv' hu'
    rw [abs_sub_comm v u] at h
    exact h.trans ((relative hC hn hν hg hy hv hx hu hsize).2.trans
      (mul_le_mul_of_nonneg_left (absorb hC hn hν hg (by norm_num)) (by positivity)))
  have ht := (shift hC hn hν hg hy hv hx hu hsize).trans
    (mul_le_mul_of_nonneg_left (absorb hC hn hν hg (by norm_num)) (by positivity))
  have hprob := hp.trans (mul_le_mul_of_nonneg_left ((log_cost hn).1.trans
    (mul_le_mul_of_nonneg_left (absorb hC hn hν hg (by norm_num)) (by norm_num))) hc.le)
  refine (add_le_add (add_le_add (add_le_add le_rfl hprob) ht) hh).trans ?_
  refine le_trans (le_of_eq ?_) (final_count hC hν hz (A := kFactor C) (by unfold kFactor; positivity))
  unfold kFactor
  ring

theorem wasserstein_cost {p : ℝ} (hl : 1 ≤ log n) (hp : p ≤ C*(log n/n)^(2/3:ℝ)) :
    (√(3 * (u+v+(x-y)^2) * p)+|x-y|+|√u-√v|)/√v ≤
      (√(12*C^3)+(2*C^4+2*C^5))*(log n/n)^(1/3:ℝ) := by
  have hc : 0 < C := by linarith
  have hn' : 0 < n := by linarith
  have hl' : 0 < log n := by linarith
  have hh : n^(-1/2:ℝ) ≤ (log n/n)^(1/3:ℝ) := by
    refine (rpow_le_rpow_of_exponent_le hn (by norm_num : (-1/2:ℝ) ≤ -1/3)).trans ?_
    rw [div_rpow hl'.le hn'.le,show (-1/3:ℝ) = -(1/3) by norm_num,rpow_neg hn'.le,← one_div]
    exact div_le_div_of_nonneg_right (one_le_rpow hl (by norm_num)) (by positivity)
  have he : p ≤ C*((log n/n)^(1/3:ℝ))^2 := by
    rw [← rpow_mul_natCast (div_nonneg hl'.le hn'.le),show (1/3:ℝ)*(↑(2:ℕ)) = 2/3 by norm_num]
    exact hp
  rw [add_assoc,add_div,add_mul]
  exact add_le_add (mismatch_aux hC hn hν hg hy hv hx hu hsize (by positivity) he)
    ((shift hC hn hν hg hy hv hx hu hsize).trans (mul_le_mul_of_nonneg_left hh (by positivity)))

theorem wasserstein {z p : ℝ} (hz : z ∈ Set.Icc (ν/(2*C)) (2*C*ν))
    (hl : 1 ≤ log n) (hp : p ≤ C*(log n/n)^(2/3:ℝ)) :
    C/√ν + (√(3 * (u+v+(x-y)^2) * p)+|x-y|+|√u-√v|)/√v ≤ wFactor C*(2*C)/√z := by
  have hc : 0 < C := by linarith
  have hh := (wasserstein_cost hC hn hν hg hy hv hx hu hsize hl hp).trans
    (mul_le_mul_of_nonneg_left ((log_cost hn).2.trans
      (mul_le_mul_of_nonneg_left (absorb hC hn hν hg (by norm_num)) (by norm_num))) (by positivity))
  refine (add_le_add le_rfl hh).trans ?_
  refine le_trans (le_of_eq ?_) (final_count hC hν hz (A := wFactor C) (by unfold wFactor; positivity))
  unfold wFactor
  ring

end
end PoissonPolygons.Rate
