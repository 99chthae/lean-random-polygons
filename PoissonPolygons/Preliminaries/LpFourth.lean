module
public import PoissonPolygons.Preliminaries.Fourth

open MeasureTheory Real ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace PoissonPolygons.Moments
@[expose] public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {R M D : Ω → ℝ} {V H A B : ℝ} {E : Set Ω}

/-- Convert a nonnegative extended integral bound into actual L⁴ membership
before invoking Lean's totalized real lpNorm. -/
theorem lp_four_of_bound {C : ℝ} (hd : AEMeasurable D P) (hc : 0 ≤ C)
    (h : (∫⁻ ω, ENNReal.ofReal (|D ω|^4) ∂P) ≤ ENNReal.ofReal (C^4)) :
    MemLp D 4 P ∧ lpNorm D 4 P ≤ C := by
  have hn := hd.aestronglyMeasurable
  have hnn : (0 : Ω → ℝ) ≤ᵐ[P] (fun ω => |D ω|^4) :=
    Eventually.of_forall fun ω => show 0 ≤ |D ω|^4 by positivity
  have hi : Integrable (fun ω => |D ω|^4) P :=
    ⟨by simpa only [Real.norm_eq_abs] using (hd.norm.pow_const (4 : ℕ)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have hv : (∫ ω, |D ω|^4 ∂P) ≤ C^4 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C^4),
      ofReal_integral_eq_lintegral_ofReal hi hnn]
    exact h
  have he (ω : Ω) : ‖D ω‖ ^ (4:ℝ≥0∞).toReal = |D ω|^4 := by
    norm_num [Real.norm_eq_abs]
  constructor
  · rw [← integrable_norm_rpow_iff hn (by norm_num) (by simp)]
    simp_rw [he]
    exact hi
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hn]
  simp_rw [he]
  refine (Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) hv (by positivity)).trans_eq ?_
  simpa using Real.pow_rpow_inv_natCast hc (by norm_num : (4 : ℕ) ≠ 0)

def epsilon (H : ℝ) : ℝ := 1/(16*H)

def rootC (H : ℝ) := fourthC H ^ (4:ℝ)⁻¹

theorem epsilon_mem (hH : 1 ≤ H) : epsilon H ∈ Ioo (0:ℝ) 1 := by
  have hh : 0 < H := by linarith
  unfold epsilon
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem rootC_pos (hH : 1 ≤ H) : 0 < rootC H :=
  Real.rpow_pos_of_pos (fourthC_pos hH) _

theorem root_rate (hH : 1 ≤ H) (hB : B ≤ 2*A) :
    fourthC H * exp (-A/(2*H)) ≤ (rootC H * exp (-epsilon H * B))^4 := by
  have hh : 0 < H := by linarith
  have he : rootC H ^ 4 = fourthC H := by
    simpa [rootC] using Real.rpow_inv_natCast_pow (fourthC_pos hH).le
      (by norm_num : (4 : ℕ) ≠ 0)
  rw [mul_pow,he,← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (fourthC_pos hH).le
  rw [exp_le_exp,epsilon]
  norm_num
  field_simp
  linarith

/-- B is the depth for a first difference, the sum of depths for a second.
A is the corresponding single depth or maximum. -/
theorem difference_four (hlaw : FirstLaw P R M V H) (hV : 0 ≤ V) (hH : 1 ≤ H)
    (hA : A ≤ V) (hB : B ≤ 2*A) (hr : ∀ ω, 0 ≤ R ω)
    (hE : MeasurableSet E) (hp : P Eᶜ = ENNReal.ofReal (exp (-V)*(1+V+V^2/2)))
    (hd : AEMeasurable D P)
    (hg : ∀ᵐ ω ∂P, ω ∈ E → |D ω| ≤ 16*H*(1+R ω+M ω) ∧ (D ω ≠ 0 → A ≤ H*(1+R ω)))
    (hb : ∀ᵐ ω ∂P, ω ∉ E → |D ω| ≤ 16*H*(1+V)) :
    MemLp D 4 P ∧ lpNorm D 4 P ≤ rootC H * exp (-epsilon H * B) :=
  lp_four_of_bound hd (mul_nonneg (rootC_pos hH).le (exp_pos _).le)
    ((fourth_bound hlaw hV hH hA hr hE hp hg hb).trans
      (ENNReal.ofReal_le_ofReal (root_rate hH hB)))

end
end PoissonPolygons.Moments
