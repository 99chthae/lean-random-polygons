module
public import PoissonPolygons.Preliminaries.WassTY
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.TY
@[expose] public section
open Body

theorem gamma_pair {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (U : X → ℝ≥0∞) (W : X → X → ℝ≥0∞) (v : ℝ≥0∞) :
    ENNReal.ofReal (√(2/π)) * v⁻¹ * γ₁ ν U W +
      ENNReal.ofReal (1 / √(2*π)) * v⁻¹ * γ₂ ν W ≤ kNumerator ν U W / v := by
  have ha : ENNReal.ofReal (√(2/π)) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact sqrt_le_one.mpr ((div_le_one pi_pos).mpr (by linarith [two_le_pi]))
  have hb : ENNReal.ofReal (1 / √(2*π)) ≤ 1/2 := by
    have hh : (2:ℝ) ≤ √(2*π) := (le_sqrt (by norm_num) (by positivity)).mpr
      (by linarith [two_le_pi])
    have h := ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hh)
    rwa [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at h
  have hl : γ₁ ν U W + γ₂ ν W / 2 ≤ kNumerator ν U W := by
    unfold kNumerator
    exact le_trans le_self_add (le_trans le_self_add le_self_add)
  refine le_trans ?_ (ENNReal.div_le_div_right hl v)
  calc
    _ ≤ 1 * v⁻¹ * γ₁ ν U W + (1/2) * v⁻¹ * γ₂ ν W := by gcongr
    _ = _ := by simp only [div_eq_mul_inv,add_mul]; ring

theorem gamma_bound {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (U : X → ℝ≥0∞) (W : X → X → ℝ≥0∞) (T : X → ℝ≥0∞)
    {v A B : ℝ} (hv : 0 < v) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₁ : kNumerator ν U W ≤ ENNReal.ofReal A) (h₂ : γ₃ ν T ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (√(2/π)) * (ENNReal.ofReal v)⁻¹ * γ₁ ν U W +
      ENNReal.ofReal (1 / √(2*π)) * (ENNReal.ofReal v)⁻¹ * γ₂ ν W +
      ENNReal.ofReal v ^ (-3/2 : ℝ) * γ₃ ν T ≤
      ENNReal.ofReal (A/v + B/(v * √v)) := by
  have he : v ^ (-3/2 : ℝ) = (v * √v)⁻¹ := by
    rw [show (-3/2 : ℝ) = -(1+1/2) by ring,Real.rpow_neg hv.le,Real.rpow_add hv,
      Real.rpow_one,← Real.sqrt_eq_rpow]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_div_of_pos hv,
    ENNReal.ofReal_rpow_of_pos hv,he,ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity : 0 < v * √v)]
  apply add_le_add
  · exact (gamma_pair ν U W _).trans (ENNReal.div_le_div_right h₁ _)
  rw [ENNReal.div_eq_inv_mul]
  gcongr

end
end PoissonPolygons.TY
