module
public import PoissonPolygons.Preliminaries.WassTY
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.TY
@[expose] public section
open Body

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem third_le {g h : Ω → ℝ} (he : g =ᵐ[P] h) (hf : MemLp h 4 P) :
    thirdMoment P g ≤ ENNReal.ofReal (lpNorm h 4 P ^ 3) := by
  have h₃ : MemLp h 3 P := hf.mono_exponent (by norm_num)
  have hle : lpNorm h 3 P ≤ lpNorm h 4 P := by
    rw [← toReal_eLpNorm hf.1, ← toReal_eLpNorm hf.1]
    exact ENNReal.toReal_mono hf.2.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hf.1)
  have hh : MemLp h (↑(3 : ℕ)) P := by simpa using h₃
  have hi : Integrable (fun ω => |h ω| ^ 3) P := by
    simpa only [Real.norm_eq_abs] using hh.integrable_norm_pow (by decide)
  have hn := fun ω => pow_nonneg (abs_nonneg (h ω)) 3
  have eq : thirdMoment P g = ENNReal.ofReal (∫ ω, |h ω| ^ 3 ∂P) := by
    rw [thirdMoment,ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
    refine lintegral_congr_ae ?_
    filter_upwards [he] with ω hω
    rw [hω]
  rw [eq]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ lpNorm_nonneg hle 3)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.1]
  norm_num [Real.norm_eq_abs, show (3:ℝ) = ((3:ℕ):ℝ) from rfl,Real.rpow_natCast]
  rw [← Real.rpow_mul_natCast (integral_nonneg hn)]
  norm_num

theorem cubic {q : ℝ} (h : 0 ≤ q) : q^3 ≤ q + q^4 := by
  rcases le_total q 1 with hp|hp
  · have hs : q^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs h, pow_nonneg h 4]
  nlinarith [mul_le_mul_of_nonneg_left hp (pow_nonneg h 3)]

theorem cubic_integral {K : Body} {m : ℕ} {α : Fin m → Angle} {ε M D : ℝ}
    (hM : 0 < M) (hq : K.weightEstimates ε α D)
    {g h : Plane → Ω → ℝ} (he : ∀ᵐ x ∂volume.restrict K.carrier, g x =ᵐ[P] h x)
    (hf : ∀ᵐ x ∂volume.restrict K.carrier, MemLp (h x) 4 P ∧ lpNorm (h x) 4 P ≤ M*K.q ε α x) :
    γ₃ (volume.restrict K.carrier) (fun x => thirdMoment P (g x)) ≤
      ENNReal.ofReal ((2*M^3*(ε⁻¹ + D))*m) := by
  let q := K.q ε α
  have hi : IntegrableOn q K.carrier := (K.q_cont α ε).continuousOn.integrableOn_compact K.compact
  have hj : IntegrableOn (fun x => q x ^ 4) K.carrier :=
    ((K.q_cont α ε).pow 4).continuousOn.integrableOn_compact K.compact
  have hq₁ : (∫ x in K.carrier, q x) ≤ ε⁻¹ * m := by
    unfold q Body.q
    rw [integral_finset_sum]
    · simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hq.1 i)
    exact fun i _ => (K.weight_cont ε (α i)).continuousOn.integrableOn_compact K.compact
  have hq₄ : (∫ x in K.carrier, q x ^4) ≤ D*m := hq.2.1
  let R := fun x => M^3 * (q x + q x ^4)
  have hr : IntegrableOn R K.carrier := (hi.add hj).const_mul _
  have hn (x) : 0 ≤ R x := mul_nonneg (by positivity)
    (add_nonneg (K.q_nn α ε x) (by positivity))
  have hl : (∫⁻ x in K.carrier, thirdMoment P (g x)) ≤ ENNReal.ofReal (∫ x in K.carrier, R x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hr (Filter.Eventually.of_forall hn)]
    refine lintegral_mono_ae ?_
    filter_upwards [he,hf] with x hx hx'
    refine (third_le hx hx'.1).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (pow_le_pow_left₀ lpNorm_nonneg hx'.2 3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (cubic (K.q_nn α ε x)) (by positivity)
  refine (mul_le_mul_right hl (2:ℝ≥0∞)).trans ?_
  conv_lhs => lhs;rw [← ENNReal.ofReal_ofNat (n:=2)]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  unfold R
  rw [integral_const_mul,integral_add hi hj]
  calc
    _ ≤ 2 * (M^3 * (ε⁻¹*m + D*m)) := by gcongr
    _ = _ := by ring

end
end PoissonPolygons.TY
