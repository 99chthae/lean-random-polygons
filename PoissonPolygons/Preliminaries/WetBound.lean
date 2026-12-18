module
public import PoissonPolygons.Preliminaries.RateScaled
public import PoissonPolygons.Preliminaries.MixPoisson
public import PoissonPolygons.Preliminaries.WetArea
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Pardon

/-- Small wet parts, via void probabilities at intensity floor(1/t). -/
theorem wet_bound (h9 : Section9Full.{0}) (h14 : Equation14.{0}) :
    ∃ C u : ℝ, 0 < C ∧ 0 < u ∧ ∀ (K : Body), K.V = 1 →
      ∀ t : ℝ, 0 < t → t ≤ u → volume.real (K.wet t) ≤ C*t^(2/3:ℝ) := by
  obtain ⟨H,N,hH,hN,g⟩ := poisson_moments h9 h14
  have hh : 0 < H := by linarith
  have hn : 0 < N := by linarith
  refine ⟨exp 1 * H^2 * (2:ℝ)^(2/3:ℝ),1/(2*N),by positivity,by positivity,?_⟩
  intro K hv t ht htu
  let m := ⌊1/t⌋₊
  have h₀ : 2*N ≤ 1/t := (le_div_iff₀ ht).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp htu)
  have h₁ : 1/t < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : N ≤ (m:ℝ) := by linarith
  have hp := hn.trans_le hm
  have hmt : (m:ℝ)*t ≤ 1 := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hi : 1/(m:ℝ) ≤ 2*t := by
    rw [div_le_iff₀ hp]
    have h : 1/t ≤ 2*(m:ℝ) := by linarith
    linarith [(div_le_iff₀ ht).mp h]
  let P := K.poissonLaw m
  haveI : IsProbabilityMeasure P := K.poisson_prob hv m
  obtain ⟨_,_,hν,h⟩ := g K hv m hm P (K.poissonLaw_isPoisson hv m)
  have e := (h _ (Or.inr rfl)).1.2
  rw [integral_const_mul] at e
  have ha : (∫ s, K.areaMissed s ∂P) ≤ H^2 * (1/(m:ℝ))^(2/3:ℝ) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    refine (e.trans (mul_le_mul_of_nonneg_left hν hh.le)).trans_eq ?_
    rw [div_rpow (by norm_num) hp.le,one_rpow,
      show (1/3:ℝ) = 1 - 2/3 by norm_num,rpow_sub hp,rpow_one]
    ring
  refine (K.wet_area hv m hmt).trans
    ((mul_le_mul_of_nonneg_left ha (exp_pos _).le).trans ?_)
  rw [mul_assoc (exp 1 * H^2),← mul_rpow (by norm_num) ht.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hi (by norm_num)) (sq_nonneg _)) (exp_pos _).le
end
end PoissonPolygons.Body
