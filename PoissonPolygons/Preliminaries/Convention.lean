module
public import PoissonPolygons.Preliminaries.TotalLaw
public import Mathlib.Probability.Moments.Variance
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Convention
public section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Ω → ℝ} {S : Set Ω} {B : ℝ}

theorem shift (hf : Integrable F P) (hg : Integrable G P)
    (hs : MeasurableSet S) (he : ∀ x ∉ S, F x = G x)
    (hb : ∀ x ∈ S, |F x| ≤ B ∧ |G x| ≤ B) :
    |(∫ x, F x ∂P) - ∫ x, G x ∂P| ≤ 2*B*P.real S := by
  have H := norm_setIntegral_le_of_norm_le_const (f:=fun x => F x - G x)
    (C:=2*B) (measure_lt_top P S) (fun x hx => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [(hb x hx).1,(hb x hx).2]))
  rw [← integral_indicator hs,Real.norm_eq_abs] at H
  have hh : S.indicator (fun x => F x - G x) = fun x => F x - G x := by
    funext x
    by_cases h : x ∈ S
    · exact indicator_of_mem h _
    simp [h,he x h]
  rwa [hh,integral_sub hf hg] at H

/-- Only the exceptional values of the scores and the mean of F need bounds. -/
theorem perturb (hf : MemLp F 2 P) (hg : Measurable G) (hB : 1 ≤ B)
    (hmean : |∫ x, F x ∂P| ≤ B)
    (hs : MeasurableSet S) (he : ∀ x ∉ S, F x = G x)
    (hb : ∀ x ∈ S, |F x| ≤ B ∧ |G x| ≤ B) :
    MemLp G 2 P ∧
    |(∫ x, F x ∂P) - ∫ x, G x ∂P| ≤ 2*B*P.real S ∧
    |(∫ x, F x ^ 2 ∂P) - ∫ x, G x ^ 2 ∂P| ≤ 2*B^2*P.real S ∧
    |variance F P - variance G P| ≤ 10*B^2*P.real S := by
  have h₀ : 0 ≤ B := by linarith
  have hL : MemLp G 2 P := by
    have hh : MemLp (G-F) 2 P := (memLp_const (2*B)).mono'
      (hg.aestronglyMeasurable.sub hf.1) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,Pi.sub_apply]
        by_cases hx : x ∈ S
        · exact (abs_sub _ _).trans (by linarith [(hb x hx).1,(hb x hx).2])
        rw [he x hx,sub_self,abs_zero]
        positivity)
    simpa using hh.add hf
  have h₁ := shift (hf.integrable (by norm_num)) (hL.integrable (by norm_num)) hs he hb
  have h₂ := shift hf.integrable_sq hL.integrable_sq hs
    (fun x hx => congrArg (· ^ 2) (he x hx)) (B:=B^2) (fun x hx => by
      rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
      exact ⟨sq_le_sq.mpr ((hb x hx).1.trans (le_abs_self _)),
        sq_le_sq.mpr ((hb x hx).2.trans (le_abs_self _))⟩)
  refine ⟨hL,h₁,h₂,?_⟩
  let a := ∫ x, F x ∂P
  let b := ∫ x, G x ∂P
  have hd : |a-b| ≤ 2*B := h₁.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  have hsum : |a+b| ≤ 4*B := by
    change |a| ≤ B at hmean
    rw [show a+b = 2*a-(a-b) by ring]
    exact (abs_sub _ _).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
  have h₃ : |a^2-b^2| ≤ 8*B^2*P.real S := by
    rw [show a^2-b^2=(a-b)*(a+b) by ring,abs_mul]
    exact (mul_le_mul h₁ hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [variance_eq_sub hf,variance_eq_sub hL,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₂ h₃).trans_eq (by ring))

end
end PoissonPolygons.Convention
