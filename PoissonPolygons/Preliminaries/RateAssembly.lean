module
public import PoissonPolygons.Preliminaries.RateComparison
public import PoissonPolygons.Preliminaries.RateFinal
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Pardon

/-- Select simultaneous constants and thresholds for the two scores.
The adjustable lower bound D accommodates the constants in the coupling
and in the two Poisson normal approximation estimates. -/
theorem binomial_moments (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (h12 : Moment2012.{0}) (D : ℝ) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ D ≤ C ∧ 2 ≤ m ∧
    ∀ n : ℕ, m ≤ n → ∀ (K : Body), K.V = 1 →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal n • volume.restrict K.carrier) →
    let ν := ∫ s, K.vertices s ∂P
    1 ≤ log n ∧ 2*C^5 ≤ √n ∧ 1 ≤ ν ∧ ν ≤ C*(n:ℝ)^(1/3:ℝ) ∧
    (∫ s, K.vertices s ∂K.binLaw n) ∈ Icc (ν/(2*C)) (2*C*ν) ∧
    ∀ F, F = K.vertices ∨ F = (fun s => (n:ℝ) * K.areaMissed s) →
    let x := ∫ s, F s ∂K.binLaw n
    let y := ∫ s, F s ∂P
    let u := variance F (K.binLaw n)
    let v := variance F P
    y ∈ Icc (ν/C) (C*ν) ∧ v ∈ Icc (ν/C) (C*ν) ∧
    |x-y| ≤ C*(n:ℝ)^(-5/6:ℝ)*y ∧ |u-v| ≤ C*(n:ℝ)^(-5/6:ℝ)*max (y^2) v ∧
    0 < u ∧ 0 < v := by
  obtain ⟨H,n₀,hH,h₀,G⟩ := poisson_moments h9 h14
  obtain ⟨J,m,hJ,hm,R⟩ := moment2012_scaled h12
  let C := max H (max J D)
  have h₁ : H ≤ C := le_max_left _ _
  have h₂ : J ≤ C := (le_max_left _ D).trans (le_max_right _ _)
  have hC := hH.trans h₁
  obtain ⟨l,hl⟩ := exists_nat_gt (max n₀ (max (exp 1) ((2*C^5)^2)))
  refine ⟨C,max l m,hC,(le_max_right J D).trans (le_max_right _ _),hm.trans (le_max_right _ _),?_⟩
  intro n hn K hV P _ hp
  obtain ⟨hl',hm'⟩ := max_le_iff.mp hn
  obtain ⟨hn₀,hn'⟩ := max_le_iff.mp (hl.le.trans (Nat.cast_le.mpr hl'))
  obtain ⟨he,hs⟩ := max_le_iff.mp hn'
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have hn₂ : 0 < (n:ℝ) := by linarith
  have hsize : 2*C^5 ≤ √n := by
    exact (le_sqrt (by positivity) hn₂.le).mpr hs
  obtain ⟨hν,_,hg,H'⟩ := G K hV n hn₀ P hp
  let ν := ∫ s, K.vertices s ∂P
  have hν' : 0 < ν := zero_lt_one.trans_le hν
  have hg' := hg.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have widen {z : ℝ} (hz : z ∈ Icc (ν/H) (H*ν)) : z ∈ Icc (ν/C) (C*ν) :=
    ⟨(div_le_div_of_nonneg_left hν'.le (by linarith) h₁).trans hz.1,
      hz.2.trans (mul_le_mul_of_nonneg_right h₁ hν'.le)⟩
  have aux (F : K.States → ℝ) (hF : F = K.vertices ∨ F = (fun s => (n:ℝ) * K.areaMissed s)) :
      let x := ∫ s, F s ∂K.binLaw n
      let y := ∫ s, F s ∂P
      let u := variance F (K.binLaw n)
      let v := variance F P
      y ∈ Icc (ν/C) (C*ν) ∧ v ∈ Icc (ν/C) (C*ν) ∧
      |x-y| ≤ C*(n:ℝ)^(-5/6:ℝ)*y ∧ |u-v| ≤ C*(n:ℝ)^(-5/6:ℝ)*max (y^2) v := by
    obtain ⟨hy,hv⟩ := H' F hF
    obtain ⟨hx,hu⟩ := R n hm' K hV P hp F hF
    have hy' := (div_pos hν' (show 0 < H by linarith)).trans_le hy.1
    have hw := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (n:ℝ)^(-5/6:ℝ) by positivity)
    exact ⟨widen hy,widen hv,hx.trans (mul_le_mul_of_nonneg_right hw hy'.le),
      hu.trans (mul_le_mul_of_nonneg_right hw (le_max_of_le_left (sq_nonneg _)))⟩
  refine ⟨(le_log_iff_exp_le hn₂).mpr he,hsize,hν,hg',?_,?_⟩
  · obtain ⟨hy,hv,hx,hu⟩ := aux _ (Or.inl rfl)
    exact (Rate.comparable hC hn₁ hν hg' hy hv hx hu hsize).1
  intro F hF
  obtain ⟨hy,hv,hx,hu⟩ := aux F hF
  have h := (Rate.comparable hC hn₁ hν hg' hy hv hx hu hsize).2
  exact ⟨hy,hv,hx,hu,(div_pos hν' (by positivity)).trans_le h.1,
    (div_pos hν' (by positivity)).trans_le hv.1⟩

end
end PoissonPolygons.Body
