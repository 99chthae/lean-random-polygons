module
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section



/-- Finite orthogonal tests, with no requirement that their variances
be positive. Complete a square against their unnormalized sum. -/
theorem variance_tests {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {c : ℝ} (hc : 0 < c)
    {F : Ω → ℝ} (hf : MemLp F 2 P) (T : Fin n → Ω → ℝ)
    (hm : ∀ i, Measurable (T i)) (hb : ∀ i s, |T i s| ≤ 1)
    (hz : ∀ i, (∫ s, T i s ∂P) = 0)
    (hcov : ∀ i, c ≤ ∫ s, F s * T i s ∂P)
    (ho : ∀ i j, i ≠ j → (∫ s, T i s * T j s ∂P) = 0) :
    c^2 * n ≤ variance F P := by
  let G (s : Ω) := F s - ∫ x, F x ∂P
  let U (s : Ω) := ∑ i, T i s
  have hg : MemLp G 2 P := hf.sub (memLp_const _)
  have ht (i : Fin n) : MemLp (T i) 2 P :=
    MemLp.of_bound (hm i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hb i))
  have hu : MemLp U 2 P := memLp_finset_sum _ (fun i _ => ht i)
  have h₁ : (n:ℝ) * c ≤ ∫ s, G s * U s ∂P := by
    simp only [U,Finset.mul_sum]
    rw [integral_finset_sum _ (f := fun i s => G s*T i s) (fun i _ => hg.integrable_mul (ht i))]
    calc
      _ = ∑ _i : Fin n, c := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        simp only [G,sub_mul]
        rw [integral_sub (show Integrable (fun s => F s * T i s) P from hf.integrable_mul (ht i))
          (((ht i).integrable (by norm_num)).const_mul _),integral_const_mul,hz,mul_zero,sub_zero]
        exact hcov i
  have h₂ : (∫ s, U s ^ 2 ∂P) ≤ (n:ℝ) := by
    simp only [sq,U,Finset.sum_mul]
    rw [integral_finset_sum _ (f := fun i s => T i s * ∑ j, T j s) (fun i _ => (ht i).integrable_mul hu)]
    calc
      _ ≤ ∑ _i : Fin n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Finset.mul_sum]
        rw [integral_finset_sum _ (f := fun j s => T i s*T j s) (fun j _ => (ht i).integrable_mul (ht j)),
          Finset.sum_eq_single i (fun j _ h => ho i j h.symm) (by simp)]
        have h := integral_mono ((ht i).integrable_mul (ht i)) (integrable_const (1:ℝ))
          (fun s => show T i s * T i s ≤ 1 by
            nlinarith [(abs_le.mp (hb i s)).1,(abs_le.mp (hb i s)).2])
        simpa using h
      _ = _ := by simp
  have h₃ := integral_mono (((hg.integrable_mul hu).const_mul (2*c)).sub
    (hu.integrable_sq.const_mul (c^2))) hg.integrable_sq
    (fun s => show 2*c*(G s * U s) - c^2 * U s ^2 ≤ G s ^2 by
      nlinarith [sq_nonneg (G s - c*U s)])
  simp only [Pi.sub_apply] at h₃
  rw [integral_sub ((hg.integrable_mul hu).const_mul _) (hu.integrable_sq.const_mul _),
    integral_const_mul,integral_const_mul] at h₃
  simp only [Pi.mul_apply] at h₃
  rw [variance_eq_integral hf.aemeasurable]
  change c^2 * n ≤ ∫ s, G s ^ 2 ∂P
  linarith [mul_le_mul_of_nonneg_left h₁ hc.le,mul_le_mul_of_nonneg_left h₂ (sq_nonneg c)]

end
end PoissonPolygons.Body
