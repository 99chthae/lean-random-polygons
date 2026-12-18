module
public import PoissonPolygons.Preliminaries.Differences
public import PoissonPolygons.Preliminaries.FiveUniform

/-! # The domain estimate and the two Minkowski reductions of Proposition 3.3 -/

open MeasureTheory Real Finset
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

local notation "μ[" K "]" => volume.restrict (Body.carrier K)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (K : Body) {m : ℕ} {α : Fin m → Angle} {ε M : ℝ}
  (τ : Plane → Ω → Ω) (H : Fin m → Ω → ℝ)

/-- The hypotheses on first differences, before summation. -/
def FirstBounds (P : Measure Ω) (ε M : ℝ) (α : Fin m → Angle) : Prop :=
  ∀ i, ∀ᵐ x ∂μ[K], MemLp (delta τ (H i) x) 4 P ∧
    lpNorm (delta τ (H i) x) 4 P ≤ M * K.weight ε (α i) x

/-- The hypotheses on second differences, before summation. -/
def SecondBounds (P : Measure Ω) (ε M : ℝ) (α : Fin m → Angle) : Prop :=
  ∀ i, ∀ᵐ p ∂(μ[K]).prod μ[K], MemLp (delta₂ τ (H i) p.1 p.2) 4 P ∧
    lpNorm (delta₂ τ (H i) p.1 p.2) 4 P ≤
      M * K.weight ε (α i) p.1 * K.weight ε (α i) p.2

theorem first_sum (h : K.FirstBounds τ H P ε M α) :
    ∀ᵐ x ∂μ[K], MemLp (delta τ (∑ i, H i) x) 4 P ∧
      lpNorm (delta τ (∑ i, H i) x) 4 P ≤ M * K.q ε α x := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [delta_sum]
  exact minkowski_four _ (w := fun i => K.weight ε (α i) x) hx

theorem second_sum (h : K.SecondBounds τ H P ε M α) :
    ∀ᵐ p ∂(μ[K]).prod μ[K], MemLp (delta₂ τ (∑ i, H i) p.1 p.2) 4 P ∧
      lpNorm (delta₂ τ (∑ i, H i) p.1 p.2) 4 P ≤ M * K.B ε α p.1 p.2 := by
  filter_upwards [ae_all_iff.mpr h] with p hp
  rw [delta₂_sum]
  refine minkowski_four _ (w := fun i => K.weight ε (α i) p.1 * K.weight ε (α i) p.2) ?_
  exact fun i => ⟨(hp i).1, (hp i).2.trans_eq (mul_assoc _ _ _)⟩

variable [IsProbabilityMeasure P]

/-- The square-integrability condition for the first difference. We include
both the iterated integral and the product-space integrability. -/
theorem first_domain {f : Plane → Ω → ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hf : Measurable (Function.uncurry f))
    (h : ∀ᵐ x ∂μ[K], MemLp (f x) 4 P ∧ lpNorm (f x) 4 P ≤ M * K.q ε α x) :
    Integrable (fun p => f p.1 p.2 ^ 2) ((μ[K]).prod P) ∧
    Integrable (fun x => ∫ ω, f x ω ^ 2 ∂P) μ[K] ∧
    (∫ x in K.carrier, ∫ ω, f x ω ^ 2 ∂P) ≤ M^2 * (m : ℝ)^2 * K.V := by
  letI : IsFiniteMeasure μ[K] := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have hm : Measurable (fun x => ∫ ω, f x ω ^ 2 ∂P) :=
    (hf.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right.measurable
  have hi : Integrable (fun _ : Plane => M^2 * (m : ℝ)^2) μ[K] := integrable_const _
  obtain ⟨hi',_,hu⟩ := dominated_integral hm hi (by
    filter_upwards [h] with x hx
    refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
    rw [← mul_pow]
    exact (integral_sq_le_four hx.1).2.trans (pow_le_pow_left₀ lpNorm_nonneg
      (hx.2.trans (mul_le_mul_of_nonneg_left (K.q_le_card α hε x) hM.le)) 2))
  refine ⟨?_,hi',?_⟩
  · apply (integrable_prod_iff (hf.pow_const (2:ℕ)).aestronglyMeasurable).mpr
    refine ⟨h.mono fun _ hx => (integral_sq_le_four hx.1).1,?_⟩
    simpa only [Function.uncurry, Real.norm_of_nonneg (sq_nonneg _)] using hi'
  · rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] at hu
    exact hu

end
end PoissonPolygons.Body
