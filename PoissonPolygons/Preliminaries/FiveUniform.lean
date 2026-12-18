module
public import PoissonPolygons.Preliminaries.Five
import Mathlib.Tactic.Ring

/-! # The uniform deterministic implication in Proposition 3.3

No normal-approximation theorem is asserted here. The numerical premise
is kept visible for discharge by the application to a centred functional.
-/

open MeasureTheory Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

/-- The combination of the five integrals before division by the variance. -/
def fiveExpression {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a : X → ℝ) (b : X → X → ℝ) : ℝ :=
  2 * √(I₁ μ a b) + √(I₂ μ b) + √(4 * I₃ μ a) +
    √(8 * I₄ μ b) + √(32 * I₅ μ a b)

def fiveConstant (M ε D : ℝ) : ℝ :=
  2 * √(M^4 * D^3) + √(M^4 * D^3) + √(4 * (M^4 * D)) +
    √(8 * (M^4 * ε⁻¹ * D)) + √(32 * (M^4 * ε⁻¹ * D))

theorem fiveConstant_pos {M ε D : ℝ} (hM : 0 < M) (hε : 0 < ε) (hD : 0 < D) :
    0 < fiveConstant M ε D := by
  unfold fiveConstant
  positivity

theorem five_arithmetic {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → ℝ} {b : X → X → ℝ} {M ε D : ℝ} {m : ℕ} (hε : 0 < ε) (hD : 0 < D)
    (h : I₁ μ a b ≤ M^4 * D^3 * m ∧ I₂ μ b ≤ M^4 * D^3 * m ∧
      I₃ μ a ≤ M^4 * D * m ∧ I₄ μ b ≤ M^4 * ε⁻¹ * D * m ∧
      I₅ μ a b ≤ M^4 * ε⁻¹ * D * m) :
    fiveExpression μ a b ≤ fiveConstant M ε D * √(m : ℝ) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hs {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ y * m) :
      √x ≤ √y * √(m : ℝ) := by
    rw [← sqrt_mul hy]
    exact sqrt_le_sqrt hx
  have hc {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c) (hx : x ≤ y * m) :
      √(c * x) ≤ √(c * y) * √(m : ℝ) :=
    hs (mul_nonneg hc hy) (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx hc)
  unfold fiveExpression fiveConstant
  simp only [add_mul, mul_assoc (2 : ℝ)]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hs (by positivity) h₁) (by positivity))
    (hs (by positivity) h₂)) (hc (by positivity) (by positivity) h₃))
    (hc (by positivity) (by positivity) h₄)) (hc (by positivity) (by positivity) h₅)

local notation "μ[" K "]" => volume.restrict (Body.carrier K)

/-- The rate constant is chosen after ε and M but before the body, the
angular division, the functions, the target distance and the variance.
In the manuscript ε has already been fixed by Lemma 3.1. -/
theorem five_uniform (h52 : Pardon.Equation52) (h74 : Pardon.Lemma74)
    {ε M : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (d : K.Division hv)
      (a : Plane → ℝ) (b : Plane → Plane → ℝ),
      let α := fun i : Fin d.m => (d.a i.val : Angle)
      Measurable a → Measurable (Function.uncurry b) →
      (∀ᵐ x ∂μ[K], 0 ≤ a x ∧ a x ≤ M*K.q ε α x) →
      (∀ᵐ p ∂(μ[K]).prod μ[K], 0 ≤ b p.1 p.2 ∧ b p.1 p.2 ≤ M*K.B ε α p.1 p.2) →
      FiveIntegrable μ[K] a b ∧ ∀ z v : ℝ, 0 < v →
        z ≤ fiveExpression μ[K] a b / v → z ≤ C * √(d.m : ℝ) / v := by
  obtain ⟨D,hD,H⟩ := weights_for_divisions h52 h74 hε hε'
  refine ⟨fiveConstant M ε D,fiveConstant_pos hM hε hD,?_⟩
  intro K hv d a b α ha hb hae hbe
  obtain ⟨hi,hu⟩ := K.five_estimates hε hM (H K hv d) ha hb hae hbe
  exact ⟨hi,fun _ _ hp hz => hz.trans
    (div_le_div_of_nonneg_right (five_arithmetic hε hD hu) hp.le)⟩

end
end PoissonPolygons.Body
