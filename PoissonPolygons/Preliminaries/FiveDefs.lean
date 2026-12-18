module
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The five integrals (3.8) (`eq:five-integrals`), in printed order -/

open MeasureTheory
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : X → ℝ) (b : X → X → ℝ)

def I₁ := ∫ x, (∫ y, a y * b x y ∂μ)^2 ∂μ
def I₂ := ∫ x, (∫ y, (b x y)^2 ∂μ)^2 ∂μ
def I₃ := ∫ x, (a x)^4 ∂μ
def I₄ := ∫ p, (b p.1 p.2)^4 ∂μ.prod μ
def I₅ := ∫ p, (a p.1)^2 * (b p.1 p.2)^2 ∂μ.prod μ

/-- All five outer integrands and both inner integrands are integrable.
The latter assertions hold for almost every outer integration point. -/
def FiveIntegrable : Prop :=
  (∀ᵐ x ∂μ, Integrable (fun y => a y * b x y) μ) ∧
  (∀ᵐ x ∂μ, Integrable (fun y => (b x y)^2) μ) ∧
  Integrable (fun x => (∫ y, a y * b x y ∂μ)^2) μ ∧
  Integrable (fun x => (∫ y, (b x y)^2 ∂μ)^2) μ ∧
  Integrable (fun x => (a x)^4) μ ∧
  Integrable (fun p => (b p.1 p.2)^4) (μ.prod μ) ∧
  Integrable (fun p => (a p.1)^2 * (b p.1 p.2)^2) (μ.prod μ)

end
end PoissonPolygons.Body
