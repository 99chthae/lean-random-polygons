module
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Poisson
public import Mathlib.Probability.Independence.Basic

/-! # Poisson laws on a general measurable space -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace PoissonPolygons
@[expose] public section

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The subspace of σ-finite counting measures, with the evaluation σ-field
inherited from Measure. Infinite counts are allowed. -/
def IsCounting (m : Measure X) : Prop :=
  SigmaFinite m ∧ ∀ A, MeasurableSet A → m A = ∞ ∨ ∃ n : ℕ, m A = n

/-- Independent counts on every finite disjoint family. -/
def IndependentCounts (P : Measure Ω) (N : Ω → Measure X) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) →
    Pairwise (fun i j => Disjoint (A i) (A j)) →
    iIndepFun (fun i ω => N ω (A i)) P

/-- The random measure N under P has the Poisson law of intensity ν. -/
structure IsPoisson (P : Measure Ω) (N : Ω → Measure X) (ν : Measure X) : Prop where
  measurable : Measurable N
  counting : ∀ ω, IsCounting (N ω)
  independent : IndependentCounts P N
  finite : ∀ A, MeasurableSet A → ν A ≠ ∞ → ∀ n : ℕ,
    P {ω | N ω A = n} = poissonPMF (ν A).toNNReal n
  infinite : ∀ A, MeasurableSet A → ν A = ∞ → ∀ᵐ ω ∂P, N ω A = ∞

end
end PoissonPolygons
