module
public import PoissonPolygons.Preliminaries.BinHull
public import PoissonPolygons.Preliminaries.BinLaw
open MeasureTheory Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

def HullRate : Prop :=
  ∃ C : ℝ, ∃ m : ℕ, 1 ≤ C ∧ ∀ n : ℕ, m ≤ n → ∀ K : Body, K.V = 1 →
    ∃ R : Measure (K.States × K.States), IsProbabilityMeasure R ∧
      R.map Prod.fst = K.binLaw n ∧ R.map Prod.snd = K.poissonLaw n ∧
      R.real {z | K.stateHull z.1 ≠ K.stateHull z.2} ≤ C*(log n/n)^(2/3:ℝ)

end
end PoissonPolygons.Body
