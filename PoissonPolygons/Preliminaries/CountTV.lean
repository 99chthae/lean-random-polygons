module
public import PoissonPolygons.Preliminaries.BinSplit
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
/-- The L¹ estimate in (3.9) of Pardon (2012), attributed there to Vervaat.
The mass formula vanishes above n. This statement contains no coupling. -/
def Equation39 : Prop :=
  ∀ (n : ℕ) (p : ℝ≥0), p ≤ 1 →
    (∑' k, |(Body.binMass p (1-(p:ℝ≥0∞)) n k).toReal -
      (poissonPMF (n*p) k).toReal|) ≤ 2*(p:ℝ)
end
end PoissonPolygons.Pardon
