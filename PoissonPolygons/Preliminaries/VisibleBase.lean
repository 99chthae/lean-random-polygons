module
public import PoissonPolygons.Preliminaries.CapIntegration

open Set Real

namespace PoissonPolygons
@[expose] public section

/-- Strict support inequalities tested on all generators. -/
def Visible (s : Finset Plane) (z : Plane) (θ : Angle) : Prop :=
  ∀ p ∈ s, proj θ p < proj θ z

/-- Positive open arc with real lifts. Its image in the quotient may cross zero. -/
structure VisibleArc (s : Finset Plane) (z : Plane) (a b : ℝ) : Prop where
  lt : a < b
  short : b < a + π
  arc : ∀ θ : Angle, Visible s z θ ↔ ∃ t ∈ Ioo a b, (t : Angle) = θ

end
end PoissonPolygons
