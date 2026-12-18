module
public import PardonAudit.RigidGlue
public import PardonAudit.NoReturn

open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
public section
open Body
variable (K : Body) (hv : 1 < K.V)

/-- Saturation forces concurrence, even if the lift spans more than a semicircle. -/
theorem rigid {a b : ℝ} (hab : a < b) (he : 8 * loss K hv a b = massI K hv a b) :
    ∃ p ∈ interior K.carrier, ∀ t ∈ Icc a b, g K hv t p = 0 := by
  apply rigid_glue K hv hab
  intro u t v hu ht ht' hv' p hp h₁ h₂ huv hπ
  exact no_return K hv he hu ht ht' hv' hp h₁ h₂ huv hπ

end
end PoissonPolygons.Pardon.Sweep
