module
import PoissonPolygons.Preliminaries.CapIntegration

open PoissonPolygons
open MeasureTheory Set
open scoped ENNReal

-- Check the signature in the manuscript's standing regime.
example (K : Body) (_hV : 2 ≤ K.V) (θ : Real.Angle)
    (g : Icc 0 K.V → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in K.carrier, g (Body.depthIn θ K x)) =
      ∫⁻ r : Icc 0 K.V, g r ∂Measure.comap Subtype.val volume :=
  Body.equation2_2 θ K g hg

#check Body.equation2_2
#check Body.map_depth
#check Body.integral_exp_depth_le
