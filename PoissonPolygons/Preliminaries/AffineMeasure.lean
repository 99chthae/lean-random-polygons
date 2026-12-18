module
public import PoissonPolygons.Preliminaries.MovingCaps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

instance angleMeasureSpace : MeasureSpace Real.Angle := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  exact AddCircle.measureSpace (2 * π)

instance angleBorel : BorelSpace Real.Angle := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  exact inferInstanceAs (BorelSpace (AddCircle (2 * π)))

instance angleHaar : Measure.IsAddHaarMeasure (volume : Measure Real.Angle) := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  exact inferInstanceAs (Measure.IsAddHaarMeasure (volume : Measure (AddCircle (2 * π))))

variable (K : Body) (hV : 2 ≤ K.V)

def oneArea : Icc 0 K.V := ⟨1, zero_le_one, by linarith⟩

def chord (θ : Real.Angle) (r : Icc 0 K.V) : Set Plane :=
  {z ∈ K.carrier | proj θ z = K.level θ r}

def ell (θ : Real.Angle) : ℝ := Metric.diam (K.chord θ (K.oneArea hV))

/-- (2.3) (`eq:affine-measure`). Radian Haar measure weighted by squared unit chords. -/
def mu : Measure Real.Angle := (volume : Measure Real.Angle).withDensity
  (fun θ => ENNReal.ofReal ((K.ell hV θ)^2))

def arcMass (a b : ℝ) : ℝ := (K.mu hV).real ((fun t : ℝ => (t : Real.Angle)) '' Icc a b)

def L : ℝ := (K.mu hV).real univ

theorem chord_compact (θ : Real.Angle) (r : Icc 0 K.V) : IsCompact (K.chord θ r) :=
  K.compact.inter_right (isClosed_eq (proj θ).continuous continuous_const)

theorem chord_nonempty (θ : Real.Angle) (r : Icc 0 K.V) : (K.chord θ r).Nonempty := by
  obtain ⟨x,hx,he⟩ := (K.level_spec θ r).1
  exact ⟨x,hx,he⟩

theorem ell_bound (θ : Real.Angle) : K.ell hV θ ∈ Icc 0 (Metric.diam K.carrier) :=
  ⟨Metric.diam_nonneg, Metric.diam_mono (fun _ hx => hx.1) K.compact.isBounded⟩

instance mu_finite : IsFiniteMeasure (K.mu hV) := by
  apply isFiniteMeasure_withDensity
  apply ne_top_of_le_ne_top (b := ∫⁻ _ : Real.Angle, ENNReal.ofReal (Metric.diam K.carrier ^ 2))
  · rw [lintegral_const]; finiteness
  · exact lintegral_mono fun θ => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (K.ell_bound hV θ).1 (K.ell_bound hV θ).2 2)

instance angleNoAtoms : NoAtoms (volume : Measure Real.Angle) := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  change NoAtoms (volume : Measure (AddCircle (2 * π)))
  constructor
  intro x
  simpa [Metric.closedBall_zero, Real.pi_pos.le] using
    (AddCircle.volume_closedBall (2 * π) (x := x) 0)

instance mu_noAtoms : NoAtoms (K.mu hV) := by unfold mu; infer_instance

end
end PoissonPolygons.Body
