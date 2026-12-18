module
public import PoissonPolygons.Preliminaries.AffineMeasure
open MeasureTheory Set Real
noncomputable section

namespace PoissonPolygons.Pardon
@[expose] public section

open Body

/-- Cap area in normal coordinates, with the bounded convex set left unbundled. -/
def areaAt (K : Set Plane) (p : Plane) (α : Angle) : ℝ :=
  volume.real ({z | proj α p ≤ proj α z} ∩ K)

/-- Pardon, Definitions 3.2 and 3.3, using a directed tangent and its left normal. -/
def A (K : Set Plane) (p : Plane) (θ : ℝ) : ℝ :=
  areaAt K p ((θ + π / 2 : ℝ) : Angle)

/-- Pardon, Definition 3.5, in normal coordinates. The level set inside K is
the chord cutting off area log(1/x). The unit cut uses x = exp(-1). -/
def chordLength (K : Set Plane) (x : ℝ) (α : Angle) : ℝ :=
  if exp (-volume.real K) < x then
    Metric.diam {z ∈ K | areaAt K z α = log (1 / x)}
  else 0

/-- Pardon, Definition 4.2, expressed in the rotated coordinate α = θ + π/2.
The arc endpoints are given in the original tangent coordinate. -/
def mass (K : Set Plane) (θ ψ : ℝ) : ℝ :=
  ((volume : Measure Angle).withDensity fun α =>
    ENNReal.ofReal ((chordLength K (exp (-1)) α) ^ 2)).real
      ((fun t : ℝ => (t : Angle)) '' Icc (θ + π/2) (ψ + π/2))

theorem A_eq (K : Body) (p : Plane) (a : ℝ) :
    A K.carrier p (a - π/2) = depth (a : Angle) K p := by
  rw [A, sub_add_cancel]
  rfl

theorem chordLength_eq (K : Body) (hV : 2 ≤ K.V) (α : Angle) :
    chordLength K.carrier (exp (-1)) α = K.ell hV α := by
  have h : exp (-volume.real K.carrier) < exp (-1) :=
    exp_lt_exp.mpr (neg_lt_neg (show 1 < K.V by linarith))
  rw [chordLength, if_pos h, one_div, log_inv, log_exp, neg_neg, ell]
  congr 1
  ext z
  change (z ∈ K.carrier ∧ depth α K z = 1) ↔
    z ∈ K.carrier ∧ proj α z = K.level α (K.oneArea hV)
  obtain ⟨hl,he⟩ := K.level_spec α (K.oneArea hV)
  constructor
  · rintro ⟨hz,hd⟩
    exact ⟨hz,(tail_strict α K).injOn (mem_image_of_mem _ hz) hl
      (hd.trans he.symm)⟩
  · rintro ⟨hz,hz'⟩
    exact ⟨hz,by rw [depth,hz']; exact he⟩

theorem mass_eq (K : Body) (hV : 2 ≤ K.V) (a b : ℝ) :
    mass K.carrier (a - π/2) (b - π/2) = K.arcMass hV a b := by
  simp only [mass, sub_add_cancel, chordLength_eq K hV]
  rfl

end
end PoissonPolygons.Pardon
