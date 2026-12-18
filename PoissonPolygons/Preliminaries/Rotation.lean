module
public import PoissonPolygons.Preliminaries.Overlap
public import Mathlib.MeasureTheory.Group.LIntegral

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section

/-- Left normal of an oriented tangent parametrized by its real angle. -/
theorem normal_tangent (θ : ℝ) :
    normal ((θ + π/2 : ℝ) : Angle) = !₂[-sin θ, cos θ] := by
  simp only [normal, Angle.cos_coe, Angle.sin_coe]
  simp [cos_add, sin_add]

/-- The arc as a set in the quotient, including its endpoints. -/
def arcSet (a b : ℝ) : Set Angle := (fun t : ℝ => (t : Angle)) '' Icc a b

theorem arcSet_meas (a b : ℝ) : MeasurableSet (arcSet a b) :=
  (isCompact_Icc.image Angle.continuous_coe).measurableSet

theorem translate_arc (a b s : ℝ) (x : Angle) :
    x + (s : Angle) ∈ arcSet (a+s) (b+s) ↔ x ∈ arcSet a b := by
  constructor
  · rintro ⟨y,⟨hl,hu⟩,he⟩
    exact ⟨y-s,⟨by linarith, by linarith⟩,by simp [Angle.coe_sub,he]⟩
  · rintro ⟨y,⟨hl,hu⟩,rfl⟩
    exact ⟨y+s,⟨by linarith,by linarith⟩, Angle.coe_add _ _⟩

/-- Translate both endpoints and the density. No regularity of the density
or exclusion of flat faces is required for this change of coordinates. -/
theorem translate_arc_density (f : Angle → ℝ≥0∞) (a b s : ℝ) :
    (volume.withDensity (fun t => f (t + (s : Angle)))).real (arcSet a b) =
      (volume.withDensity f).real (arcSet (a+s) (b+s)) := by
  rw [measureReal_def, measureReal_def, withDensity_apply _ (arcSet_meas _ _),
    withDensity_apply _ (arcSet_meas _ _), ← lintegral_indicator (arcSet_meas _ _),
    ← lintegral_indicator (arcSet_meas _ _),
    ← lintegral_add_right_eq_self ((arcSet (a+s) (b+s)).indicator f) (s : Angle)]
  congr 1
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ arcSet a b
  · rw [indicator_of_mem ht, indicator_of_mem ((translate_arc a b s t).mpr ht)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt (translate_arc a b s t).mp ht)]

/-- The source measure of Definition 4.2 on the original tangent circle. -/
def tangentMeasure (K : Set Plane) : Measure Angle :=
  volume.withDensity fun θ =>
    ENNReal.ofReal ((chordLength K (exp (-1)) (θ + ((π/2 : ℝ) : Angle))) ^ 2)

theorem tangentMeasure_eq (K : Set Plane) (θ ψ : ℝ) :
    (tangentMeasure K).real (arcSet θ ψ) = mass K θ ψ :=
  translate_arc_density (fun α => ENNReal.ofReal ((chordLength K (exp (-1)) α) ^ 2)) θ ψ (π/2)

/-- Definition 3.5 uses zero when x equals the threshold. In particular this
includes every set of area at most one, without needing a unit cut. -/
theorem small_chord (K : Set Plane) (hV : volume.real K ≤ 1) (α : Angle) :
    chordLength K (exp (-1)) α = 0 := by
  rw [chordLength, if_neg (not_lt.mpr (exp_le_exp.mpr (neg_le_neg hV)))]

/-- Original tangent-density reading of Pardon (2011), Lemma 7.4 (7.6). -/
def Lemma74 : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ K : Set Plane, Bornology.IsBounded K →
    Convex ℝ K → ∀ θ ψ : ℝ,
    θ ≤ ψ → ψ ≤ θ + π →
      (∫ p in K, exp (-A K p θ) * exp (-A K p ψ)) ≤
        C * exp (-δ * (tangentMeasure K).real (arcSet θ ψ))

theorem lemma74_iff : Lemma74 ↔ Body.Pardon74 := by
  simp only [Lemma74, Body.Pardon74, tangentMeasure_eq]

end
end PoissonPolygons.Pardon
