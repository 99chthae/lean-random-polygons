module
public import PoissonPolygons.Preliminaries.Rotation
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Lifting and changing variables on a tangent arc -/

open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Lift
public section

/-- An interval shorter than one full turn fits strictly inside a fundamental
domain. This version of TriangleAudit.lift_arc allows arbitrary real lifts. -/
theorem lift_arc (f : Angle → ℝ≥0∞) {a b : ℝ} (hb : b < a + 2*π) :
    (∫⁻ x in arcSet a b, f x) = ∫⁻ y in Icc a b, f (y : Angle) := by
  letI : Fact (0 < 2*π) := ⟨by positivity⟩
  let r := (a+b-2*π)/2
  let J := Ioc r (r + 2*π)
  let g (t : ℝ) := f (t : Angle)
  have he : Icc a b ⊆ J := by
    intro x hx
    exact ⟨by unfold r; linarith [hx.1],by unfold r; linarith [hx.2]⟩
  have ht := AddCircle.lintegral_preimage (2*π) r ((arcSet a b).indicator f)
  rw [← lintegral_indicator (arcSet_meas a b)]
  refine ht.symm.trans ?_
  change (∫⁻ y in J, (arcSet a b).indicator f (y : Angle)) = ∫⁻ y in Icc a b, g y
  have eq (y : ℝ) (hy : y ∈ J) : (y : Angle) ∈ arcSet a b ↔ y ∈ Icc a b := by
    constructor
    · rintro ⟨z,hz,hzy⟩
      have hh := congrArg (AddCircle.equivIoc (2*π) r) hzy
      have hk := (AddCircle.equivIoc_coe_eq (he hz)).symm.trans
        (hh.trans (AddCircle.equivIoc_coe_eq hy))
      exact (show z = y from congrArg Subtype.val hk) ▸ hz
    · exact fun hz => ⟨y,hz,rfl⟩
  calc
    _ = ∫⁻ y in J, (Icc a b).indicator g y := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioc)] with y hy
      by_cases h : y ∈ Icc a b
      · simp [g,h,(eq y hy).mpr h]
      · simp [h,mt (eq y hy).mp h]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left he]

theorem integral_le {S R : Set Plane} (hbR : Bornology.IsBounded R)
    {a b u v : ℝ} (hb : b ≤ a + π) (G D : ℝ → ℝ) (hi : InjOn G (Ioo a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt G (D t) t) (hm : MapsTo G (Ioo a b) (Icc u v))
    (hc : ∀ t ∈ Ioo a b, (chordLength S (exp (-1)) ((t+π/2:ℝ):Angle))^2 ≤
      |D t| * (chordLength R (exp (-1)) (G t : Angle))^2) :
    (tangentMeasure S).real (arcSet a b) ≤
      (∫⁻ s in Icc u v, ENNReal.ofReal ((chordLength R (exp (-1)) (s : Angle))^2)).toReal := by
  let F (t : ℝ) := ENNReal.ofReal ((chordLength R (exp (-1)) (t : Angle))^2)
  have hfin : (∫⁻ t in Icc u v, F t) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ∫⁻ _ in Icc u v, ENNReal.ofReal ((Metric.diam R)^2))
    · rw [lintegral_const, Measure.restrict_apply_univ, volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    apply lintegral_mono
    intro t
    unfold F chordLength
    apply ENNReal.ofReal_le_ofReal
    split
    · exact pow_le_pow_left₀ Metric.diam_nonneg (Metric.diam_mono (fun _ hx => hx.1) hbR) _
    · simp [sq_nonneg]
  rw [tangentMeasure,measureReal_def,withDensity_apply _ (arcSet_meas a b),
    lift_arc _ (by linarith [pi_pos]), ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  apply ENNReal.toReal_mono hfin
  refine le_trans ?_ (lintegral_mono_set (f := F) hm.image_subset)
  have hd' (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivWithinAt G (D t) (Ioo a b) t :=
    (hd t ht).hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd' hi]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  unfold F
  rw [← Angle.coe_add, ← ENNReal.ofReal_mul (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hc t ht)

end
end PoissonPolygons.Pardon.Lift
