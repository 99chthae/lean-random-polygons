module
public import PoissonPolygons.Preliminaries.CapIntegration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Angular neighborhoods on a closed semicircle -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section

private theorem close_to_axis {t δ b : ℝ} (k : ℤ)
    (ht : |t - (b + k * π)| ≤ π / 2) (hs : |sin (t - b)| ≤ δ) :
    |t - (b + k * π)| ≤ π / 2 * δ := by
  have hh := mul_abs_le_abs_sin ht
  have he : |sin (t - (b + k * π))| = |sin (t - b)| := by
    rw [← sub_sub, sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  rw [he] at hh
  have hu := mul_le_mul_of_nonneg_left (hh.trans hs) (show 0 ≤ π / 2 by positivity)
  rwa [← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp,one_mul] at hu

private theorem near_axis_meas (b δ : ℝ) : MeasurableSet {t | |sin (t - b)| ≤ δ} :=
  measurableSet_le (continuous_abs.comp (Real.continuous_sin.comp
    ((continuous_id : Continuous (id : ℝ → ℝ)).sub (continuous_const (y := b))))).measurable measurable_const

/-- Two consecutive lifts suffice to cover the angular neighborhood of
a fixed direction modulo π on a closed semicircle, including endpoint ties. -/
theorem near_axis_volume {u v δ : ℝ} (hv : v ≤ u + π) (hδ : 0 ≤ δ) (b : ℝ) :
    volume.restrict (Icc u v) {t | |sin (t - b)| ≤ δ} ≤ ENNReal.ofReal (2*π*δ) := by
  let k := round ((u-b)/π)
  let a := b + k * π
  let r := π / 2 * δ
  have hu : |u - a| ≤ π / 2 := by
    have hh := mul_le_mul_of_nonneg_right (abs_sub_round ((u-b)/π)) pi_pos.le
    -- Multiply the rounding error by the positive period.
    have hp : |π| = π := abs_of_pos pi_pos
    calc
      _ = |((u-b)/π - k) * π| := by
        unfold a
        rw [sub_mul,div_mul_cancel₀ _ pi_pos.ne',sub_sub]
      _ ≤ π / 2 := by rw [abs_mul,hp]; exact hh.trans_eq (by ring)
  have hsub : {t | |sin (t - b)| ≤ δ} ∩ Icc u v ⊆
      Icc (a-r) (a+r) ∪ Icc (a+π-r) (a+π+r) := by
    rintro t ⟨hs,ht,hv'⟩
    obtain ⟨hl,hh⟩ := abs_le.mp hu
    rcases le_total t (a+π/2) with h|h
    · left
      have hh' : |t - a| ≤ r := close_to_axis k (abs_le.mpr ⟨by linarith, by linarith⟩) hs
      exact ⟨by linarith [(abs_le.mp hh').1],by linarith [(abs_le.mp hh').2]⟩
    · right
      have he : b + ((k+1 : ℤ) : ℝ) * π = a + π := by unfold a; push_cast; ring
      have hh' : |t - (a+π)| ≤ r := by
        rw [← he]
        exact close_to_axis (k+1) (by rw [he]; exact abs_le.mpr ⟨by linarith, by linarith⟩) hs
      exact ⟨by linarith [(abs_le.mp hh').1],by linarith [(abs_le.mp hh').2]⟩
  rw [Measure.restrict_apply (near_axis_meas b δ)]
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq ?_
  have hr : 0 ≤ r := by unfold r; positivity
  rw [volume_Icc,volume_Icc,← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  unfold r
  ring

def nearFour (β : Fin 4 → ℝ) (δ : ℝ) : Set ℝ :=
  ⋃ i, {t | |sin (t - β i)| ≤ δ}

theorem nearFour_meas (β : Fin 4 → ℝ) (δ : ℝ) : MeasurableSet (nearFour β δ) :=
  MeasurableSet.iUnion (fun i => near_axis_meas (β i) δ)

theorem nearFour_volume {u v δ : ℝ} (hv : v ≤ u + π) (hδ : 0 ≤ δ) (β : Fin 4 → ℝ) :
    volume.restrict (Icc u v) (nearFour β δ) ≤ ENNReal.ofReal (8*π*δ) := by
  unfold nearFour
  refine ((measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum (fun i _ => near_axis_volume hv hδ (β i)))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end
end PoissonPolygons.Pardon
