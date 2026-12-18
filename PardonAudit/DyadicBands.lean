module
public import PardonAudit.DyadicAngles

/-! # Summing the angular mass on successive dyadic chord bands -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
public section

theorem dyadic_band {C u v : ℝ} (hC : 0 < C) (hv : v ≤ u + π)
    (β : Fin 4 → ℝ) (n : ℕ) :
    (∫⁻ t in Icc u v, (nearFour β (C/4^n)).indicator
      (fun _ => ENNReal.ofReal ((4:ℝ)^(n+1))) t) ≤ ENNReal.ofReal (32*π*C) := by
  rw [lintegral_indicator (nearFour_meas _ _),lintegral_const, Measure.restrict_apply_univ]
  refine (mul_le_mul_right (nearFour_volume hv (by positivity) β) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),pow_succ]
  congr 1
  field_simp
  ring

/-- Truncating L² at 4ⁿ handles the short-chord term at n = 0. Raising
the cutoff to 4ⁿ⁺¹ adds mass only where L² ≥ 4ⁿ. This uses a measurable
angular majorant and requires no measurability of the chord function. -/
theorem dyadic_truncation {C u v : ℝ} (hC : 0 < C) (hv : v ≤ u + π)
    (L : ℝ → ℝ) (β : Fin 4 → ℝ)
    (h : ∀ t ∈ Icc u v, ∃ i, (L t)^2 * |sin (t-β i)| ≤ C) (n : ℕ) :
    (∫⁻ t in Icc u v, ENNReal.ofReal (min ((L t)^2) (4^n))) ≤
      ENNReal.ofReal (π + n * (32*π*C)) := by
  induction n with
  | zero =>
    have hh : (∫⁻ t in Icc u v, ENNReal.ofReal (min ((L t)^2) (4^0))) ≤
        ∫⁻ _ in Icc u v, ENNReal.ofReal (4^0) :=
      lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    refine hh.trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, volume_Icc]
    simpa using ENNReal.ofReal_le_ofReal (show v-u ≤ π by linarith)
  | succ n ih =>
    let g := (nearFour β (C/4^n)).indicator (fun _ => ENNReal.ofReal ((4:ℝ)^(n+1)))
    have hg : Measurable g := measurable_const.indicator (nearFour_meas _ _)
    refine le_trans (b := ∫⁻ t in Icc u v, ENNReal.ofReal (min ((L t)^2) (4^n)) + g t) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
      rcases le_total (L t ^ 2) (4 ^ n) with hle|hge
      · rw [min_eq_left hle]
        exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans le_self_add
      · obtain ⟨i,hi⟩ := h t ht
        have hmem : t ∈ nearFour β (C/4^n) := by
          refine mem_iUnion.mpr ⟨i,?_⟩
          apply (le_div_iff₀ (by positivity : 0 < (4 : ℝ)^n)).mpr
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_right hge (abs_nonneg _)).trans hi
        unfold g
        rw [indicator_of_mem hmem]
        exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans le_add_self
    · rw [lintegral_add_right _ hg]
      refine (add_le_add ih (dyadic_band hC hv β n)).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      ring

end
end PoissonPolygons.Pardon
