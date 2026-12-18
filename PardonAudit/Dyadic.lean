module
public import PardonAudit.DyadicBands

/-! # The angular mass bound and its exponential inversion -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
public section

/-- Note §3. The global length bound leaves at most
⌈log(C/λ) / log 4⌉ dyadic length bands above length one. -/
theorem dyadic_mass {C u v w : ℝ} (hC : 1 ≤ C) (hv : v ≤ u + π)
    (hw : 0 < w) (hw' : w ≤ 1) (L : ℝ → ℝ) (β : Fin 4 → ℝ)
    (h : ∀ t ∈ Icc u v, w * (L t)^2 ≤ C ∧ ∃ i, (L t)^2 * |sin (t-β i)| ≤ C) :
    (∫⁻ t in Icc u v, ENNReal.ofReal ((L t)^2)) ≤
      ENNReal.ofReal (π + (log (C/w) / log 4 + 1) * (32*π*C)) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hl : 0 < log 4 := log_pos (by norm_num)
  let q := log (C/w) / log 4
  have hq : 0 ≤ q := div_nonneg
    (log_nonneg ((one_le_div hw).mpr (hw'.trans hC))) hl.le
  let n := ⌈q⌉₊
  have hhi : C / w ≤ (4:ℝ)^n := by
    have hh := (div_le_iff₀ hl).mp (Nat.le_ceil q)
    have he := exp_le_exp.mpr hh
    rwa [exp_log (div_pos hc hw),exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 4)] at he
  refine le_trans ?_ ((dyadic_truncation hc hv L β (fun t ht => (h t ht).2) n).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
    have hle : (L t)^2 ≤ C / w := (le_div_iff₀ hw).mpr (by rw [mul_comm]; exact (h t ht).1)
    rw [min_eq_left (hle.trans hhi)]
  · exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hq).le (by positivity)))

theorem dyadic_overlap {C : ℝ} (hC : 1 ≤ C) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ (u v w : ℝ) (L : ℝ → ℝ) (β : Fin 4 → ℝ),
      u ≤ v → v ≤ u + π → 0 < w → w ≤ 1 →
      (∀ t ∈ Icc u v, w * L t ^ 2 ≤ C ∧ ∃ i, (L t)^2 * |sin (t-β i)| ≤ C) →
      w ≤ B * exp (-c * (∫⁻ t in Icc u v, ENNReal.ofReal ((L t)^2)).toReal) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hl : 0 < log 4 := log_pos (by norm_num)
  let c := log 4 / (32*π*C)
  have hc' : 0 < c := by unfold c; positivity
  refine ⟨c,exp (log C + log 4 + c*π),hc',exp_pos _,?_⟩
  intro u v w L β _ hv hw hw' h
  have hq := log_nonneg ((one_le_div hw).mpr (hw'.trans hC))
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (dyadic_mass hC hv hw hw' L β h)
  rw [ENNReal.toReal_ofReal (by positivity)] at hm
  have H := mul_le_mul_of_nonneg_left hm hc'.le
  have he : c * (π + (log (C/w) / log 4 + 1) * (32*π*C)) =
      c * π + log C - log w + log 4 := by
    rw [log_div hc.ne' hw.ne']
    unfold c
    field_simp
    ring
  rw [he] at H
  rw [← exp_add, ← log_le_iff_le_exp hw]
  linarith

end
end PoissonPolygons.Pardon
