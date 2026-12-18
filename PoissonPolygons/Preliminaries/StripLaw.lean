module
public import PoissonPolygons.Preliminaries.Strip
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body.Strip
@[expose] public section
open Config

def density (n : ℕ) (c r : ℝ) :=
  ENNReal.ofReal (exp (-c) * (c-r)^n / (n.factorial:ℝ))

theorem density_factor (n : ℕ) {c r : ℝ} (h : r ≤ c) :
    density n c r = ENNReal.ofReal (exp (-r)) *
      ENNReal.ofReal (poissonPMFReal (c-r).toNNReal n) := by
  rw [density, ← ENNReal.ofReal_mul (exp_pos _).le,poissonPMFReal,
    Real.coe_toNNReal _ (sub_nonneg.mpr h),← mul_div_assoc,← mul_assoc,← exp_add,
    show -r + -(c-r) = -c by ring]

theorem density_integral (n : ℕ) {t c : ℝ} (h : t ≤ c) :
    (∫⁻ r in Ioc t c, density n c r) = density (n+1) c t := by
  let f := fun r : ℝ => exp (-c) * (c-r)^n / (n.factorial:ℝ)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Ioc t c) :=
    (hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc t c)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    have := sub_nonneg.mpr hr.2
    exact show 0 ≤ exp (-c) * (c-r)^n / (n.factorial:ℝ) by positivity
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,← intervalIntegral.integral_of_le h]
  unfold f
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u => u^n),integral_pow,
    sub_self,zero_pow (by omega : n+1 ≠ 0),sub_zero,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ]
  congr 1
  rw [← div_div]
  ring

variable {K : Body} {P : Measure K.States} [IsProbabilityMeasure P]
  (a : Angle) {c : ℝ}

omit [IsProbabilityMeasure P] in
theorem strip_tail (hp : K.IsUnitPoisson P) (hc : c ∈ Icc 0 K.V) (n : ℕ) (t : ℝ) :
    P {s | t < R a s ∧ N a c s = n+1} =
      ∫⁻ r in Ioi t ∩ Ioc 0 c, density n c r := by
  have hi : Ioi t ∩ Ioc 0 c = Ioc (max t 0) c := by ext; simp [and_assoc]
  rw [hi]
  by_cases ht : t < c
  · rw [density_integral n (max_le ht.le hc.1)]
    by_cases h : 0 ≤ t
    · rw [max_eq_left h]
      exact strip_event a hp h ht hc.2 _
    have he : {s : K.States | t < R a s ∧ N a c s = n+1} =
        {s | N a c s = n+1} := by
      ext s
      exact and_iff_right ((lt_of_not_ge h).trans_le (minDepth_bounds K a s.val).1)
    rw [he,N_law a hp hc,max_eq_right (le_of_not_ge h),density,sub_zero]
    change ENNReal.ofReal (poissonPMFReal c.toNNReal (n+1)) = _
    rw [poissonPMFReal,Real.coe_toNNReal _ hc.1]
  · have he : {s : K.States | t < R a s ∧ N a c s = n+1} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun s hs => ht (hs.1.trans_le (R_le_of_N a s hs.2))
    rw [he,measure_empty,Ioc_eq_empty (not_lt.mpr (le_max_of_le_left (le_of_not_gt ht)))]
    simp

theorem ext_tail {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ t, μ (Ioi t) = ν (Ioi t)) : μ = ν := by
  apply Measure.ext_of_Ioc
  intro t u htu
  rw [← Ioi_diff_Ioi,measure_diff (Ioi_subset_Ioi htu.le) measurableSet_Ioi.nullMeasurableSet
    (measure_ne_top μ _),measure_diff (Ioi_subset_Ioi htu.le) measurableSet_Ioi.nullMeasurableSet
    (by rw [← h]; finiteness),h,h]

/-- Joint law restricted to a positive count on a deterministic depth interval. -/
theorem fixed_strip_law (hp : K.IsUnitPoisson P) (hc : c ∈ Icc 0 K.V) (n : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P {s | R a s ∈ B ∧ N a c s = n+1} =
      ∫⁻ r in B ∩ Ioc 0 c, density n c r := by
  have he : (P.restrict {s | N a c s = n+1}).map (R a) =
      (volume.restrict (Ioc 0 c)).withDensity (density n c) := by
    apply ext_tail
    intro t
    rw [Measure.map_apply (R_meas _) measurableSet_Ioi,
      Measure.restrict_apply ((R_meas _) measurableSet_Ioi),
      withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
    exact strip_tail a hp hc n t
  have hh := congrArg (fun μ : Measure ℝ => μ B) he
  dsimp only at hh
  rw [Measure.map_apply (R_meas _) hB,Measure.restrict_apply ((R_meas _) hB),
    withDensity_apply _ hB,Measure.restrict_restrict hB] at hh
  exact hh

end
end PoissonPolygons.Body.Strip
