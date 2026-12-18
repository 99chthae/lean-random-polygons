module
public import PoissonPolygons.Preliminaries.MovingStrip
open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body.Strip
@[expose] public section
open Config

theorem measure_limit {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : ℕ → Set X} {D : Set X} (he : ∀ i, MeasurableSet (E i)) (hd : MeasurableSet D)
    (h : ∀ x, ∀ᶠ i in atTop, x ∈ E i ↔ x ∈ D) :
    Tendsto (fun i => μ (E i)) atTop (𝓝 (μ D)) := by
  have ht : Tendsto (fun i => ∫⁻ x, (E i).indicator (1 : X → ℝ≥0∞) x ∂μ) atTop
      (𝓝 (∫⁻ x, D.indicator 1 x ∂μ)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    · exact fun i => measurable_const.indicator (he i)
    · intro i
      exact Eventually.of_forall fun x => indicator_le_self' (fun _ _ => zero_le _) _
    · simp [measure_ne_top μ]
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [h x] with i hi
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx,indicator_of_mem (hi.mpr hx)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (mt hi.mp hx)]
  simpa only [lintegral_indicator_one (he _),lintegral_indicator_one hd] using ht

theorem density_le (n : ℕ) {c r : ℝ} (hr : 0 ≤ r) (hc : r ≤ c) :
    density n c r ≤ 1 := by
  rw [density_factor n hc]
  apply mul_le_one₀ _ (zero_le _) _
  · exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (by linarith))
  · exact (poissonPMF (c-r).toNNReal).coe_le_one n

variable {K : Body} {P : Measure K.States} [IsProbabilityMeasure P] (a : Angle)

/-- The upper grid converges from above, so points exactly on the random
cut remain included. The density is continuous in the cutoff on [r,V]. -/
theorem moving_law (hp : K.IsUnitPoisson P) {g : ℝ → ℝ} (hg : Measurable g)
    (h : ∀ r ∈ Icc 0 K.V, g r ∈ Icc r K.V)
    (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    P {s | R a s ∈ B ∧ randomCount a g s = n+1} =
      ∫⁻ r in B ∩ Ioc 0 K.V, density n (g r) r := by
  let G := fun m => grid K.V m ∘ cell g m
  have hcell (m : ℕ) : Measurable (cell g m) :=
    Nat.measurable_ceil.comp (hg.mul_const _)
  have hG (m : ℕ) : Measurable (G m) := (measurable_of_countable _).comp (hcell m)
  have hbound (r : ℝ) (hr : r ∈ Icc 0 K.V) : g r ∈ Icc 0 K.V :=
    ⟨hr.1.trans (h r hr).1,(h r hr).2⟩
  have hlow (m : ℕ) (r : ℝ) (hr : r ∈ Ioc 0 K.V) : r ≤ G m r := by
    have hu := h r (Ioc_subset_Icc_self hr)
    exact hu.1.trans (grid_upper hu.2 m)
  have he (f : ℝ → ℝ) (hf : Measurable f) :
      MeasurableSet {s : K.States | R a s ∈ B ∧ randomCount a f s = n+1} :=
    ((R_meas a) hB).inter ((randomCount_meas a hf) (measurableSet_singleton _))
  have hl := measure_limit (μ := P) (fun m => he (G m) (hG m)) (he g hg) (by
    intro s
    filter_upwards [randomCount_limit a s (hbound _ (minDepth_bounds K a s.val))] with i hi
    simp only [G,hi])
  have heq (m : ℕ) := finite_strip_law a hp (hcell m) (grid_bounds K m) (hlow m) n hB
  have hu : Tendsto (fun m => ∫⁻ r in B ∩ Ioc 0 K.V, density n (G m r) r)
      atTop (𝓝 (∫⁻ r in B ∩ Ioc 0 K.V, density n (g r) r)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    · intro m
      unfold density
      have := hG m
      fun_prop
    · intro m
      filter_upwards [ae_restrict_mem (μ := volume) (hB.inter measurableSet_Ioc)] with r hr
      exact density_le n hr.2.1.le (hlow m _ hr.2)
    · rw [lintegral_const, Measure.restrict_apply_univ,one_mul]
      exact ne_of_lt ((measure_mono inter_subset_right).trans_lt
        (by rw [Real.volume_Ioc]; finiteness))
    · filter_upwards [ae_restrict_mem (μ := volume) (hB.inter measurableSet_Ioc)] with r hr
      have hd : Continuous (fun c => density n c r) := by unfold density; apply ENNReal.continuous_ofReal.comp; fun_prop
      exact (hd.tendsto _).comp (grid_limit (hbound _ (Ioc_subset_Icc_self hr.2)))
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall heq)) hu

end
end PoissonPolygons.Body.Strip
