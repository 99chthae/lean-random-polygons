module
public import PoissonPolygons.Preliminaries.DepthProcessGrid
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Strip
variable {K : Body} {P : Measure K.States} [IsProbabilityMeasure P]

theorem depth_restrict (a : Angle) (r : ℝ) (s : K.States) :
    K.depthProcess a (K.afterDepth a r s) = (K.depthProcess a s).restrict (Ioi r) := by
  ext A hA
  have hm := (depth_continuous a K).measurable
  rw [Measure.restrict_apply hA,depthProcess,Measure.map_apply hm hA,afterDepth,
    K.keep_count (hm measurableSet_Ioi) (hm hA),depthProcess,
    Measure.map_apply hm (hA.inter measurableSet_Ioi),preimage_inter]

/-- Joint disintegration at the first depth. For fixed r, the inner process
has unit Poisson law on (r,V] by after_process. The formula includes the
empty sample atom R = V and tests the whole future counting measure. -/
theorem IsUnitPoisson.post_first (hp : K.IsUnitPoisson P) (a : Angle)
    (f : ℝ → Measure ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    (∫⁻ s, f (R a s) ((K.depthProcess a s).restrict (Ioi (R a s))) ∂P) =
      ∫⁻ r, ∫⁻ t, f r (K.depthProcess a (K.afterDepth a r t)) ∂P ∂P.map (R a) := by
  let g (z : ℝ × K.States) := f z.1 (K.depthProcess a z.2)
  have hg : Measurable g :=
    hf.comp (measurable_fst.prodMk ((K.depthProcess_meas a).comp measurable_snd))
  have h : Measurable (fun z : ℝ × K.States => g (z.1,K.afterDepth a z.1 z.2)) :=
    hg.comp (measurable_fst.prodMk (K.afterDepth_meas a))
  have H : Measurable (fun s : K.States => future a id s s) :=
    future_meas a measurable_id measurable_id measurable_id
  have H₂ : Measurable (fun r => ∫⁻ t, f r (K.depthProcess a (K.afterDepth a r t)) ∂P) :=
    h.lintegral_prod_right'
  simp_rw [← depth_restrict]
  change (∫⁻ s, g (future a id s s) ∂P) = _
  rw [← lintegral_map hg H,
    future_law a hp,lintegral_map hg (future_meas a measurable_fst measurable_snd measurable_id)]
  rw [lintegral_map H₂ (R_meas a)]
  exact lintegral_prod _ (hg.comp (future_meas a measurable_fst measurable_snd measurable_id)).aemeasurable

theorem IsUnitPoisson.first_depth (hp : K.IsUnitPoisson P) (a : Angle)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, f (R a s) ∂P) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exp (-r)) * f (min r K.V) := by
  refine (hp.arrivalLaw a 1 le_rfl (fun r _ => f r) (hf.comp measurable_fst)).trans ?_
  apply lintegral_congr
  intro r
  by_cases h : r < K.V
  · rw [if_pos h,min_eq_left h.le,ENNReal.tsum_mul_right]
    change ENNReal.ofReal (exp (-r)) * ((∑' n, poissonPMF
      (min K.V (1*(1+r)) - r).toNNReal n) * f r) = _
    rw [(poissonPMF _).tsum_coe,one_mul]
  rw [if_neg h,min_eq_right (not_lt.mp h)]
end
end PoissonPolygons.Body
