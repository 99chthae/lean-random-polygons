module
public import PoissonPolygons.Preliminaries.Strip
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body.Strip
@[expose] public section
open Config
variable {K : Body} {P : Measure K.States}

theorem localM_zero (s : K.States) (a : Angle) {H : ℝ} (hH : 1 ≤ H) :
    localM K a H s.val = 0 ↔ s.val.pts.card = 0 := by
  by_cases hs : s.val.pts.Nonempty
  · have hpos : 0 < localM K a H s.val := by
      unfold localM count
      rw [ncard_pos (s.val.pts.finite_toSet.inter_of_left _)]
      obtain ⟨x,hx,he⟩ := s.val.pts.exists_mem_eq_inf' hs (depth a K)
      have hr := (depth_bounds a K x).1
      refine ⟨x,hx,s.property hx,?_⟩
      rw [minDepth,dif_pos hs,he]
      exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) hH)
    simp [hpos.ne',hs.card_pos.ne']
  have he := Finset.not_nonempty_iff_eq_empty.mp hs
  simp [localM,count,he]

theorem empty_branch [IsProbabilityMeasure P] (hp : K.IsUnitPoisson P) (a : Angle)
    {H : ℝ} (hH : 1 ≤ H) (f : ℝ → ℝ → ℝ≥0∞) :
    (∫⁻ s in {s : K.States | localM K a H s.val = 0}, f (R a s) (localM K a H s.val) ∂P) =
      ENNReal.ofReal (exp (-K.V)) * f K.V 0 := by
  simp_rw [localM_zero _ a hH]
  let E := {s : K.States | s.val.pts.card = 0}
  have hm : MeasurableSet E := (card_meas.comp measurable_subtype_coe) (measurableSet_singleton 0)
  have he : P E = ENNReal.ofReal (exp (-K.V)) := by
    change P {s : K.States | s.val.pts.card = 0} = _
    rw [hp.totalLaw 0]
    change ENNReal.ofReal (poissonPMFReal K.V.toNNReal 0) = _
    rw [poissonPMFReal,Real.coe_toNNReal _ K.V_pos.le]
    simp
  rw [← he,mul_comm,← setLIntegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hm] with s hs
  have hc : s.val.pts.card = 0 := hs
  have hn : ¬ s.val.pts.Nonempty := fun h => h.card_pos.ne' hc
  rw [R,minDepth,dif_neg hn,(localM_zero s a hH).mpr hc,Nat.cast_zero]

end
end PoissonPolygons.Body.Strip
