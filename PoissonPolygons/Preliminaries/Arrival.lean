module
public import PoissonPolygons.Preliminaries.ArrivalPositive
public import PoissonPolygons.Preliminaries.ArrivalZero
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Strip Config

/-- Law of the first depth and the number of points up to the moving enlarged
cut. The kernel identity is valid for arbitrary nonnegative measurable tests. -/
theorem IsUnitPoisson.arrivalLaw {K : Body} {P : Measure K.States}
    [IsProbabilityMeasure P] (hp : K.IsUnitPoisson P) (a : Angle) (H : ℝ)
    (hH : 1 ≤ H) : K.ArrivalLaw P a H := by
  intro f hf
  let E := fun n : ℕ => {s : K.States | localM K a H s.val = n}
  have hm (n : ℕ) : MeasurableSet (E n) :=
    localM_meas a H (measurableSet_singleton n)
  have hd : Pairwise (Function.onFun Disjoint E) :=
    fun i j hij => disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
  have he : ⋃ n, E n = univ :=
    eq_univ_of_forall fun s => mem_iUnion.mpr ⟨_,rfl⟩
  let F := fun s : K.States => f (R a s) (localM K a H s.val)
  have hs : (∫⁻ s, F s ∂P) = ∑' n, ∫⁻ s in E n, F s ∂P := by
    rw [← lintegral_iUnion hm hd,he,Measure.restrict_univ]
  change (∫⁻ s, F s ∂P) = _
  have he0 : (∫⁻ s in E 0, F s ∂P) = ENNReal.ofReal (exp (-K.V)) * f K.V 0 :=
    empty_branch hp a hH f
  rw [hs,tsum_eq_zero_add' ENNReal.summable,he0,
    split_clock K.V K.V_pos]
  congr 1
  let G := fun n : ℕ => fun r => density n (limitCut K H r) r * f r (1 + n)
  have hg (n : ℕ) : Measurable (G n) := by
    have hu : Measurable (fun r => f r (1 + n)) := hf.comp (measurable_id.prodMk measurable_const)
    have := limitCut_meas K H
    exact Measurable.mul (by unfold density; fun_prop) hu
  calc
    _ = ∑' n : ℕ, ∫⁻ r in Ioc 0 K.V, G n r :=
      tsum_congr fun n => positive_branch hp a hH f hf n
    _ = _ := by
      rw [← lintegral_tsum (fun n => (hg n).aemeasurable)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      unfold G
      rw [density_factor n (limitCut_bounds K hH (Ioc_subset_Icc_self hr)).1,mul_assoc]
      rfl

end
end PoissonPolygons.Body
