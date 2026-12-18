module
public import PoissonPolygons.Preliminaries.MovingLaw
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body.Strip
@[expose] public section
open Config

def limitCut (K : Body) (H r : ℝ) := min K.V (H*(1+r))

theorem limitCut_bounds (K : Body) {H r : ℝ} (hh : 1 ≤ H) (hr : r ∈ Icc 0 K.V) :
    limitCut K H r ∈ Icc r K.V :=
  ⟨le_min hr.2 (by nlinarith [hr.1]),min_le_left _ _⟩

theorem limitCut_meas (K : Body) (H : ℝ) : Measurable (limitCut K H) := by
  unfold limitCut
  fun_prop

theorem count_limitCut {K : Body} (a : Angle) (H : ℝ) (s : K.States) :
    randomCount a (limitCut K H) s = localM K a H s.val := by
  unfold randomCount N localM
  congr 1
  ext x
  simp only [below,localCap,mem_setOf_eq,limitCut,R,le_min_iff,
    and_iff_right (depth_bounds a K x).2]

theorem positive_branch {K : Body} {P : Measure K.States} [IsProbabilityMeasure P]
    (hp : K.IsUnitPoisson P) (a : Angle) {H : ℝ} (hH : 1 ≤ H)
    (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) (n : ℕ) :
    (∫⁻ s in {s : K.States | localM K a H s.val = n+1},
      f (R a s) (localM K a H s.val) ∂P) =
      ∫⁻ r in Ioc 0 K.V, density n (limitCut K H r) r * f r (1 + n) := by
  let E := {s : K.States | localM K a H s.val = n+1}
  have he : MeasurableSet E := localM_meas a H (measurableSet_singleton _)
  let w := fun r => density n (limitCut K H r) r
  have hw : Measurable w := by
    unfold w density
    have := limitCut_meas K H
    fun_prop
  have hl : (P.restrict E).map (R a) = (volume.restrict (Ioc 0 K.V)).withDensity w := by
    ext B hB
    rw [Measure.map_apply (R_meas _) hB,Measure.restrict_apply ((R_meas _) hB),
      withDensity_apply _ hB,Measure.restrict_restrict hB]
    have hm := moving_law a hp (limitCut_meas K H)
      (fun r hr => limitCut_bounds K hH hr) n hB
    simp_rw [count_limitCut] at hm
    exact hm
  let g := fun r => f r (1 + n)
  have hg : Measurable g := hf.comp (measurable_id.prodMk measurable_const)
  calc
    _ = ∫⁻ s in E, g (R a s) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := P) he] with s hs
      unfold g
      rw [show localM K a H s.val = n+1 from hs,Nat.cast_add,Nat.cast_one,add_comm]
    _ = _ := by
      rw [← lintegral_map hg (R_meas _),hl,lintegral_withDensity_eq_lintegral_mul _ hw hg]
      rfl

theorem split_clock (V : ℝ) (hV : 0 < V) (q : ℝ → ℝ≥0∞) (d : ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exp (-r)) * (if r < V then q r else d)) =
      ENNReal.ofReal (exp (-V)) * d +
      ∫⁻ r in Ioc 0 V, ENNReal.ofReal (exp (-r)) * q r := by
  have he : Ioi (0 : ℝ) = Ici V ∪ Ioo 0 V := by
    ext r
    simp only [mem_Ioi,mem_union,mem_Ici,mem_Ioo]
    constructor
    · exact fun hr => (le_or_gt V r).imp_right fun h => ⟨hr,h⟩
    exact fun h => h.elim hV.trans_le And.left
  have hd : Disjoint (Ici V) (Ioo 0 V) :=
    disjoint_left.mpr fun _ h h' => h'.2.not_ge h
  rw [he,lintegral_union measurableSet_Ioo hd]
  congr 1
  · have hh : (∫⁻ r in Ici V, ENNReal.ofReal (exp (-r))) = ENNReal.ofReal (exp (-V)) := by
      rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi V)
          (Eventually.of_forall fun _ => (exp_pos _).le), integral_exp_neg_Ioi]
    rw [← hh,← lintegral_mul_const d (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with r hr
    rw [if_neg (not_lt.mpr hr)]
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    rw [if_pos hr.2]

end
end PoissonPolygons.Body.Strip
