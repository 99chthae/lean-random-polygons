module
public import PoissonPolygons.Preliminaries.DepthProcess
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body.Strip
@[expose] public section
variable {K : Body} {P : Measure K.States} [IsProbabilityMeasure P] (a : Angle)

theorem future_cut (hp : K.IsUnitPoisson P) {t c : ℝ} (ht : t ≤ c)
    {D : Set K.States} (hD : MeasurableSet D) :
    P ((R a ⁻¹' Iic t) ∩ (K.afterDepth a c ⁻¹' D)) =
      P (R a ⁻¹' Iic t) * P (K.afterDepth a c ⁻¹' D) := by
  by_cases h : t < K.V
  · have hb := below_meas a K t
    have H := (hp.indep_keep hb).measure_inter_preimage_eq_mul
      ({0}ᶜ : Set ℝ≥0∞) (K.afterDepth a c ⁻¹' D)
      (measurableSet_singleton _).compl
      (K.keep_meas ((depth_continuous a K).measurable measurableSet_Ioi) hD)
    have h₁ : (fun s => K.counting s (below K a t)) ⁻¹' ({0}ᶜ : Set ℝ≥0∞) =
        R a ⁻¹' Iic t := by
      ext s
      simp only [mem_preimage,mem_compl_iff,mem_singleton_iff,mem_Iic,K.counting_apply _ _ hb,
        Nat.cast_eq_zero,← not_lt,void_iff a s h,N]
    have h₂ : K.keep (below K a t)ᶜ ⁻¹' (K.afterDepth a c ⁻¹' D) =
        K.afterDepth a c ⁻¹' D := by
      ext s
      have he : K.afterDepth a c (K.keep (below K a t)ᶜ s) = K.afterDepth a c s := by
        apply Subtype.ext
        change (K.afterDepth a c (K.keep (below K a t)ᶜ s)).val.pts =
          (K.afterDepth a c s).val.pts
        ext x
        simp only [afterDepth,keep,Config.pts,Finset.mem_filter,mem_preimage,mem_Ioi,mem_compl_iff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hx => (ht.trans_lt h.2).not_ge hx.2⟩,h.2⟩⟩
      simp only [mem_preimage,he]
    rw [h₁,h₂] at H
    exact H
  have he : (R a : K.States → ℝ) ⁻¹' Iic t = univ :=
    eq_univ_of_forall fun s => (Config.minDepth_bounds K a s.val).2.trans (le_of_not_gt h)
  rw [he,univ_inter,measure_univ,one_mul]

theorem future_rect (hp : K.IsUnitPoisson P) (c : ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) {D : Set K.States} (hD : MeasurableSet D) :
    P ((R a ⁻¹' (B ∩ Iic c)) ∩ (K.afterDepth a c ⁻¹' D)) =
      P (R a ⁻¹' (B ∩ Iic c)) * P (K.afterDepth a c ⁻¹' D) := by
  let U := K.afterDepth a c ⁻¹' D
  have he : ((P.restrict U).map (R a)).restrict (Iic c) =
      P U • (P.map (R a)).restrict (Iic c) := by
    apply Measure.ext_of_Iic
    intro t
    rw [Measure.restrict_apply measurableSet_Iic,Measure.smul_apply,
      Measure.restrict_apply measurableSet_Iic,Iic_inter_Iic,Measure.map_apply (R_meas _) measurableSet_Iic,
      Measure.restrict_apply ((R_meas _) measurableSet_Iic),
      Measure.map_apply (R_meas _) measurableSet_Iic,smul_eq_mul,mul_comm]
    exact future_cut a hp (min_le_right _ _) hD
  have H := congrArg (fun μ : Measure ℝ => μ B) he
  dsimp only at H
  rw [Measure.restrict_apply hB,Measure.smul_apply,Measure.restrict_apply hB,
    Measure.map_apply (R_meas _) (hB.inter measurableSet_Iic),
    Measure.restrict_apply ((R_meas _) (hB.inter measurableSet_Iic)),
    Measure.map_apply (R_meas _) (hB.inter measurableSet_Iic),smul_eq_mul,mul_comm] at H
  exact H

theorem future_fixed (hp : K.IsUnitPoisson P) (c : ℝ) :
    (P.restrict (R a ⁻¹' Iic c)).map (fun s => (R a s,K.afterDepth a c s)) =
      ((P.map (R a)).restrict (Iic c)).prod (P.map (K.afterDepth a c)) := by
  have hm : Measurable (K.afterDepth a c) :=
    K.keep_meas ((depth_continuous a K).measurable measurableSet_Ioi)
  symm
  apply Measure.prod_eq
  intro B D hB hD
  rw [Measure.map_apply ((R_meas a).prodMk hm) (hB.prod hD),
    Measure.restrict_apply (((R_meas a).prodMk hm) (hB.prod hD)),
    Measure.restrict_apply hB,Measure.map_apply (R_meas a) (hB.inter measurableSet_Iic),
    Measure.map_apply hm hD,← future_rect a hp c hB hD]
  congr 1
  ext s
  exact and_assoc.trans (and_congr_right (fun _ => and_comm)) |>.trans and_assoc.symm
end
end PoissonPolygons.Body.Strip
