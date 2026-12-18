module
public import PardonAudit.LiftChord
public import Mathlib.Analysis.Convex.Measure

open MeasureTheory Set Real Metric
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Lift

/-- A genuine cut through a bounded convex set passes through the interior,
even when some or all of its boundary has been omitted. -/
theorem cut_interior {S : Set Plane} (hs : BoundedConvex S) {a : Angle} {x : Plane}
    (hpos : 0 < depthAt S a x) (hlt : depthAt S a x < volume.real S) :
    ∃ z ∈ interior S, proj a z = proj a x := by
  have hf := hs.2.addHaar_frontier volume
  have hlo : ∃ p ∈ interior S, proj a p ≤ proj a x := by
    by_contra! h
    have hu : S ⊆ C S a x ∪ frontier S := by
      intro p hp
      by_cases hi : p ∈ interior S
      · exact Or.inl ⟨(h p hi).le,hp⟩
      exact Or.inr ⟨subset_closure hp,hi⟩
    have hh : volume S ≤ volume (C S a x) := by
      refine (measure_mono hu).trans ((measure_union_le _ _).trans ?_)
      rw [hf,add_zero]
    exact hlt.not_ge (ENNReal.toReal_mono
      ((hs.1.subset (show C S a x ⊆ S from fun _ hp => hp.2)).measure_lt_top.ne) hh)
  have hhi : ∃ p ∈ interior S, proj a x ≤ proj a p := by
    by_contra! h
    have hu : C S a x ⊆ frontier S := by
      intro p hp
      exact ⟨subset_closure hp.2,fun hi => (h p hi).not_ge hp.1⟩
    have he := measure_mono_null hu hf
    exact hpos.ne' (show (volume (C S a x)).toReal = 0 by rw [he]; rfl)
  obtain ⟨p,hp,hp'⟩ := hlo
  obtain ⟨q,hq,hq'⟩ := hhi
  exact hs.2.interior.isPreconnected.intermediate_value hp hq
    (proj a).continuous.continuousOn (show proj a x ∈ Icc _ _ from ⟨hp',hq'⟩)

theorem width_pos {S : Set Plane} (hs : BoundedConvex S) {t : ℝ} {x : Plane}
    (hpos : 0 < depthAt S (n t) x) (hlt : depthAt S (n t) x < volume.real S) :
    0 < width S (n t) x := by
  obtain ⟨z,hz,hz'⟩ := cut_interior hs hpos hlt
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let v := (r/2) • e t
  have hd : dist (z+v) z = r/2 := by
    rw [dist_eq_norm,add_sub_cancel_left]
    unfold v
    rw [norm_smul,norm_e,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have he : proj (n t) (z+v) = proj (n t) x := by
    rw [map_add,hz',add_eq_left]
    unfold v
    rw [map_smul,proj_cross,cross_unit,sub_self,sin_zero,smul_zero]
  let F := {p ∈ S | proj (n t) p = proj (n t) x}
  have hF : Bornology.IsBounded F := hs.1.subset (fun _ hp => hp.1)
  exact lt_of_lt_of_le (show 0 < dist (z+v) z by rw [hd]; positivity)
    (Metric.dist_le_diam_of_mem hF ⟨hb (mem_ball.mpr (by rw [hd]; linarith)),he⟩
      ⟨interior_subset hz,hz'⟩)

/-- Exact stretch on the full section, without requiring the diameter
to be attained. -/
theorem width_image {T : Transform} {t : ℝ} {a : Angle}
    (h : Carries T (n t) a) {S : Set Plane} (hb : Bornology.IsBounded S) (x : Plane) :
    width (T '' S) a (T x) = ‖w T t‖ * width S (n t) x := by
  let F := {z ∈ S | proj (n t) z = proj (n t) x}
  let G := {z ∈ T '' S | proj a z = proj a (T x)}
  have hf : Bornology.IsBounded F := hb.subset (fun _ hz => hz.1)
  have hg : Bornology.IsBounded G :=
    (hb.isCompact_closure.image T.continuous).isBounded.subset
      (fun _ hz => image_mono subset_closure hz.1)
  have he (z : Plane) : proj (n t) z = proj (n t) x ↔ proj a (T z) = proj a (T x) := by
    rw [le_antisymm_iff,le_antisymm_iff,h z x,h x z]
  have hi {z : Plane} (hz : z ∈ F) : T z ∈ G :=
    ⟨mem_image_of_mem T hz.1,(he z).mp hz.2⟩
  change diam G = ‖w T t‖ * diam F
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (mul_nonneg (norm_nonneg _) diam_nonneg)
    rintro _ ⟨⟨p,hp,rfl⟩,hp'⟩ _ ⟨⟨q,hq,rfl⟩,hq'⟩
    have hu := (he p).mpr hp'
    have hv := (he q).mpr hq'
    rw [chord_dist T (hu.trans hv.symm)]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hf ⟨hp,hu⟩ ⟨hq,hv⟩)
      (norm_nonneg _)
  · rw [mul_comm,← le_div_iff₀ (w_pos T t)]
    apply Metric.diam_le_of_forall_dist_le (div_nonneg diam_nonneg (norm_nonneg _))
    intro p hp q hq
    rw [le_div_iff₀ (w_pos T t),mul_comm,← chord_dist T (hp.2.trans hq.2.symm)]
    exact Metric.dist_le_diam_of_mem hg (hi hp) (hi hq)

end
end PoissonPolygons.Pardon
