module
public import PardonAudit.Subdivision
public import PardonAudit.ConcurrentMidpoint
public import PardonAudit.Growth
open MeasureTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace symmDiff
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body
variable (K : Body) (hv : 1 < K.V)

theorem semi_volume (a : ℝ) (p : Plane)
    (hc : ∀ t ∈ Icc a (a+π), g K hv t p = 0) : K.V = 2 := by
  have ha := sub_eq_zero.mp (hc a (left_mem_Icc.mpr (by linarith [pi_pos])))
  have hb := sub_eq_zero.mp (hc (a+π) (right_mem_Icc.mpr (by linarith [pi_pos])))
  rw [proj_opposite,ha] at hb
  have H := Growth.flip_area K a (K.level a (unit K hv))
  rw [hb,← Angle.coe_add,(K.level_spec _ _).2,(K.level_spec _ _).2] at H
  change (1:ℝ) = K.V - 1 at H
  linarith

theorem through_direction (a : ℝ) (x p : Plane) :
    ∃ t ∈ Icc a (a+π), proj t x = proj t p := by
  let f (t : ℝ) := proj t x - proj t p
  have hh (z : Plane) : Continuous (fun t : ℝ => proj t z) :=
    by simp only [VisibleArc.proj_real]; fun_prop
  have hc : Continuous f := (hh x).sub (hh p)
  have he : f (a+π) = -f a := by unfold f; rw [proj_opposite,proj_opposite];ring
  have hi : (0:ℝ) ∈ uIcc (f a) (f (a+π)) := by
    rw [he,mem_uIcc];rcases le_total (f a) 0 with h|h
    · exact Or.inl ⟨h,by linarith⟩
    exact Or.inr ⟨by linarith,h⟩
  obtain ⟨t,ht,he'⟩ := intermediate_value_uIcc hc.continuousOn hi
  rw [uIcc_of_le (by linarith [pi_pos] : a ≤ a+π)] at ht
  exact ⟨t,ht,sub_eq_zero.mp he'⟩

theorem semi_center (a : ℝ) (p : Plane) (hp : p ∈ interior K.carrier)
    (hc : ∀ t ∈ Icc a (a+π), g K hv t p = 0) :
    ∀ x ∈ K.carrier, p+p-x ∈ K.carrier := by
  intro x hx
  obtain ⟨t,ht,hx'⟩ := through_direction a x p
  exact (concurrent_midpoint K hv (by linarith [pi_pos] : a < a+π) p hp hc t ht x
    ⟨hx,hx'.trans (sub_eq_zero.mp (hc t ht))⟩).1

theorem center_cut (hV : K.V = 2) (p : Plane)
    (hs : ∀ x ∈ K.carrier, p+p-x ∈ K.carrier) (a : ℝ) : g K hv a p = 0 := by
  have hh (x : Plane) : p+p-x ∈ K.carrier ↔ x ∈ K.carrier :=
    ⟨fun h => by simpa using hs _ h,hs x⟩
  have he : cut ((a:Angle) + (π : Angle)) K (-proj a p) =
      (fun x => p+p-x) ⁻¹' cut a K (proj a p) := by
    ext x
    simp only [cut,mem_inter_iff,mem_setOf_eq,mem_preimage,Growth.flip_proj,hh,map_sub,map_add]
    constructor <;> rintro ⟨h,k⟩ <;> exact ⟨by linarith,k⟩
  have hc := Growth.flip_area K a (proj a p)
  have hm : volume (cut ((a:Angle) + (π : Angle)) K (-proj a p)) =
      volume (cut a K (proj a p)) := by
    rw [he]
    exact (Measure.measurePreserving_sub_left volume (p+p)).measure_preimage
      (cut_meas _ _ _).nullMeasurableSet
  have ht : tailArea a K (proj a p) = 1 := by
    unfold tailArea Measure.real at hc ⊢
    rw [hm] at hc
    linarith
  obtain ⟨x,hx⟩ := K.full
  have hp : p ∈ K.carrier := by
    have H := K.convex (interior_subset hx) (hs x (interior_subset hx))
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
    rw [← smul_add,show x + (p+p-x) = p+p by abel,← two_smul ℝ _,smul_smul] at H
    simpa using H
  exact sub_eq_zero.mpr ((tail_strict a K).injOn ⟨p,hp,rfl⟩ (K.level_spec a (unit K hv)).1
    (ht.trans (K.level_spec a (unit K hv)).2.symm))
end
end PoissonPolygons.Pardon.Sweep
