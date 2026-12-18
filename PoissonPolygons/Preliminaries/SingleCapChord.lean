module
public import PardonAudit.Endpoint
public import PoissonPolygons.Preliminaries.Chord
open MeasureTheory Set Real TopologicalSpace
noncomputable section
namespace PoissonPolygons.Pardon
public section
open Body

theorem diameter_line {S : Set Plane} (hc : IsCompact S) (hv : Convex ℝ S)
    {p q : Plane} (hp : p ∈ S) (hq : q ∈ S)
    (hd : Metric.diam S = dist p q) (hl : 0 < Metric.diam S) (x : ℝ) :
    p + x • (q-p) ∈ S ↔ x ∈ Icc 0 1 := by
  constructor
  · intro hx
    have hu := Metric.dist_le_diam_of_mem hc.isBounded hx hp
    have hw := Metric.dist_le_diam_of_mem hc.isBounded hx hq
    have hh : 0 < ‖q-p‖ := by rwa [hd,dist_comm,dist_eq_norm] at hl
    have he : p + x • (q-p) - q = (x-1) • (q-p) := by
      rw [sub_smul,one_smul];abel
    rw [hd,dist_comm p q,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      dist_eq_norm] at hu
    rw [hd,dist_comm p q,dist_eq_norm,he,norm_smul,Real.norm_eq_abs,dist_eq_norm] at hw
    have hu' := (le_of_mul_le_mul_right (hu.trans_eq (one_mul _).symm) hh)
    have hw' := (le_of_mul_le_mul_right (hw.trans_eq (one_mul _).symm) hh)
    exact ⟨by linarith [(abs_le.mp hw').1],(abs_le.mp hu').2⟩
  intro hx
  have he : p + x • (q-p) = (1-x) • p + x • q := by
    rw [smul_sub,sub_smul,one_smul];abel
  rw [he]
  exact hv hp hq (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel _ _)

theorem chord_convex (K : Body) (a : Angle) (r : Icc 0 K.V) :
    Convex ℝ (K.chord a r) := by
  intro p hp q hq u v hu hv he
  refine ⟨K.convex hp.1 hq.1 hu hv he,?_⟩
  simp only [map_add,map_smul,hp.2,hq.2,smul_eq_mul,← add_mul,he,one_mul]

end
end PoissonPolygons.Pardon
