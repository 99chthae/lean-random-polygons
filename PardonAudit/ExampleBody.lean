module
public import PardonAudit.Sharp
public import Mathlib.Analysis.Convex.Join
open MeasureTheory Real Set
open scoped ENNReal symmDiff RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep.Example
@[expose] public section
open Body

/-- The disk with a protruding vertex, in coordinates scaled by √(2/π). -/
def apex : Plane := !₂[-6/5 * radius, 0]

theorem disk_zero : (0 : Plane) ∈ disk.carrier := Metric.mem_closedBall_self radius_pos.le

theorem joined : convexHull ℝ (insert apex disk.carrier) =
    (fun p : ℝ × Plane => (1-p.1) • apex + p.1 • p.2) '' (Icc 0 1 ×ˢ disk.carrier) := by
  rw [convexHull_insert ⟨0,disk_zero⟩,disk.convex.convexHull_eq,convexJoin_singleton_left]
  ext z
  simp only [mem_iUnion,segment_eq_image,mem_image,Prod.exists,mem_prod]
  grind

theorem incl : disk.carrier ⊆ convexHull ℝ (insert apex disk.carrier) :=
  (subset_insert _ _).trans (subset_convexHull _ _)

def body : Body where
  carrier := convexHull ℝ (insert apex disk.carrier)
  compact := by rw [joined]; exact (isCompact_Icc.prod disk.compact).image (by fun_prop)
  convex := convex_convexHull _ _
  full := disk.full.mono (interior_mono incl)

theorem apex_mem : apex ∈ body.carrier := subset_convexHull ℝ _ (mem_insert _ _)

theorem norm_sq (z : Plane) : ‖z‖^2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_two,sq]

theorem apex_out : apex ∉ disk.carrier := by
  intro h
  have he := norm_sq apex
  change ‖apex‖^2 = (-6/5 * radius)^2 + (0:ℝ)^2 at he
  change apex ∈ Metric.closedBall (0 : Plane) radius at h
  rw [Metric.mem_closedBall,dist_zero_right] at h
  nlinarith [norm_nonneg apex, radius_pos]

theorem larger : 2 < body.V := by
  have h : ¬ interior body.carrier ⊆ disk.carrier := by
    intro hi
    have H := closure_minimal hi disk.compact.isClosed
    rw [body.convex.closure_interior_eq_closure_of_nonempty_interior body.full] at H
    exact apex_out (H (subset_closure apex_mem))
  have hp := (isOpen_interior.sdiff disk.compact.isClosed).measure_pos volume
    (not_subset.mp h |>.elim fun x hx => ⟨x,hx⟩)
  have ho : volume (body.carrier \ disk.carrier) ≠ 0 :=
    (hp.trans_le (measure_mono (diff_subset_diff_left interior_subset))).ne'
  have hf : volume body.carrier ≠ ∞ := body.compact.measure_lt_top.ne
  have hr := ENNReal.toReal_pos ho (measure_ne_top_of_subset diff_subset hf)
  have he := measureReal_diff_add_inter disk.compact.measurableSet hf
  rw [inter_eq_self_of_subset_right (show disk.carrier ⊆ body.carrier from incl)] at he
  change volume.real (body.carrier \ disk.carrier) + disk.V = body.V at he
  rw [disk_volume] at he
  exact he ▸ lt_add_of_pos_left _ hr

theorem bound (z : Plane) (h : ⟪z,apex⟫ ≤ ‖z‖ * radius) (x : Plane) (hx : x ∈ body.carrier) :
    ⟪z,x⟫ ≤ ‖z‖ * radius := by
  change x ∈ convexHull ℝ (insert apex disk.carrier) at hx
  rw [joined] at hx
  obtain ⟨⟨t,y⟩,⟨⟨ht,ht'⟩,hy⟩,rfl⟩ := hx
  have hn : ‖y‖ ≤ radius := by simpa [disk,Metric.mem_closedBall] using hy
  have hb := (le_abs_self _).trans ((abs_real_inner_le_norm z y).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg z)))
  simp only [inner_add_right,real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hb ht]

end
end PoissonPolygons.Pardon.Sweep.Example
