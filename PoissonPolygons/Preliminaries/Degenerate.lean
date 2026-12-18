module
public import PoissonPolygons.Preliminaries.SideSegment
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Real Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace PoissonPolygons
@[expose] public section

theorem volume_hull_zero (s : Finset Plane)
    (he : ¬ (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
    volume (convexHull ℝ (s : Set Plane)) = 0 := by
  have hn := mt (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr he
  exact measure_mono_null (subset_affineSpan ℝ _) (Measure.addHaar_affineSubspace volume _ hn)

theorem vertexCount_empty : vertexCount ∅ = 0 := by simp [vertexCount]

theorem vertexCount_singleton (x : Plane) : vertexCount {x} = 1 := by
  simp [vertexCount,extremePoints_singleton]

theorem segment_of_empty_interior {S : Set Plane} (hc : IsCompact S) (hv : Convex ℝ S)
    (hne : S.Nontrivial) (he : ¬ (interior S).Nonempty) :
    ∃ x y, x ≠ y ∧ S = segment ℝ x y := by
  have hn := mt hv.interior_nonempty_iff_affineSpan_eq_top.mpr he
  have hs := subset_affineSpan ℝ S
  have hdir := mt (AffineSubspace.direction_eq_top_iff_of_nonempty
    (hne.nonempty.mono hs)).mp hn
  obtain ⟨v,hv',hnv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hdir)
  have hn' : ‖polarCoord v‖ ≠ 0 := by
    intro h
    apply hnv
    simpa [h] using (polar_repr v).symm
  apply segment_of_const_proj hc hv hne ((polarCoord v).arg : Angle)
  intro x hx y hy
  have ho : ⟪v,x-y⟫ = 0 := Submodule.inner_left_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction (hs hx) (hs hy)) hv'
  rw [← polar_repr v,real_inner_smul_left,inner_sub_right] at ho
  exact sub_eq_zero.mp ((mul_eq_zero.mp ho).resolve_left hn')

theorem endpoint_extreme {x y : Plane} (hne : x ≠ y) :
    x ∈ (segment ℝ x y).extremePoints ℝ := by
  have h : x ∉ convexHull ℝ (({x,y} : Finset Plane).erase x : Set Plane) := by
    simp [hne]
  obtain ⟨θ,hθ⟩ := exists_visible h
  simpa [convexHull_pair] using extreme_of_visible (by simp : x ∈ ({x,y} : Finset Plane)) hθ

theorem vertexCount_two (s : Finset Plane)
    (he : ¬ (interior (convexHull ℝ (s : Set Plane))).Nonempty) (hs : 2 ≤ s.card) :
    vertexCount s = 2 := by
  have ht := Finset.nontrivial_coe.mpr (Finset.one_lt_card_iff_nontrivial.mp hs)
  obtain ⟨x,y,hne,eq⟩ := segment_of_empty_interior s.finite_toSet.isCompact_convexHull
    (convex_convexHull ℝ _) (ht.mono (subset_convexHull ℝ _)) he
  have hx := endpoint_extreme hne
  have hy := endpoint_extreme hne.symm
  rw [segment_symm] at hy
  have hp : (segment ℝ x y).extremePoints ℝ = {x,y} := by
    refine Subset.antisymm ?_ (insert_subset hx (singleton_subset_iff.mpr hy))
    rw [← convexHull_pair]
    exact extremePoints_convexHull_subset
  rw [vertexCount,eq,hp,ncard_pair hne]

end
end PoissonPolygons
