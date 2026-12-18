module
public import PoissonPolygons.Preliminaries.SideBijection

open Real Set
noncomputable section
namespace PoissonPolygons
@[expose] public section

/-- A nontrivial compact convex subset of a supporting line fills the
closed segment between its two tangent extrema. -/
theorem segment_of_const_proj {S : Set Plane} (hc : IsCompact S) (hv : Convex ℝ S)
    (hne : S.Nontrivial) (θ : Angle) (hp : ∀ x ∈ S, ∀ y ∈ S, proj θ x = proj θ y) :
    ∃ x y, x ≠ y ∧ S = segment ℝ x y := by
  have hf : Continuous (slopeAt θ) := by unfold slopeAt; fun_prop
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hne.nonempty hf.continuousOn
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hne.nonempty hf.continuousOn
  have sub := hv.segment_subset hx hy
  have eq : S = segment ℝ x y := by
    refine Subset.antisymm (fun z hz => ?_) sub
    obtain ⟨w,hw,heq⟩ := (convex_segment (𝕜 := ℝ) x y).isPreconnected.intermediate_value
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) hf.continuousOn
      (show slopeAt θ z ∈ Icc _ _ from ⟨hmin hz,hmax hz⟩)
    rwa [← proj_slope_inj (hp w (sub hw) z hz) heq]
  refine ⟨x,y,?_,eq⟩
  rintro rfl
  rw [segment_same] at eq
  exact hne.not_subsingleton (eq.symm ▸ subsingleton_singleton)

theorem sideNormal_iff_segment (s : Finset Plane) (θ : Angle) :
    SideNormal s θ ↔ ∃ x y, x ≠ y ∧
      {z ∈ convexHull ℝ (s : Set Plane) |
       proj θ z = support (convexHull ℝ (s : Set Plane)) θ} = segment ℝ x y := by
  rw [sideNormal_iff_face]
  constructor
  · intro hn
    refine segment_of_const_proj ?_ ?_ hn θ (fun _ hx _ hy => hx.2.trans hy.2.symm)
    · exact s.finite_toSet.isCompact_convexHull.inter_right
        (isClosed_eq (proj θ).continuous continuous_const)
    · exact (convex_convexHull ℝ _).inter (convex_hyperplane (proj θ).isLinear _)
  · rintro ⟨x,y,hne,he⟩
    rw [he]
    exact ⟨x,left_mem_segment ℝ x y,y,right_mem_segment ℝ x y,hne⟩

theorem turnVertex_endpoint {s : Finset Plane} {θ : Angle} (h : SideNormal s θ)
    {x y : Plane} (he : {z ∈ convexHull ℝ (s : Set Plane) |
       proj θ z = support (convexHull ℝ (s : Set Plane)) θ} = segment ℝ x y) :
    x = turnVertex s θ ∨ y = turnVertex s θ := by
  have hv := turnVertex_spec h
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  rw [← he] at hx hy
  apply (mem_extremePoints_iff_forall_segment.mp hv.extreme).2 x hx.1 y hy.1
  rw [← he,support_hull]
  exact ⟨subset_convexHull ℝ _ hv.1,hv.2.1⟩

namespace Body.Division
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)

theorem localCount_congr_endpoints (i : Fin d.m) {s u : Finset Plane}
    (hs : (interior (convexHull ℝ (s : Set Plane))).Nonempty)
    (hu : (interior (convexHull ℝ (u : Set Plane))).Nonempty)
    (he : EqOn (support (convexHull ℝ (s : Set Plane)))
      (support (convexHull ℝ (u : Set Plane))) (d.J i))
    (hns : ¬ SideNormal s (d.a i) ∧ ¬ SideNormal s (d.right i))
    (hnu : ¬ SideNormal u (d.a i) ∧ ¬ SideNormal u (d.right i)) :
    d.localCount i s = d.localCount i u := d.localCount_congr i hs hu he hns.1 hnu.1

end Body.Division
end
end PoissonPolygons
