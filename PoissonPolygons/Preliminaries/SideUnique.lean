module
public import PoissonPolygons.Preliminaries.SideSegment

open Real Set MeasureTheory
noncomputable section
namespace PoissonPolygons
@[expose] public section

def exposedFace (S : Set Plane) (θ : Angle) := {x ∈ S | proj θ x = support S θ}

/-- Two shared points determine the supporting line. Opposite orientations
would force the entire polygon onto that line. -/
theorem normal_unique {S : Set Plane} (hc : IsCompact S) (hf : (interior S).Nonempty)
    {θ φ : Angle} (h : (exposedFace S θ ∩ exposedFace S φ).Nontrivial) : θ = φ := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  have he := hx.1.2.trans hy.1.2.symm
  have hk := hx.2.2.trans hy.2.2.symm
  have ha : θ + (φ - θ) = φ := add_sub_cancel _ _
  rw [← ha,proj_add,proj_add,he,add_right_inj] at hk
  have hz : (φ - θ).sin = 0 := by
    by_contra hn
    exact hxy (proj_slope_inj he (mul_right_cancel₀ hn hk))
  rcases Angle.sin_eq_zero_iff.mp hz with h₀|hπ
  · exact (sub_eq_zero.mp h₀).symm
  exfalso
  have hneg (z : Plane) : proj φ z = -proj θ z := by
    rw [← ha,proj_add,hπ]
    simp
  have hsub : S ⊆ {z | proj θ z = support S θ} := by
    intro z hz
    have hu := le_support hc hz φ
    rw [← hx.2.2,hneg,hneg,hx.1.2] at hu
    exact le_antisymm (le_support hc hz θ) (neg_le_neg_iff.mp hu)
  exact (isOpen_interior.measure_pos volume hf).ne'
    (measure_mono_null (interior_subset.trans hsub) (level_null θ _))

theorem exposedFace_injOn {s : Finset Plane}
    (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
    InjOn (exposedFace (convexHull ℝ (s : Set Plane))) {θ | SideNormal s θ} := by
  intro θ hθ φ _ he
  apply normal_unique s.finite_toSet.isCompact_convexHull hf
  rw [← he,inter_self]
  exact (sideNormal_iff_face s θ).mp hθ

/-- Count actual nondegenerate supporting segments with normals in I. -/
theorem ncard_sides {s : Finset Plane}
    (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty) (I : Set Angle) :
    {F : Set Plane | ∃ θ ∈ I, F = exposedFace (convexHull ℝ (s : Set Plane)) θ ∧
      ∃ x y, x ≠ y ∧ F = segment ℝ x y}.ncard =
      {θ | SideNormal s θ ∧ θ ∈ I}.ncard := by
  suffices eq : {F : Set Plane | ∃ θ ∈ I, F = exposedFace (convexHull ℝ (s : Set Plane)) θ ∧
      ∃ x y, x ≠ y ∧ F = segment ℝ x y} =
      exposedFace (convexHull ℝ (s : Set Plane)) '' {θ | SideNormal s θ ∧ θ ∈ I} by
    rw [eq]
    exact ((exposedFace_injOn hf).mono (fun _ h => h.1)).ncard_image
  ext F
  constructor
  · rintro ⟨θ,hθ,rfl,h⟩
    exact ⟨θ,⟨(sideNormal_iff_segment s θ).mpr h,hθ⟩,rfl⟩
  · rintro ⟨θ,⟨h,hθ⟩,rfl⟩
    exact ⟨θ,hθ,rfl,(sideNormal_iff_segment s θ).mp h⟩

end
end PoissonPolygons
