module
public import PoissonPolygons.Preliminaries.LocalCount
public import PoissonPolygons.Preliminaries.Visible

open Real Set Filter Topology
noncomputable section
namespace PoissonPolygons
@[expose] public section

variable {s : Finset Plane} {x : Plane} {θ : Angle}

theorem vertex_arc (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty)
    (hx : x ∈ (convexHull ℝ (s : Set Plane)).extremePoints ℝ) :
    ∃ a b, VisibleArc (s.erase x) x a b := by
  have hm : x ∈ s := extremePoints_convexHull_subset hx
  apply exists_visibleArc_insert _ (extreme_not_mem_erase hx)
  rwa [← Finset.coe_insert,Finset.insert_erase hm]

/-- Every extreme point is the unique supporting point just after a side.
The other generators may be collinear, including the two remaining points
of a triangle. Full dimension is required only after reinserting x. -/
theorem vertex_has_turn (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty)
    (hx : x ∈ (convexHull ℝ (s : Set Plane)).extremePoints ℝ) :
    ∃ θ, SideNormal s θ ∧ RightTurn s θ x := by
  obtain ⟨a,b,h⟩ := vertex_arc hf hx
  have hm : x ∈ s := extremePoints_convexHull_subset hx
  have he : proj a x = support (s : Set Plane) a := by
    refine (support_eq_of_max hm ?_).symm
    intro y hy
    by_cases hxy : y = x
    · exact hxy ▸ le_rfl
    exact h.left_weak y (Finset.mem_erase.mpr ⟨hxy,hy⟩)
  obtain ⟨y,hy,hy'⟩ := h.left_tie
  obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
  refine ⟨a,⟨y,hy,x,hm,hne,hy'.trans he,he⟩,hm,he,?_⟩
  filter_upwards [VisibleArc.small_pos (sub_pos.mpr h.lt)] with t ht
  rw [← Angle.coe_add]
  exact h.inside (by linarith [ht.1]) (by linarith [ht.2])

theorem turn_injective (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty)
    {φ : Angle} (ha : SideNormal s θ) (hb : SideNormal s φ)
    (h : RightTurn s θ x) (h' : RightTurn s φ x) : θ = φ := by
  obtain ⟨a,b,harc⟩ := vertex_arc hf h.extreme
  exact (harc.initial_eq θ (h.not_visible ha) h.2.2).trans
    (harc.initial_eq φ (h'.not_visible hb) h'.2.2).symm

/-- Assign each side its vertex reached by positive angular rotation. -/
def turnVertex (s : Finset Plane) (θ : Angle) : Plane := by
  classical
  exact if h : SideNormal s θ then (side_turn_exists h).choose else 0

theorem turnVertex_spec (h : SideNormal s θ) : RightTurn s θ (turnVertex s θ) := by
  unfold turnVertex
  rw [dif_pos h]
  exact (side_turn_exists h).choose_spec

theorem turnVertex_injOn (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
    InjOn (turnVertex s) {θ | SideNormal s θ} := by
  intro a ha b hb he
  exact turn_injective hf ha hb (turnVertex_spec ha) (he.symm ▸ turnVertex_spec hb)

theorem turnVertex_image (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
    turnVertex s '' {θ | SideNormal s θ} = (convexHull ℝ (s : Set Plane)).extremePoints ℝ := by
  ext x
  constructor
  · rintro ⟨θ,hθ,rfl⟩
    exact (turnVertex_spec hθ).extreme
  · intro hx
    obtain ⟨θ,hθ,h⟩ := vertex_has_turn hf hx
    exact ⟨θ,hθ,(turnVertex_spec hθ).unique h⟩

theorem sideNormal_finite (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
    {θ | SideNormal s θ}.Finite :=
  Set.Finite.of_injOn (fun _ hθ => (turnVertex_spec hθ).1) (turnVertex_injOn hf) s.finite_toSet

/-- The number of maximal sides equals the number of vertices (L886). -/
theorem ncard_sideNormal (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
    {θ | SideNormal s θ}.ncard = vertexCount s := by
  rw [← (turnVertex_injOn hf).ncard_image,turnVertex_image hf,vertexCount]

namespace Body.Division
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)

/-- The angular count decomposition L881–888 with the convention L1026–1034. -/
theorem localCount_sum (s : Finset Plane) :
    ∑ i, d.localCount i s = (vertexCount s : ℝ) := by
  classical
  by_cases hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty
  · let U := fun i : Fin d.m => {θ | SideNormal s θ ∧ θ ∈ d.I i}
    have hs : ∀ i, (U i).Finite := fun _ => (sideNormal_finite hf).subset fun _ h => h.1
    have hu : (⋃ i, U i) = {θ | SideNormal s θ} := by
      ext θ
      simp only [U,mem_iUnion,mem_setOf_eq]
      exact ⟨fun ⟨_,h,_⟩ => h,fun h => (d.exists_index θ).imp fun i hi => ⟨h,hi⟩⟩
    have he : (⋃ i, U i).ncard = ∑ᶠ i, (U i).ncard := by
      apply Set.ncard_iUnion_of_finite hs
      intro i j hne
      exact disjoint_left.mpr fun _ hi hj =>
        hne (le_antisymm (d.index_le i j hi.2 hj.2) (d.index_le j i hj.2 hi.2))
    rw [hu,ncard_sideNormal hf,finsum_eq_sum_of_fintype] at he
    simp_rw [d.localCount_full _ hf]
    rw [he,Nat.cast_sum]
  · have hm : (d.m : ℝ) ≠ 0 := by exact_mod_cast d.positive.ne'
    simp [localCount,hf]; field_simp

theorem localCount_nonneg (i : Fin d.m) (s : Finset Plane) : 0 ≤ d.localCount i s := by
  unfold localCount
  split <;> positivity

theorem localCount_le (i : Fin d.m) (s : Finset Plane) :
    d.localCount i s ≤ (vertexCount s : ℝ) :=
  (Finset.single_le_sum (f := fun j => d.localCount j s)
    (fun j _ => d.localCount_nonneg j s) (Finset.mem_univ i)).trans_eq (d.localCount_sum s)

/-- L1021–1024. The rotation bijection gives a distinct supporting vertex
in J for every side counted in I. -/
theorem localCount_le_of_support (i : Fin d.m)
    (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty) (T : Finset Plane)
    (ht : ∀ θ ∈ d.J i, ∀ x ∈ s, proj θ x = support (s : Set Plane) θ → x ∈ T) :
    d.localCount i s ≤ (T.card : ℝ) := by
  have hi : InjOn (turnVertex s) {θ | SideNormal s θ ∧ θ ∈ d.I i} :=
    (turnVertex_injOn hf).mono fun _ h => h.1
  have hm : MapsTo (turnVertex s) {θ | SideNormal s θ ∧ θ ∈ d.I i} (T : Set Plane) := by
    intro θ hθ
    have hs := turnVertex_spec hθ.1
    exact ht θ (d.I_subset_J i hθ.2) _ hs.1 hs.2.1
  have h := Set.ncard_le_ncard (image_subset_iff.mpr hm) T.finite_toSet
  rw [hi.ncard_image] at h
  change _ ≤ (T : Set Plane).ncard at h
  rw [Set.ncard_coe_finset] at h
  rw [d.localCount_full i hf]
  exact_mod_cast h

end Body.Division
end
end PoissonPolygons
