module
public import PoissonPolygons.Preliminaries.Efron
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem sample_count {n : ℕ} (x : Fin (n+1) → Plane)
    (hx : ∀ i, x i ∈ K.carrier ∧ x i ∉ (K.splitPoint i x).2.val.pts) :
    K.vertices (K.sample (n+1) x) =
      ∑ i, K.uncovered.indicator (fun _ => (1:ℝ)) (K.splitPoint i x) := by
  let s := (K.sample (n+1) x).val.pts
  have he : (s : Set Plane) = range x := K.sample_pts x fun i => (hx i).1
  have ht (i) : ((K.splitPoint i x).2.val.pts : Set Plane) =
      range (fun j => x (i.succAbove j)) := K.sample_pts _ (fun j => (hx _).1)
  have hi : Function.Injective x := by
    intro i j h
    by_contra hij
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    apply (hx i).2
    exact show x i ∈ ((K.splitPoint i x).2.val.pts : Set Plane) from
      (ht i).symm ▸ (show x i ∈ range (fun a => x (i.succAbove a)) from ⟨k,by simp only [hk,h]⟩)
  let U := (convexHull ℝ (s : Set Plane)).extremePoints ℝ
  have hr : x '' (x ⁻¹' U) = U := image_preimage_eq_of_subset
    (by rw [← he]; exact extremePoints_convexHull_subset)
  have hm (i) : x i ∈ U ↔ K.splitPoint i x ∈ K.uncovered := by
    have hh : ((K.splitPoint i x).2.val.pts : Set Plane) = ↑(s.erase (x i)) := by
      rw [ht,Finset.coe_erase,he]
      ext y
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨mem_range_self _,hi.ne (Fin.succAbove_ne _ _)⟩
      · rintro ⟨⟨j,rfl⟩,hne⟩
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i by
          intro h; exact hne (congrArg x h))
        exact ⟨k,rfl⟩
    change x i ∈ U ↔ x i ∉ convexHull ℝ ((K.splitPoint i x).2.val.pts : Set Plane)
    rw [hh]
    refine ⟨extreme_not_mem_erase,fun h => ?_⟩
    obtain ⟨θ,hθ⟩ := exists_visible h
    exact extreme_of_visible (show x i ∈ (s:Set Plane) from he.symm ▸ mem_range_self i) hθ
  change (U.ncard:ℝ) = _
  have hn := hi.injOn.ncard_image (s := x ⁻¹' U)
  rw [hr] at hn
  rw [hn,show x ⁻¹' U = ↑(Finset.univ.filter fun i => K.splitPoint i x ∈ K.uncovered) by
    ext i; simp [hm],Set.ncard_coe_finset]
  simp [Set.indicator,Finset.sum_boole]
end
end PoissonPolygons.Body
