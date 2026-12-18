module
public import PoissonPolygons.Preliminaries.BumpTurn
open MeasureTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body.Bump
@[expose] public section
open Pardon.Frame

variable {s : Finset Plane} {x y z : Plane}

theorem anchor {a b : Plane} (hx : x ∈ s) (hne : x ≠ z)
    (hz : side a b z = 0) (he : side a b x = 0)
    (hh : ∀ w ∈ s, w ≠ x → w ≠ z → 0 < side a b w) :
    x ∈ (convexHull ℝ (s : Set Plane)).extremePoints ℝ := by
  suffices hh' : x ∉ convexHull ℝ (s.erase x : Set Plane) by
    obtain ⟨θ,hθ⟩ := exists_visible hh'
    exact extreme_of_visible hx hθ
  · intro h
    have H := convexHull_min (s := (s.erase x : Set Plane))
      (t:=insert z {w | 0 < side a b w}) (by
        intro w hw
        obtain ⟨hw',hw''⟩ := Finset.mem_erase.mp hw
        by_cases e : w = z
        · exact Or.inl e
        exact Or.inr (hh w hw'' hw' e)) (side_insert _ _ _ hz) h
    exact (show 0 < side a b x from H.resolve_left hne).ne he.symm

theorem vertices_gain (hx : x ∈ s) (hy : y ∈ s) (hz : z ∉ s)
    (hd : 0 < side x y z)
    (h : ∀ w ∈ s, w ≠ x → w ≠ y →
      0 < side z x w ∧ 0 < side y z w ∧ side x y w < 0) :
    vertexCount s + 1 ≤ vertexCount (insert z s) := by
  let t := insert z s
  have xt : x ∈ t := Finset.mem_insert_of_mem hx
  have yt : y ∈ t := Finset.mem_insert_of_mem hy
  have zt : z ∈ t := Finset.mem_insert_self _ _
  have hxz : x ≠ z := fun e => hz (e ▸ hx)
  have hyz : y ≠ z := fun e => hz (e ▸ hy)
  have xext : x ∈ (convexHull ℝ (t : Set Plane)).extremePoints ℝ := by
    apply anchor xt hxz (side_self z x) (side_end z x)
    intro w hw hwx hwz
    by_cases hw' : w = y
    · rw [hw',side_cyclic];exact hd
    exact (h w ((Finset.mem_insert.mp hw).resolve_left hwz) hwx hw').1
  have yext : y ∈ (convexHull ℝ (t : Set Plane)).extremePoints ℝ := by
    apply anchor yt hyz (side_end y z) (side_self y z)
    intro w hw hwy hwz
    by_cases hw' : w = x
    · rw [hw',← side_cyclic];exact hd
    exact (h w ((Finset.mem_insert.mp hw).resolve_left hwz) hw' hwy).2.1
  have zext : z ∈ (convexHull ℝ (t : Set Plane)).extremePoints ℝ := by
    apply anchor zt hxz.symm (side_end z x) (side_self z x)
    intro w hw hwz hwx
    by_cases hw' : w = y
    · rw [hw',side_cyclic];exact hd
    exact (h w ((Finset.mem_insert.mp hw).resolve_left hwz) hwx hw').1
  have sub : insert z ((convexHull ℝ (s : Set Plane)).extremePoints ℝ) ⊆
      (convexHull ℝ (t : Set Plane)).extremePoints ℝ := by
    rintro w (rfl|hw)
    · exact zext
    by_cases ex : w = x
    · exact ex.symm ▸ xext
    by_cases ey : w = y
    · exact ey.symm ▸ yext
    have hw' : w ∈ s := extremePoints_convexHull_subset hw
    obtain ⟨θ,hθ⟩ := exists_visible (extreme_not_mem_erase hw)
    obtain ⟨h₁,h₂,h₃⟩ := h w hw' ex ey
    apply extreme_of_visible (θ:=θ) (Finset.mem_insert_of_mem hw')
    intro q hq
    obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
    rcases Finset.mem_insert.mp hq' with rfl|hs
    · exact bary_proj θ h₁ h₂ h₃ (hθ x (Finset.mem_erase.mpr ⟨Ne.symm ex,hx⟩))
        (hθ y (Finset.mem_erase.mpr ⟨Ne.symm ey,hy⟩))
    exact hθ q (Finset.mem_erase.mpr ⟨hne,hs⟩)
  have ht := ncard_le_ncard sub (t.finite_toSet.subset extremePoints_convexHull_subset)
  rw [ncard_insert_of_notMem (s:=(convexHull ℝ (s : Set Plane)).extremePoints ℝ) (fun hz' => hz (extremePoints_convexHull_subset hz'))
    (s.finite_toSet.subset extremePoints_convexHull_subset)] at ht
  exact ht
end
end PoissonPolygons.Body.Bump
