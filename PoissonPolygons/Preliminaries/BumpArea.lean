module
public import PoissonPolygons.Preliminaries.BumpTurn
open MeasureTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body.Bump
@[expose] public section
open Pardon.Frame

theorem area_gain (K : Body) {s : Finset Plane} {x y z : Plane}
    (hx : x ∈ s) (hy : y ∈ s) (hs : (insert z (s : Set Plane)) ⊆ K.carrier)
    (hd : 0 < side x y z) (h : ∀ w ∈ s, w ≠ x → w ≠ y → side x y w < 0) :
    K.missed (insert z s) + side x y z / 8 ≤ K.missed s := by
  let C := convexHull ℝ (insert z (s : Set Plane))
  let S := C ∩ {w | 0 < side x y w}
  have hc : Convex ℝ C := convex_convexHull _ _
  have sub : C ⊆ K.carrier := convexHull_min hs K.convex
  have hf : volume S ≠ ∞ := measure_ne_top_of_subset (inter_subset_left.trans sub) K.compact.measure_ne_top
  have hz : z ∈ S := ⟨subset_convexHull ℝ _ (Or.inl rfl),hd⟩
  let m (w : Plane) := (1/2:ℝ) • w + (1/2:ℝ) • z
  have hm (w : Plane) (hw : w ∈ s) (he : side x y w = 0) : m w ∈ S := by
    refine ⟨hc (subset_convexHull ℝ _ (Or.inr hw)) hz.1 (by norm_num) (by norm_num) (by norm_num),?_⟩
    change 0 < side x y (m w)
    unfold m
    rw [side_aff x y w z (show (1/2:ℝ)+1/2=1 by norm_num),he]
    linarith
  have ht := Pardon.triangle_le (hc.inter (side_convex x y)) hf
    (hm x hx (side_self x y)) (hm y hy (side_end x y)) hz
  have ha : side x y z / 8 ≤ volume.real S := by
    have H := (le_abs_self _).trans ht
    change _ ≤ 2 * volume.real S at H
    simp [m,side,cross] at H ⊢
    linarith
  have old : convexHull ℝ (s : Set Plane) ⊆ {w | side x y w ≤ 0} := by
    apply convexHull_min
    · intro w hw
      change side x y w ≤ 0
      by_cases he : w = x
      · rw [he,side_self]
      by_cases he' : w = y
      · rw [he',side_end]
      exact (h w hw he he').le
    intro u hu v hv a b ha hb he
    change side x y _ ≤ 0
    rw [side_aff _ _ _ _ he]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu) (mul_nonpos_of_nonneg_of_nonpos hb hv)
  have incl : (K.carrier \ C) ∪ S ⊆ K.carrier \ convexHull ℝ (s : Set Plane) := by
    rintro w (hw|hw)
    · exact ⟨hw.1,fun e => hw.2 (convexHull_mono (subset_insert _ _) e)⟩
    exact ⟨sub hw.1,fun e => (show 0 < side x y w from hw.2).not_ge (old e)⟩
  have H := measureReal_mono (μ:=volume) incl (measure_ne_top_of_subset diff_subset K.compact.measure_ne_top)
  have mc : MeasurableSet C := (s.finite_toSet.insert z).isClosed_convexHull.measurableSet
  rw [measureReal_union' (disjoint_left.mpr fun _ hw hw' => hw.2 hw'.1)
    (K.compact.measurableSet.diff mc) (measure_ne_top_of_subset diff_subset K.compact.measure_ne_top) hf] at H
  unfold missed
  rw [Finset.coe_insert]
  exact (add_le_add le_rfl ha).trans H
end
end PoissonPolygons.Body.Bump
