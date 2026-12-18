module
public import PoissonPolygons.Preliminaries.ShieldBalls
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body.Shield
@[expose] public section
open Pardon


theorem det_coords {T : Transform} (hd : (lin T).det = 1) (t : ℝ) (x y z : Plane) :
    Frame.cross (x-z) (y-z) =
      (proj t (T x) - proj t (T z)) * (proj (up t) (T y) - proj (up t) (T z)) -
      (proj t (T y) - proj t (T z)) * (proj (up t) (T x) - proj (up t) (T z)) := by
  change Lift.cross _ _ = _
  rw [← Lift.det_cross T hd,lin_sub,lin_sub]
  change cross2 _ _ = _
  rw [cross2_coords t,map_sub,map_sub,map_sub,map_sub]
  rfl

theorem patch_area {T : Transform} (hd : (lin T).det = 1) (t x y : ℝ) :
    volume.real (T ⁻¹' patch t x y) = size := by
  rw [← area_image (affine_preserving T hd),image_preimage_eq _ T.surjective]
  exact area_ball _

end
end PoissonPolygons.Body.Shield

namespace PoissonPolygons.Body
public section
open Pardon Pardon.Frame Shield

set_option maxHeartbeats 800000 in
/-- Two anchor patches and a third patch visible over the anchor segment.
The half-plane of any unit cap hitting the third patch cuts off a fixed
positive area inside the original unit cap. -/
theorem shield : ∃ c : ℝ, 0 < c ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (a : Angle),
    ∃ A B D : Set Plane, MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet D ∧
      A ⊆ K.unitCap hv a ∧ B ⊆ K.unitCap hv a ∧ D ⊆ K.unitCap hv a ∧
      Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
      c ≤ volume.real A ∧ c ≤ volume.real B ∧ c ≤ volume.real D ∧
      (∀ b : Angle, (D ∩ K.unitCap hv b).Nonempty →
        c ≤ volume.real (K.unitCap hv a ∩ K.unitCap hv b)) ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ D, c ≤ cross (y-x) (z-x) ∧
      ∀ w ∈ K.carrier \ K.unitCap hv a,
        0 < cross (x-z) (w-z) ∧ 0 < cross (w-z) (y-z) ∧ cross (y-x) (w-x) < 0 := by
  refine ⟨min size (1/200000),lt_min size_pos (by norm_num),?_⟩
  intro K hv a
  obtain ⟨T,t,hd,hc,hb⟩ := frame K hv a
  have hV := volume_large T (by rw [hd,abs_one]) K hv
  have he := cap_map K hv hd hV hc
  have meas (x y : ℝ) : MeasurableSet (T ⁻¹' patch t x y) :=
    T.continuous.measurable (show MeasurableSet (patch t x y) from Metric.isClosed_closedBall.measurableSet)
  have sub (x y : ℝ) (h : |x|+|y| ≤ 1/10) : T ⁻¹' patch t x y ⊆ K.unitCap hv a :=
    fun p hp => T.injective.mem_set_image.mp (hb (patch_small (t:=t) h hp))
  have vol (x y : ℝ) : min size (1/200000) ≤ volume.real (T ⁻¹' patch t x y) := by
    rw [patch_area hd]
    exact min_le_left _ _
  refine ⟨T ⁻¹' patch t (-1/16) 0,T ⁻¹' patch t (1/16) 0,T ⁻¹' patch t 0 (1/10000),
    meas (-1/16) 0,meas (1/16) 0,meas 0 (1/10000),
    sub (-1/16) 0 (by norm_num),sub (1/16) 0 (by norm_num),sub 0 (1/10000) (by norm_num),
    ?_,?_,?_,vol (-1/16) 0,vol (1/16) 0,vol 0 (1/10000),?_,?_⟩
  · rw [disjoint_left]
    intro p hp hq
    linarith only [abs_le.mp (coords (mem_preimage.mp hp)).1,abs_le.mp (coords (mem_preimage.mp hq)).1]
  · rw [disjoint_left]
    intro p hp hq
    linarith only [abs_le.mp (coords (mem_preimage.mp hp)).1,abs_le.mp (coords (mem_preimage.mp hq)).1]
  · rw [disjoint_left]
    intro p hp hq
    linarith only [abs_le.mp (coords (mem_preimage.mp hp)).1,abs_le.mp (coords (mem_preimage.mp hq)).1]
  · rintro b ⟨z,hz,hz'⟩
    have hm := cap_map K hv hd hV (carries_direction T b)
    rw [← area_image (affine_preserving T hd),image_inter T.injective,he,hm]
    rw [he] at hb
    exact (min_le_left _ _).trans (overlap _ hV hb (mem_preimage.mp hz) (hm ▸ mem_image_of_mem T hz'))
  intro x hx y hy z hz
  obtain ⟨hx₁,hx₂⟩ := coords (mem_preimage.mp hx)
  obtain ⟨hy₁,hy₂⟩ := coords (mem_preimage.mp hy)
  obtain ⟨hz₁,hz₂⟩ := coords (mem_preimage.mp hz)
  have h {u v : ℝ} := signs (u:=u) (v:=v) hx₁ hx₂ hy₁ hy₂ hz₁ hz₂
  constructor
  · rw [det_coords hd t]
    exact (min_le_right _ _).trans (h (u:=0) (v:=-1) (by norm_num) (by norm_num)).1
  intro w hw
  have hw' : T w ∈ (imageBody T K).carrier \ (imageBody T K).unitCap hV (up t) := by
    rw [← he]
    exact ⟨mem_image_of_mem T hw.1,fun h => hw.2 (T.injective.mem_set_image.mp h)⟩
  rw [he] at hb
  obtain ⟨hw₁,hw₂⟩ := cone _ hV hb hw'
  rw [det_coords hd t,det_coords hd t,det_coords hd t]
  exact (h hw₁ hw₂).2

end
end PoissonPolygons.Body
