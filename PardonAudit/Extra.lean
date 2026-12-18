module
public import PardonAudit.ExtraDisk
public import PardonAudit.Intersection

/-! # The uniform depth comparison without (6.7)

This argument treats both directions in the same normalization. It proves
the manuscript's depth comparison, without asserting the distinct
standard-position estimate in the source. -/
open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Body

namespace Extra

variable {K : Body} {a b : Angle} {p : Plane}

theorem image_area (c : Plane) (S : Set Plane) :
    volume.real (AffineMap.homothety c (1/1050625 : ℝ) '' S) =
      (1/1050625 : ℝ)^2 * volume.real S := by
  rw [measureReal_def,Measure.addHaar_image_homothety,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),measureReal_def]
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane],abs_of_nonneg (sq_nonneg _)]

theorem disk_compare (hd : Metric.closedBall (0 : Plane) (1/16) ⊆ K.carrier)
    (ha : depth a K 0 ≤ 1) (hb : depth b K 0 ≤ 1) (hp : p ∈ K.carrier) :
    depth b K p ≤ (1050625:ℝ)^2 * (1 + depth a K p) := by
  have he := measureReal_mono (shrink hd ha hb hp) (cut_finite a K _)
  rw [image_area] at he
  have h : volume.real (cut a K (min 0 (proj a p))) ≤ 1 + depth a K p := by
    rcases min_choice (0 : ℝ) (proj a p) with h|h
    · rw [h]
      rw [depth,map_zero] at ha
      exact ha.trans (le_add_of_nonneg_right (depth_bounds a K p).1)
    rw [h]
    exact le_add_of_nonneg_left zero_le_one
  have hi : (1/1050625 : ℝ)^2 * depth b K p ≤ 1 + depth a K p := he.trans h
  linarith

theorem carries_exists (T : Transform) (hd : (lin T).det = 1) (a : ℝ) :
    ∃ c : Angle, Carries T (a : Angle) c := by
  obtain ⟨t,ht⟩ := Lift.ray T (a - π/2)
  have he := Lift.carries hd ht
  rw [show Lift.n (a-π/2) = (a : Angle) by rw [Lift.n,sub_add_cancel]] at he
  exact ⟨_,he⟩

/-- The area 1/2 intersection of the unit caps permits a common disk
of absolute radius in area-preserving affine coordinates. -/
theorem disk_exists (K : Body) (hv : 2 ≤ K.V) (a b : ℝ) (hc : Half K hv a b) :
    ∃ (T : Transform) (c d : Angle), (lin T).det = 1 ∧ Carries T a c ∧ Carries T b d ∧
      Metric.closedBall (0 : Plane) (1/16) ⊆ (imageBody T K).carrier ∧
      depth c (imageBody T K) 0 ≤ 1 ∧ depth d (imageBody T K) 0 ≤ 1 := by
  have hv' : 1 < K.V := by linarith
  let E := cap a K (one K hv) ∩ cap b K (one K hv)
  have he : volume.real E = 1/2 := hc
  have hcomp : IsCompact E :=
    (unit_cap_compact K hv' a).inter (unit_cap_compact K hv' b)
  have hconv : Convex ℝ E :=
    (unit_cap_convex K hv' a).inter (unit_cap_convex K hv' b)
  obtain ⟨T,hd,r,hr,hr',hdisk⟩ := normalize64 hcomp hconv (by rw [he]; norm_num)
  have hs : (1:ℝ)/16 ≤ r := by nlinarith
  obtain ⟨c,hc'⟩ := carries_exists T hd a
  obtain ⟨d,hd'⟩ := carries_exists T hd b
  have hV : 1 < (imageBody T K).V :=
    hv'.trans_eq (area_image (affine_preserving T hd) K.carrier).symm
  have hD : Metric.closedBall (0 : Plane) (1/16) ⊆ T '' E :=
    (Metric.closedBall_subset_closedBall hs).trans hdisk
  have h0 := hD (Metric.mem_closedBall_self (by norm_num))
  obtain ⟨p,hp,hp'⟩ := h0
  have h₁ := unit_cap_image K hv' hd hV hc' hp.1
  have h₂ := unit_cap_image K hv' hd hV hd' hp.2
  rw [hp',← sublevel_eq_cap] at h₁ h₂
  refine ⟨T,c,d,hd,hc',hd',?_,h₁.1,h₂.1⟩
  exact hD.trans (image_mono (fun _ hx => hx.1.2))

end Extra

/-- An unconditional proof of the exact conclusion of lemma21_depth.
The order and angular-span hypotheses are not needed in disk coordinates. -/
theorem lemma21_depth_direct : ∃ H₀ : ℝ, 0 < H₀ ∧ DepthComparison H₀ := by
  refine ⟨1050625^2,by positivity,?_⟩
  intro K hv a b _ _ hc p hp
  obtain ⟨T,c,d,hd,ha,hb,hD,h₁,h₂⟩ := Extra.disk_exists K hv a b hc
  have ht := affine_preserving T hd
  have hP : T p ∈ (imageBody T K).carrier := mem_image_of_mem T hp
  rw [← depth_image ht ha,← depth_image ht hb]
  exact ⟨Extra.disk_compare hD h₁ h₂ hP,Extra.disk_compare hD h₂ h₁ hP⟩

end
end PoissonPolygons.Pardon
