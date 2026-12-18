module
public import PoissonPolygons.Preliminaries.Depth
public import PoissonPolygons.Preliminaries.Chord
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Tactic.LinearCombination

/-! # Parallel chords of a convex body -/

open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Growth
@[expose] public section
open Body

def side (a : Angle) := proj (a + ((π/2 : ℝ) : Angle))

theorem side_distance {a : Angle} {x y : Plane} (h : proj a x = proj a y) :
    dist x y = |side a x - side a y| := by
  rw [dist_eq_norm,← map_sub]
  have hz : proj a (x-y) = 0 := by rw [map_sub,h,sub_self]
  generalize x - y = z at *
  have he : ‖z‖^2 = (proj a z)^2 + (side a z)^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
    simp [side,proj_eq,EuclideanSpace.inner_eq_star_dotProduct,normal,dotProduct,
      Fin.sum_univ_two,Angle.sin_add,Angle.cos_add]
    linear_combination -(z 0 ^ 2 + z 1 ^ 2) * Angle.cos_sq_add_sin_sq a
  rw [hz,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  rw [← sqrt_sq (norm_nonneg z),he,sqrt_sq_eq_abs]

def slice (K : Body) (a : Angle) (u : ℝ) := {x ∈ K.carrier | proj a x = u}

theorem slice_compact (K : Body) (a : Angle) (u : ℝ) : IsCompact (slice K a u) :=
  K.compact.inter_right (isClosed_eq (proj a).continuous continuous_const)

theorem slice_convex (K : Body) (a : Angle) (u : ℝ) : Convex ℝ (slice K a u) :=
  K.convex.inter ((convex_singleton u).linear_preimage (proj a).toLinearMap)

theorem between {K : Body} {a : Angle} {x y p : Plane}
    (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (hx' : proj a x = proj a p) (hy' : proj a y = proj a p)
    (hl : side a x ≤ side a p) (hu : side a p ≤ side a y) : p ∈ K.carrier := by
  obtain ⟨z,hz,he⟩ := (slice_convex K a (proj a p)).isPreconnected.intermediate_value
    (show x ∈ slice K a (proj a p) from ⟨hx,hx'⟩)
    (show y ∈ slice K a (proj a p) from ⟨hy,hy'⟩)
    (side a).continuous.continuousOn (show side a p ∈ Icc _ _ from ⟨hl,hu⟩)
  have heq : z = p := dist_eq_zero.mp (by rw [side_distance hz.2,he,sub_self,abs_zero])
  exact heq ▸ hz.1

theorem ends {K : Body} {a : Angle} {u : ℝ} (hu : u ∈ proj a '' K.carrier) :
    ∃ x ∈ slice K a u, ∃ y ∈ slice K a u,
      side a y - side a x = Metric.diam (slice K a u) ∧
      ∀ p ∈ slice K a u, side a x ≤ side a p ∧ side a p ≤ side a y := by
  have hn : (slice K a u).Nonempty := by
    obtain ⟨x,hx,he⟩ := hu
    exact ⟨x,hx,he⟩
  have hc := slice_compact K a u
  obtain ⟨x,hx,hl⟩ := hc.exists_isMinOn hn (side a).continuous.continuousOn
  obtain ⟨y,hy,hr⟩ := hc.exists_isMaxOn hn (side a).continuous.continuousOn
  refine ⟨x,hx,y,hy,le_antisymm ?_ ?_,fun _ hp => ⟨hl hp,hr hp⟩⟩
  · have hd := Metric.dist_le_diam_of_mem hc.isBounded hy hx
    rw [side_distance (hy.2.trans hx.2.symm),abs_of_nonneg (sub_nonneg.mpr (hl hy))] at hd
    exact hd
  refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr (hl hy)) ?_
  intro p hp q hq
  rw [side_distance (hp.2.trans hq.2.symm),abs_le]
  rw [neg_sub]
  exact ⟨sub_le_sub (hl hp) (hr hq),sub_le_sub (hr hp) (hl hq)⟩

theorem slice_interior {K : Body} {a : Angle} {u : ℝ} (hu : u ∈ proj a '' K.carrier)
    (h₀ : 0 < tailArea a K u) (hV : tailArea a K u < K.V) :
    ∃ z ∈ interior K.carrier, proj a z = u := by
  let r : Icc 0 K.V := ⟨tailArea a K u,h₀.le,hV.le⟩
  obtain ⟨z,hz,he⟩ := K.chord_meets_interior a r h₀ hV
  exact ⟨z,hz,he.trans ((tail_strict a K).injOn (K.level_spec a r).1 hu (K.level_spec a r).2)⟩

theorem slice_pos {K : Body} {a : Angle} {u : ℝ} (hu : u ∈ proj a '' K.carrier)
    (h₀ : 0 < tailArea a K u) (hV : tailArea a K u < K.V) :
    0 < Metric.diam (slice K a u) := by
  obtain ⟨z,hz,hz'⟩ := slice_interior hu h₀ hV
  have hker : LinearMap.ker (proj a).toLinearMap ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Plane])
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv0 : proj a v = 0 := hv
  have hcont : Continuous (fun t : ℝ => z + t • v) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
    simpa using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨t,ht,ht'⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.mp hz)).and
    self_mem_nhdsWithin).exists
  have hne : z ≠ z + t • v := by
    exact fun h => smul_ne_zero (show 0 < t from ht').ne' hv' (add_left_cancel
      ((add_zero z).trans h).symm)
  exact lt_of_lt_of_le (dist_pos.mpr hne)
    (Metric.dist_le_diam_of_mem (slice_compact K a u).isBounded
      ⟨interior_subset hz,hz'⟩ ⟨ht,by simp [hz', hv0]⟩)

end
end PoissonPolygons.Pardon.Growth
