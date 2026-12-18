module
public import PoissonPolygons.Preliminaries.FullHull
public import PoissonPolygons.Preliminaries.Degenerate
public import PoissonPolygons.Preliminaries.SideMeasure

open Set MeasureTheory
noncomputable section
namespace PoissonPolygons
@[expose] public section

theorem vertexCount_degenerate (s : Finset Plane)
    (h : ¬ (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
    vertexCount s = min s.card 2 := by
  by_cases hs : 2 ≤ s.card
  · rw [vertexCount_two s h hs, min_eq_right hs]
  rcases Nat.eq_zero_or_pos s.card with he|he
  · rw [Finset.card_eq_zero.mp he, vertexCount_empty]; simp
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  simp [vertexCount_singleton]

theorem missed_degenerate (K : Body) (s : Finset Plane)
    (h : ¬ (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
    K.missed s = K.V := by
  unfold Body.missed Body.V Measure.real
  rw [measure_diff_null (volume_hull_zero s h)]

namespace Body.Division
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)

theorem localCount_hull (i : Fin d.m) {s t : Finset Plane}
    (he : convexHull ℝ (s : Set Plane) = convexHull ℝ (t : Set Plane)) :
    d.localCount i s = d.localCount i t := by
  have hn : SideNormal s = SideNormal t := by
    funext θ
    exact propext (by rw [sideNormal_iff_face,sideNormal_iff_face,he])
  by_cases hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty
  · have ht := hf; rw [he] at ht
    simp [localCount,hf,ht,hn]
  · have ht := hf; rw [he] at ht
    simp [localCount,ht,vertexCount,he]

theorem localCount_meas (i : Fin d.m) :
    Measurable fun s : Config => d.localCount i s.pts := by
  refine Config.on_full (k := fun s => ((min s.pts.card 2 : ℕ) : ℝ) / d.m)
    (d.measurable_localCount i) ?_ ?_ ?_
  · exact (measurable_of_countable (fun n : ℕ => ((min n 2 : ℕ) : ℝ) / d.m)).comp Config.card_meas
  · intro s
    exact d.localCount_hull i (Config.polygon s).hull.symm
  · intro s hs
    change ¬ (interior (convexHull ℝ (s.pts : Set Plane))).Nonempty at hs
    simp [localCount,hs,vertexCount_degenerate s.pts hs]

theorem localArea_meas (i : Fin d.m) :
    Measurable fun s : Config => d.localArea i s.pts := by
  refine Config.on_full (k := fun _ => K.V / d.m) (d.area_meas i) measurable_const ?_ ?_
  · intro s
    have hs : (interior (convexHull ℝ (s.val.pts : Set Plane))).Nonempty := s.property
    simp only [localArea,dif_pos hs]
    rfl
  · intro s hs
    change ¬ (interior (convexHull ℝ (s.pts : Set Plane))).Nonempty at hs
    simp [localArea,hs,missed_degenerate K s.pts hs]

theorem localArea_le_volume (i : Fin d.m) (s : Finset Plane) : d.localArea i s ≤ K.V :=
  (d.localArea_le i s).trans (measureReal_mono diff_subset K.compact.measure_ne_top)

end Body.Division
end
end PoissonPolygons
