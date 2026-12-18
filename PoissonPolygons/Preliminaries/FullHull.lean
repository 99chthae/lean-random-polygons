module
public import PoissonPolygons.Preliminaries.Configurations
public import PoissonPolygons.Preliminaries.LocalArea
public import PoissonPolygons.Preliminaries.SideBijection
open TopologicalSpace Set Metric MeasureTheory
noncomputable section
namespace PoissonPolygons
@[expose] public section

namespace Config
def full : Set Config := {s | (interior (convexHull ℝ (s.pts : Set Plane))).Nonempty}

set_option maxHeartbeats 1200000 in
theorem shape_mem : MeasurableSet {p : Shape × Plane | p.2 ∈ p.1} := by
  have hc : Continuous (fun p : Shape × Plane => infDist p.2 (p.1 : Set Plane)) :=
    (Metric.lipschitz_infDist (α := Plane)).continuous.comp (continuous_snd.prodMk continuous_fst)
  convert (isClosed_eq hc (continuous_const (y := 0))).measurableSet using 1
  ext p
  exact p.1.isCompact.isClosed.mem_iff_infDist_zero p.1.nonempty

theorem shape_vol : Measurable (fun Q : Shape => volume (Q : Set Plane)) :=
  measurable_measure_prodMk_left (ν := volume) shape_mem

theorem full_sub : full ⊆ inhabitedSet := fun _ h => nonempty_of_full h

theorem full_meas : MeasurableSet full := by
  have hm := measurableSet_lt (measurable_const (a := 0)) (shape_vol.comp hull_meas)
  convert inhabited_meas.subtype_image hm using 1
  ext s
  constructor
  · intro hs
    refine ⟨⟨s,full_sub hs⟩,?_,rfl⟩
    exact (isOpen_interior.measure_pos volume hs).trans_le (measure_mono interior_subset)
  · rintro ⟨⟨t,_⟩,ht,rfl⟩
    change 0 < volume (convexHull ℝ (t.pts : Set Plane)) at ht
    by_contra hn
    have hc := (convex_convexHull ℝ (t.pts : Set Plane)).addHaar_frontier volume
    rw [frontier,t.pts.finite_toSet.isClosed_convexHull.closure_eq,not_nonempty_iff_eq_empty.mp hn,
      diff_empty] at hc
    exact ht.ne' hc

def polygon (s : full) : Polygon :=
  ⟨hull ⟨s.val,full_sub s.property⟩,s.property,s.val.pts,rfl⟩

theorem polygon_meas : Measurable polygon := by
  have h : Measurable (fun s : full => (⟨s.val,full_sub s.property⟩ : inhabitedSet)) :=
    measurable_subtype_coe.subtype_mk
  exact (hull_meas.comp h).subtype_mk

theorem on_full {X : Type*} [MeasurableSpace X] {f : Config → X}
    {g : Polygon → X} {k : Config → X} (hg : Measurable g) (hk : Measurable k)
    (h : ∀ s : full, f s.val = g (polygon s)) (he : ∀ s ∉ full, f s = k s) :
    Measurable f := by
  apply measurable_of_restrict_of_restrict_compl full_meas
  · rw [show full.restrict f = g ∘ polygon from funext h]
    exact hg.comp polygon_meas
  · rw [show fullᶜ.restrict f = k ∘ Subtype.val from funext fun s => he s.val s.property]
    exact hk.comp measurable_subtype_coe

end Config

def asPolygon (s : Finset Plane) (hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
    Polygon := Config.polygon ⟨s,hf⟩

namespace Body
def missed (K : Body) (s : Finset Plane) := volume.real (K.carrier \ convexHull ℝ (s : Set Plane))

namespace Division
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)

def localArea (i : Fin d.m) (s : Finset Plane) : ℝ := by
  classical
  exact if hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty then
    d.area i (asPolygon s hf) else K.missed s / d.m

theorem localArea_sum (s : Finset Plane) :
    ∑ i, d.localArea i s = K.missed s := by
  classical
  by_cases hf : (interior (convexHull ℝ (s : Set Plane))).Nonempty
  · simp only [localArea,dif_pos hf]
    exact d.area_sum (asPolygon s hf)
  · have hm : (d.m : ℝ) ≠ 0 := by exact_mod_cast d.positive.ne'
    simp [localArea,hf]; field_simp

theorem localArea_nonneg (i : Fin d.m) (s : Finset Plane) : 0 ≤ d.localArea i s := by
  unfold localArea area missed
  split
  · exact measureReal_nonneg
  · exact div_nonneg measureReal_nonneg (by positivity)

theorem localArea_le (i : Fin d.m) (s : Finset Plane) :
    d.localArea i s ≤ K.missed s :=
  (Finset.single_le_sum (f := fun j => d.localArea j s)
    (fun j _ => d.localArea_nonneg j s) (Finset.mem_univ i)).trans_eq (d.localArea_sum s)

theorem localArea_congr (i : Fin d.m) {s t : Finset Plane}
    (hs : (interior (convexHull ℝ (s : Set Plane))).Nonempty)
    (ht : (interior (convexHull ℝ (t : Set Plane))).Nonempty)
    (he : EqOn (support (convexHull ℝ (s : Set Plane)))
      (support (convexHull ℝ (t : Set Plane))) (d.J i)) :
    d.localArea i s = d.localArea i t := by
  simp only [localArea,dif_pos hs,dif_pos ht]
  exact d.area_congr i _ _ he

end Division
end Body
end
end PoissonPolygons
