module
public import PoissonPolygons.Preliminaries.Endpoint
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace PoissonPolygons.Body.Division
@[expose] public section
open Polygon
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)

/-- Joint event with the exterior condition included. -/
def sector (i : Fin d.m) : Set (Polygon × Plane) :=
  Subtype.val '' (initial ⁻¹' d.I i)

theorem sector_meas (i : Fin d.m) : MeasurableSet (d.sector i) :=
  exterior_open.measurableSet.subtype_image (initial_cont.measurable (d.I_meas i))

theorem mem_sector (i : Fin d.m) (Q : Polygon) (z : Plane) :
    (Q,z) ∈ d.sector i ↔ ∃ h : z ∉ Q.carrier, initial ⟨(Q,z),h⟩ ∈ d.I i := by
  constructor
  · rintro ⟨⟨p,hp⟩,hi,he⟩
    change p = (Q,z) at he
    subst p
    exact ⟨hp,hi⟩
  · rintro ⟨h,hh⟩
    exact ⟨⟨(Q,z),h⟩,hh,rfl⟩

def piece (i : Fin d.m) (Q : Polygon) := Prod.mk Q ⁻¹' d.sector i

def area (i : Fin d.m) (Q : Polygon) := (volume.restrict K.carrier).real (d.piece i Q)

theorem area_meas (i : Fin d.m) : Measurable (d.area i) :=
  (measurable_measure_prodMk_left (ν := volume.restrict K.carrier) (d.sector_meas i)).ennreal_toReal

theorem piece_meas (i : Fin d.m) (Q : Polygon) : MeasurableSet (d.piece i Q) :=
  (measurable_const.prodMk measurable_id) (d.sector_meas i)

theorem area_sum (Q : Polygon) : ∑ i, d.area i Q = volume.real (K.carrier \ Q.carrier) := by
  let μ := volume.restrict K.carrier
  haveI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact K.compact.measure_lt_top⟩
  have hd : Pairwise (Function.onFun Disjoint (fun i => d.piece i Q)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨hz,hi'⟩ := (d.mem_sector i Q z).mp hi
    obtain ⟨_,hj'⟩ := (d.mem_sector j Q z).mp hj
    exact hij ((d.partition (initial ⟨(Q,z),hz⟩)).unique hi' hj')
  have he : (⋃ i, d.piece i Q) = Q.carrierᶜ := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ((d.mem_sector i Q z).mp hi).choose
    · intro hz
      obtain ⟨i,hi,_⟩ := d.partition (initial ⟨(Q,z),hz⟩)
      exact ⟨i,(d.mem_sector i Q z).mpr ⟨hz,hi⟩⟩
  change ∑ i, μ.real (d.piece i Q) = _
  rw [← measureReal_iUnion_fintype hd (fun i => d.piece_meas i Q), he, measureReal_def,
      show μ Q.carrierᶜ = volume (Q.carrierᶜ ∩ K.carrier) from
        Measure.restrict_apply (show MeasurableSet Q.carrierᶜ from Q.val.isCompact.measurableSet.compl), inter_comm]
  rfl

theorem piece_witness (i : Fin d.m) (Q : Polygon) {z : Plane} (hz : z ∈ d.piece i Q) :
    ∃ θ ∈ d.J i, Q.h θ < proj θ z := by
  obtain ⟨ho,t,⟨hl,hr⟩,he⟩ := (d.mem_sector i Q z).mp hz
  obtain ⟨a,b,h,ha⟩ := initial_spec ⟨(Q,z),ho⟩
  change (t : Angle) = initial ⟨(Q,z),ho⟩ at he
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min (sub_pos.mpr h.lt) (sub_pos.mpr hr))
  refine ⟨((t+v : ℝ) : Angle), d.I_subset_J i ⟨t+v,⟨by linarith,
    by linarith [hv'.trans_le (min_le_right _ _)]⟩,rfl⟩,?_⟩
  rw [← visible_iff,Angle.coe_add,he,ha,← Angle.coe_add]
  exact h.inside (by linarith) (by linarith [hv'.trans_le (min_le_left _ _)])

theorem piece_mono (i : Fin d.m) (Q T : Polygon) (he : EqOn Q.h T.h (d.J i)) :
    d.piece i Q ⊆ d.piece i T := by
  intro z hz
  obtain ⟨θ,hm,hw⟩ := d.piece_witness i Q hz
  rw [he hm] at hw
  have ht := T.outside z θ hw
  obtain ⟨ho,t,⟨hl,hr⟩,eq⟩ := (d.mem_sector i Q z).mp hz
  obtain ⟨a,b,h,ha⟩ := initial_spec ⟨(Q,z),ho⟩
  change (t : Angle) = initial ⟨(Q,z),ho⟩ at eq
  obtain ⟨c,e,g,hc⟩ := initial_spec ⟨(T,z),ht⟩
  refine (d.mem_sector i T z).mpr ⟨ht,t,⟨hl,hr⟩,?_⟩
  rw [hc]
  apply g.initial_eq
  · change ¬ Visible T.gen z t
    rw [visible_iff,← he (d.I_subset_J i ⟨t,⟨hl,hr⟩,rfl⟩),← visible_iff]
    change ¬ Visible Q.gen z (t : Angle)
    rw [eq,ha]
    exact h.left_not
  · filter_upwards [VisibleArc.small_pos (sub_pos.mpr h.lt),
      VisibleArc.small_pos (sub_pos.mpr hr)] with u hu hu'
    rw [visible_iff,← he (d.I_subset_J i ⟨t+u,⟨by linarith [hu.1],by linarith [hu'.2]⟩,
      Angle.coe_add t u⟩),← visible_iff, eq,ha,← Angle.coe_add]
    exact h.inside (by linarith [hu.1]) (by linarith [hu.2])

theorem initial_null (Q : Polygon) (θ : Angle) :
    volume {z : Plane | ∃ h : z ∉ Q.carrier, initial ⟨(Q,z),h⟩ = θ} = 0 := by
  refine measure_mono_null ?_ (level_null θ (Q.h θ))
  rintro z ⟨h,rfl⟩
  exact initial_line ⟨(Q,z),h⟩

theorem area_congr (i : Fin d.m) (Q T : Polygon) (he : EqOn Q.h T.h (d.J i)) :
    d.area i Q = d.area i T := by
  unfold area
  rw [Subset.antisymm (d.piece_mono i Q T he) (d.piece_mono i T Q he.symm)]
end
end PoissonPolygons.Body.Division
