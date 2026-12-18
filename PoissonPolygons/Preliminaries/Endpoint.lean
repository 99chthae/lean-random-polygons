module
public import PoissonPolygons.Preliminaries.Polygon
public import PoissonPolygons.Preliminaries.Visible
public import PoissonPolygons.Preliminaries.Angular
public import Mathlib.MeasureTheory.Integral.Prod

open Real Set Filter Topology MeasureTheory
noncomputable section
namespace PoissonPolygons.Polygon
@[expose] public section

def exterior : Set (Polygon × Plane) := {p | p.2 ∉ p.1.carrier}

theorem exterior_open : IsOpen exterior := by
  rw [show exterior = ⋃ θ : Angle, {p : Polygon × Plane | p.1.h θ < proj θ p.2} by
    ext p
    simp only [exterior, mem_setOf_eq, mem_iUnion]
    refine ⟨fun hp => ?_,fun ⟨θ,hθ⟩ => p.1.outside _ _ hθ⟩
    rw [← p.1.hull] at hp
    obtain ⟨θ,hθ⟩ := exists_visible hp
    exact ⟨θ,(p.1.visible_iff _ _).mp hθ⟩]
  exact isOpen_iUnion fun θ => isOpen_lt ((h_cont_shape θ).comp continuous_fst)
    ((proj θ).continuous.comp continuous_snd)

def arcs (p : exterior) := ∃ a b, VisibleArc p.val.1.gen p.val.2 a b

theorem ex (p : exterior) : arcs p := by
  apply exists_visibleArc
  · rw [p.val.1.hull]; exact p.val.1.full
  · rw [p.val.1.hull]; exact p.property

def initial (p : exterior) : Angle := ((ex p).choose : Angle)

theorem initial_spec (p : exterior) :
    ∃ a b, VisibleArc p.val.1.gen p.val.2 a b ∧ initial p = (a : Angle) :=
  ⟨(ex p).choose,(ex p).choose_spec.choose,(ex p).choose_spec.choose_spec,rfl⟩

theorem initial_line (p : exterior) : proj (initial p) p.val.2 = p.val.1.h (initial p) := by
  obtain ⟨a,b,h,he⟩ := initial_spec p
  rw [he]
  refine le_antisymm (not_lt.mp fun hv => h.left_not ((p.val.1.visible_iff _ _).mpr hv)) ?_
  rw [h_max]
  exact Finset.sup'_le _ _ h.left_weak

theorem bracket (p : exterior) {u v : ℝ} (hu : proj u p.val.2 ≤ p.val.1.h u)
    (hv : p.val.1.h v < proj v p.val.2) (huv : u < v) :
    ∃ t ∈ Ico u v, (t : Angle) = initial p := by
  obtain ⟨a,b,h,he⟩ := initial_spec p
  obtain ⟨w,⟨hw,hw'⟩,eq⟩ := (h.arc _).mp ((p.val.1.visible_iff _ _).mpr hv)
  have hl : w-v+u ≤ a := by
    by_contra! hgt
    have hh := h.inside hgt (show w-v+u < b by linarith)
    rw [Angle.coe_add, Angle.coe_sub,eq,sub_self,zero_add] at hh
    exact hu.not_gt ((p.val.1.visible_iff _ _).mp hh)
  refine ⟨a-w+v,⟨by linarith,by linarith⟩,?_⟩
  rw [Angle.coe_add,Angle.coe_sub,eq,sub_add_cancel,he]

theorem initial_cont : Continuous (initial) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨a,b,h,he⟩ := initial_spec p
  apply tendsto_def.mpr
  intro U hU
  rw [he] at hU
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Angle.continuous_coe.continuousAt.preimage_mem_nhds hU)
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hl (sub_lt_self a pi_pos))
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hr h.lt)
  obtain ⟨x,hx,hx'⟩ := h.before (lt_of_le_of_lt (le_max_right _ _) hu) hu'
  have hn : proj u p.val.2 < p.val.1.h u := by
    rw [h_max]
    exact hx'.trans_le (Finset.le_sup' _ hx)
  have hp := (p.val.1.visible_iff _ _).mp (h.inside hv (lt_of_lt_of_le hv' (min_le_right _ _)))
  have hc (θ : Angle) : Continuous (fun q : exterior => q.val.1.h θ) :=
    (h_cont_shape θ).comp continuous_subtype_val.fst
  have hd (θ : Angle) : Continuous (fun q : exterior => proj θ q.val.2) :=
    (proj θ).continuous.comp continuous_subtype_val.snd
  filter_upwards [((hd u).continuousAt.eventually_lt (hc u).continuousAt hn),
    ((hc v).continuousAt.eventually_lt (hd v).continuousAt hp)] with q hq hq'
  obtain ⟨t,⟨ht,ht'⟩,eq⟩ := bracket q hq.le hq' (hu'.trans hv)
  change initial q ∈ U
  rw [← eq]
  exact hs ⟨((le_max_left _ _).trans_lt hu).trans_le ht,
    ht'.trans (hv'.trans_le (min_le_left _ _))⟩

end
end PoissonPolygons.Polygon
