module
public import PardonAudit.GrowthArea

/-! # Passage to the closure at interior cuts and support faces -/

open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Growth
public section
open Body

theorem close_body {S : Set Plane} (hs : BoundedConvex S) (hv : 0 < volume.real S) :
    ∃ K : Body, K.carrier = closure S ∧ K.V = volume.real S ∧
      interior K.carrier = interior S ∧ ∀ (a : Angle) (p : Plane), areaAt S p a = depth a K p := by
  have hz := hs.2.addHaar_frontier (volume : Measure Plane)
  have he := closure_ae_eq_of_null_frontier hz
  have hi : (interior S).Nonempty := by
    by_contra! h'
    have h0 := measure_interior_of_null_frontier hz
    rw [h',measure_empty] at h0
    simp [measureReal_def,← h0] at hv
  let K : Body := ⟨closure S,hs.1.isCompact_closure,hs.2.closure,
    hi.mono (interior_mono subset_closure)⟩
  have hae : K.carrier =ᵐ[volume] S := he
  refine ⟨K,rfl,congrArg ENNReal.toReal (measure_congr hae),
    hs.2.interior_closure_eq_interior_of_nonempty_interior hi,?_⟩
  intro a p
  unfold areaAt depth tailArea cut
  simp only [measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hae] with z hz'
  exact propext (and_congr Iff.rfl (iff_of_eq hz'.symm))

theorem dense_slice {S : Set Plane} (hs : Convex ℝ S) {K : Body}
    (he : K.carrier = closure S) (hi : interior K.carrier = interior S)
    {a : Angle} {u : ℝ} (hu : u ∈ proj a '' K.carrier)
    (h₀ : 0 < tailArea a K u) (hV : tailArea a K u < K.V) :
    slice K a u ⊆ closure (S ∩ slice K a u) := by
  obtain ⟨z,hz,hz'⟩ := slice_interior hu h₀ hV
  rw [hi] at hz
  intro x hx
  have hxc : x ∈ closure S := he ▸ hx.1
  refine closure_mono (s := openSegment ℝ x z) ?_
    (segment_subset_closure_openSegment (left_mem_segment ℝ x z))
  rintro _ ⟨b,c,hb,hc,hbc,rfl⟩
  have hm := interior_subset (hs.combo_closure_interior_mem_interior hxc hz hb.le hc hbc)
  refine ⟨hm,he.symm ▸ subset_closure hm,?_⟩
  simp only [map_add,map_smul,smul_eq_mul,hx.2,hz',← add_mul,hbc,one_mul]

/-- At a zero-depth support face only the upper bound is asserted.
Interior cuts have the same diameter on the original set and its closure. -/
theorem coordinate {S : Set Plane} (hs : Convex ℝ S) {K : Body}
    (he : K.carrier = closure S) (hi : interior K.carrier = interior S)
    (ha : ∀ (a : Angle) (p : Plane), areaAt S p a = depth a K p)
    (hV : K.V = volume.real S) (a : Angle)
    {x : ℝ} (hx : exp (-volume.real S) < x) (hx' : x ≤ 1) :
    ∃ u ∈ proj a '' K.carrier, tailArea a K u = -log x ∧
      f S a x ≤ Metric.diam (slice K a u) ∧
      (x < 1 → f S a x = Metric.diam (slice K a u)) := by
  have hp := (exp_pos _).trans hx
  have h0 : 0 ≤ -log x := neg_nonneg.mpr (log_nonpos hp.le hx')
  have hv : -log x < K.V := by
    rw [hV]
    exact neg_lt.mp ((lt_log_iff_exp_lt hp).mpr hx)
  obtain ⟨u,⟨hu,hu'⟩,_⟩ := level_exists_unique a K (show -log x ∈ Icc 0 K.V from ⟨h0,hv.le⟩)
  have sub : S ⊆ K.carrier := by rw [he]; exact subset_closure
  have eq : f S a x = Metric.diam (S ∩ slice K a u) := by
    rw [f,chordLength,if_pos hx,one_div,log_inv]
    congr 1
    ext p
    simp only [mem_setOf_eq,ha,mem_inter_iff,slice]
    constructor
    · rintro ⟨hp',hd⟩
      exact ⟨hp',sub hp',(tail_strict a K).injOn (mem_image_of_mem _ (sub hp')) hu
        (hd.trans hu'.symm)⟩
    · rintro ⟨hp',_,hu''⟩
      exact ⟨hp',by rw [depth,hu'',hu']⟩
  refine ⟨u,hu,hu',?_,?_⟩
  · rw [eq]
    exact Metric.diam_mono inter_subset_right (slice_compact _ _ _).isBounded
  intro hlt
  have hpos : 0 < tailArea a K u := by rw [hu']; exact neg_pos.mpr (log_neg hp hlt)
  have hd := dense_slice hs he hi hu hpos (hu'.trans_lt hv)
  rw [eq]
  refine le_antisymm (Metric.diam_mono inter_subset_right (slice_compact _ _ _).isBounded) ?_
  rw [← Metric.diam_closure (S ∩ slice K a u)]
  exact Metric.diam_mono hd ((slice_compact _ _ _).isBounded.subset inter_subset_right).closure

end
end PoissonPolygons.Pardon.Growth
