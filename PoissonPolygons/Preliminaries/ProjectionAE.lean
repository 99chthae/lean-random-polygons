module
public import PoissonPolygons.Preliminaries.CountFamily
public import PoissonPolygons.Preliminaries.Pointwise

open MeasureTheory Set Real Filter
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable {K : Body} {P : Measure K.States} [IsProbabilityMeasure P] {θ : Angle}

theorem proj_avoid_ae (P : Measure K.States) [IsProbabilityMeasure P] (θ : Angle) :
    ∀ᵐ x ∂volume.restrict K.carrier, ∀ᵐ s ∂P, ∀ y ∈ s.val.pts, proj θ x ≠ proj θ y := by
  haveI : IsFiniteMeasure (volume.restrict K.carrier) := ⟨by
    rw [Measure.restrict_apply_univ]; exact K.compact.measure_lt_top⟩
  have hm : MeasurableSet {p : Plane × K.States | ∀ y ∈ p.2.val.pts, proj θ p.1 ≠ proj θ y} := by
    refine forall_points_meas (K := K) (g := Prod.snd)
      (R := fun p y => proj θ p.1 ≠ proj θ y) measurable_snd ?_
    exact (measurableSet_eq_fun
      ((proj θ).continuous.measurable.comp measurable_fst.fst)
      ((proj θ).continuous.measurable.comp measurable_snd)).compl
  apply (Measure.ae_ae_comm hm).mpr
  filter_upwards with s
  apply (eventually_all_finset s.val.pts).mpr
  intro y _
  exact ae_restrict_of_ae (ae_iff.mpr (by simpa using level_null θ (proj θ y)))

theorem proj_inj_insert {s : K.States} {x : Plane} (hx : x ∈ K.carrier)
    (hi : InjOn (proj θ) (s.val.pts : Set Plane))
    (hf : ∀ y ∈ s.val.pts, proj θ x ≠ proj θ y) :
    InjOn (proj θ) ((K.insertAt x s).val.pts : Set Plane) := by
  rw [K.insertAt_pts x hx,Finset.coe_insert,injOn_insert (s := (s.val.pts : Set Plane)) (fun h => hf x h rfl)]
  refine ⟨hi,?_⟩
  rintro ⟨y,hy,he⟩
  exact hf y hy he.symm

theorem proj_first_ae (hi : ∀ᵐ s ∂P, InjOn (proj θ) (s.val.pts : Set Plane)) :
    ∀ᵐ x ∂volume.restrict K.carrier, ∀ᵐ s ∂P,
      InjOn (proj θ) ((K.insertAt x s).val.pts : Set Plane) := by
  filter_upwards [proj_avoid_ae P θ,ae_restrict_mem K.compact.measurableSet] with x hf hx
  filter_upwards [hi,hf] with s hs h
  exact proj_inj_insert hx hs h

theorem proj_second_ae (hi : ∀ᵐ s ∂P, InjOn (proj θ) (s.val.pts : Set Plane)) :
    ∀ᵐ p ∂(volume.restrict K.carrier).prod (volume.restrict K.carrier), ∀ᵐ s ∂P,
      InjOn (proj θ) ((K.insertAt p.1 (K.insertAt p.2 s)).val.pts : Set Plane) := by
  let μ := volume.restrict K.carrier
  haveI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact K.compact.measure_lt_top⟩
  have hh : ∀ᵐ p ∂μ.prod μ, proj θ p.1 ≠ proj θ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun ((proj θ).continuous.measurable.comp measurable_fst)
        ((proj θ).continuous.measurable.comp measurable_snd)).compl).mpr
    filter_upwards with x
    exact ae_restrict_of_ae (ae_iff.mpr (by simpa [eq_comm] using level_null θ (proj θ x)))
  have ht := ae_restrict_mem (μ := volume) K.compact.measurableSet
  filter_upwards [hh,Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae ht,
    Measure.quasiMeasurePreserving_fst.ae (proj_avoid_ae P θ),
    Measure.quasiMeasurePreserving_snd.ae (proj_first_ae hi)] with p h hx hy hf hg
  filter_upwards [hf,hg] with s hs ht
  apply proj_inj_insert hx ht
  rw [K.insertAt_pts p.2 hy]
  intro y hmem
  rcases Finset.mem_insert.mp hmem with rfl|hmem
  · exact h
  exact hs y hmem

end
end PoissonPolygons.Body
