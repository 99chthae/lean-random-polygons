module
public import PoissonPolygons.Preliminaries.TupleTransfer
public import PoissonPolygons.Preliminaries.ProjectionAE
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open MeasureTheory Set Real Filter
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Config
variable {K : Body} {P : Measure K.States}

theorem IsUnitPoisson.proj_inj (hp : K.IsUnitPoisson P) (θ : Angle) :
    ∀ᵐ s ∂P, InjOn (proj θ) (s.val.pts : Set Plane) := by
  let μ := volume.restrict K.carrier
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have hh : ∀ᵐ p ∂μ.prod μ, proj θ p.1 ≠ proj θ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun ((proj θ).continuous.measurable.comp measurable_fst)
        ((proj θ).continuous.measurable.comp measurable_snd)).compl).mpr
    filter_upwards with x
    exact ae_restrict_of_ae (ae_iff.mpr (by simpa [eq_comm] using level_null θ (proj θ x)))
  have ht : ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => μ), proj θ (x 0) ≠ proj θ (x 1) :=
    (measurePreserving_finTwoArrow μ).quasiMeasurePreserving.ae hh
  filter_upwards [hp.transfer ht] with s hs
  intro x hx y hy he
  by_contra hn
  have hi : Function.Injective ![x,y] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hn,Ne.symm hn]
  exact hs ![x,y] (by intro i; fin_cases i; exact hx; exact hy) hi he

theorem pair_span_null (y z : Plane) :
    volume (affineSpan ℝ ({y,z} : Set Plane) : Set Plane) = 0 := by
  apply Measure.addHaar_affineSubspace
  intro h
  have hf := (collinear_pair ℝ y z).finrank_le_one
  rw [← direction_affineSpan,h,AffineSubspace.direction_top] at hf
  simp [Plane] at hf

def triple (x y z : Plane) : Config := addPoint x (addPoint y (addPoint z (∅ : Finset Plane)))

theorem mem_pair_span {x y z : Plane} (hne : y ≠ z) (hf : triple x y z ∉ Config.full) :
    x ∈ affineSpan ℝ ({y,z} : Set Plane) := by
  let S := convexHull ℝ ((triple x y z).pts : Set Plane)
  have hx : x ∈ S := subset_convexHull ℝ _ (by simp [triple,pts,addPoint])
  have hy : y ∈ S := subset_convexHull ℝ _ (by simp [triple,pts,addPoint])
  have hz : z ∈ S := subset_convexHull ℝ _ (by simp [triple,pts,addPoint])
  have ha : affineSpan ℝ S ≠ ⊤ :=
    mt (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr hf
  have hs : (affineSpan ℝ S : Set Plane).Nonempty := ⟨x,subset_affineSpan ℝ _ hx⟩
  have hd := mt (AffineSubspace.direction_eq_top_iff_of_nonempty hs).mp ha
  have hr := Submodule.finrank_lt hd
  rw [direction_affineSpan] at hr
  have hc : Collinear ℝ S := collinear_iff_finrank_le_one.mpr (by simp [Plane] at hr; exact Nat.le_of_lt_succ hr)
  exact hc.mem_affineSpan_of_mem_of_ne hy hz hx hne

theorem triple_full_ae (K : Body) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => volume.restrict K.carrier),
      x 1 ≠ x 2 → triple (x 0) (x 1) (x 2) ∈ Config.full := by
  let μ := volume.restrict K.carrier
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  let ν := Measure.pi (fun _ : Fin 2 => μ)
  let R (p : Plane × (Fin 2 → Plane)) :=
    p.2 0 ≠ p.2 1 → triple p.1 (p.2 0) (p.2 1) ∈ Config.full
  have hm : MeasurableSet {p | R p} := by
    have h₀ : Measurable (fun p : Plane × (Fin 2 → Plane) => p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have h₁ : Measurable (fun p : Plane × (Fin 2 → Plane) => p.2 1) :=
      (measurable_pi_apply 1).comp measurable_snd
    have ht : Measurable (fun p : Plane × (Fin 2 → Plane) => triple p.1 (p.2 0) (p.2 1)) :=
      addPoint_meas.comp (measurable_fst.prodMk (addPoint_meas.comp
        (h₀.prodMk (addPoint_meas.comp (h₁.prodMk measurable_const)))))
    simp only [R,imp_iff_not_or,ne_eq,not_not,setOf_or]
    exact (measurableSet_eq_fun h₀ h₁).union (ht full_meas)
  have h : ∀ᵐ p ∂μ.prod ν, R p := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm hm).mpr
    filter_upwards with q
    apply ae_restrict_of_ae
    have hn : ∀ᵐ x ∂(volume : Measure Plane), x ∉ affineSpan ℝ ({q 0,q 1} : Set Plane) :=
      ae_iff.mpr (by simpa using pair_span_null (q 0) (q 1))
    filter_upwards [hn] with x hx
    intro hne
    by_contra hf
    exact hx (mem_pair_span hne hf)
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0).quasiMeasurePreserving.ae h

theorem IsUnitPoisson.full_ae (hp : K.IsUnitPoisson P) :
    ∀ᵐ s ∂P, 3 ≤ s.val.pts.card → s.val ∈ Config.full := by
  filter_upwards [hp.transfer (triple_full_ae K)] with s hs
  intro hc
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin 3) ≤ s.val.pts.card by simpa using hc)
  have hmem (i : Fin 3) : f i ∈ s.val.pts := hf ⟨i,rfl⟩
  have ht := hs f hmem f.injective (f.injective.ne (by decide))
  apply full_mono ht
  simp [triple,pts,addPoint,Finset.insert_subset_iff]
  exact ⟨hmem 0,hmem 1,hmem 2⟩

theorem IsUnitPoisson.general_position (hp : K.IsUnitPoisson P) :
    (∀ᵐ s ∂P, 3 ≤ s.val.pts.card → s.val ∈ Config.full) ∧
    (∀ θ, ∀ᵐ s ∂P, InjOn (proj θ) (s.val.pts : Set Plane)) :=
  ⟨hp.full_ae,hp.proj_inj⟩

end
end PoissonPolygons.Body
