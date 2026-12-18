module
public import PoissonPolygons.Preliminaries.MeanLower
public import PoissonPolygons.Preliminaries.MeanUpper
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Pardon


open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {η : Ω → Config} {K : Body} {S : Set Plane}

/-- Restrict to supported configurations, changing only a null set. -/
theorem supported_law (hp : PolygonProcess S P η) (hs : S ⊆ K.carrier)
    (ha : K.carrier =ᵐ[volume] S) :
    ∃ ξ : Ω → K.States, Measurable ξ ∧ (∀ᵐ ω ∂P, (ξ ω).val = η ω) ∧
      K.IsUnitPoisson (P.map ξ) := by
  let h (ω : Ω) : Prop := η ω ∈ Config.supported K
  let e : Config := (∅ : Finset Plane)
  have he : e ∈ Config.supported K := by
    change ((∅ : Finset Plane) : Set Plane) ⊆ K.carrier
    simp
  let f (ω : Ω) := if h ω then η ω else e
  have hf (ω : Ω) : f ω ∈ Config.supported K := by
    unfold f
    split
    · assumption
    · exact he
  let ξ (ω : Ω) : K.States := ⟨f ω,hf ω⟩
  have hm : Measurable f := hp.1.ite (hp.1 (Config.supported_meas K)) measurable_const
  have hξ : Measurable ξ := hm.subtype_mk
  have hae : ∀ᵐ ω ∂P, (ξ ω).val = η ω := by
    filter_upwards [hp.2.1] with ω hω
    exact if_pos (show h ω from hω.trans hs)
  let N (ω : Ω) := ∑ x ∈ (η ω).pts, Measure.dirac x
  have hn : ∀ᵐ ω ∂P, N ω = K.counting (ξ ω) := by
    filter_upwards [hae] with ω hω
    rw [counting,hω]
  have ht : IsPoisson P N (volume.restrict K.carrier) := by
    rw [Measure.restrict_congr_set ha]
    exact hp.2.2
  haveI : IsFiniteMeasure (volume.restrict K.carrier) :=
    isFiniteMeasure_restrict.mpr K.compact.measure_ne_top
  haveI : IsProbabilityMeasure (P.map ξ) := Measure.isProbabilityMeasure_map hξ.aemeasurable
  refine ⟨ξ,hξ,hae,?_,?_⟩
  · intro n A hA hdis
    let g (i : Fin n) (s : K.States) := K.counting s (A i)
    have hg (i : Fin n) : Measurable (g i) := (Measure.measurable_coe (hA i)).comp K.counting_meas
    have H : iIndepFun (fun i => g i ∘ ξ) P := by
      apply (ht.independent n A hA hdis).congr
      intro i
      filter_upwards [hn] with ω hω
      exact congrArg (fun m : Measure Plane => m (A i)) hω
    change iIndepFun g (P.map ξ)
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hg i).aemeasurable),
      Measure.map_map (measurable_pi_lambda _ hg) hξ]
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hg i).comp hξ).aemeasurable)] at H
    refine H.trans (congrArg (fun m : Fin n → Measure ℝ≥0∞ => Measure.pi m) ?_)
    funext i
    exact (Measure.map_map (hg i) hξ).symm
  · intro A hA n
    have hg : Measurable (fun s => K.counting s A) :=
      (Measure.measurable_coe hA).comp K.counting_meas
    rw [Measure.map_apply hξ (measurableSet_eq_fun hg measurable_const),
      ← ht.finite A hA (measure_ne_top _ _) n]
    apply measure_congr
    filter_upwards [hn] with ω hω
    change (K.counting (ξ ω) A = n) = (N ω A = n)
    rw [hω]
end
end PoissonPolygons.Body
