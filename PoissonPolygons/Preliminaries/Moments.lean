module
public import PoissonPolygons.Preliminaries.TotalLaw
public import PoissonPolygons.Preliminaries.ProjectionAE

open MeasureTheory Real Set Filter
noncomputable section
namespace PoissonPolygons.Body.Division
@[expose] public section
open Moments

local notation "μ[" K "]" => volume.restrict (Body.carrier K)

/-- Lemma 3.1 with the remaining point-process obligations made explicit.
The same constants work for both functionals, all intervals and all bodies. -/
theorem lemma3_1_reduction (hdepth : ∃ H₀ : ℝ, 0 < H₀ ∧ DepthComparison H₀) :
    ∃ ε M : ℝ, ε ∈ Ioo (0:ℝ) 1 ∧ 0 < M ∧
      ∀ (K : Body) (hv : 2 ≤ K.V) (d : K.Division hv)
        (P : Measure K.States) [IsProbabilityMeasure P],
      K.IsUnitPoisson P →
      (∀ a H, 1 ≤ H → K.ArrivalLaw P a H) →
      (∀ᵐ s ∂P, 3 ≤ s.val.pts.card → s.val ∈ Config.full) →
      (∀ a, ∀ᵐ s ∂P, InjOn (proj a) (s.val.pts : Set Plane)) →
      ∀ F : Fin d.m → K.States → ℝ, (∀ i, F i = d.N i ∨ F i = d.A i) →
      let α := fun i : Fin d.m => (d.a i.val : Angle)
      K.FirstBounds K.insertAt F P ε M α ∧ K.SecondBounds K.insertAt F P ε M α := by
  obtain ⟨H₀,h₀,hc⟩ := hdepth
  have hh := enlargement_ge H₀
  refine ⟨epsilon (enlargement H₀),rootC (enlargement H₀),epsilon_mem hh,rootC_pos hh,?_⟩
  intro K hv d P _ hp ha hf hi F hF α
  letI : IsFiniteMeasure μ[K] := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have hm : ∀ᵐ x ∂μ[K], x ∈ K.carrier := ae_restrict_mem K.compact.measurableSet
  have hm₂ : ∀ᵐ p ∂(μ[K]).prod μ[K], p.1 ∈ K.carrier ∧ p.2 ∈ K.carrier := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurable_fst K.compact.measurableSet).inter
        (measurable_snd K.compact.measurableSet))).mpr
    filter_upwards [hm] with x hx
    exact hm.mono fun y hy => ⟨hx,hy⟩
  constructor
  · intro i
    filter_upwards [hm,proj_first_ae (hi (α i))] with x hx hinj
    exact d.first_moment_bound i (hF i) h₀ hc hp.totalLaw (ha _ _ hh) hf hx hinj
  · intro i
    filter_upwards [hm₂,proj_second_ae (hi (α i))] with p hx hinj
    exact d.second_moment_bound i (hF i) h₀ hc hp.totalLaw (ha _ _ hh) hf hx.1 hx.2 hinj

end
end PoissonPolygons.Body.Division
