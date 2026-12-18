module
public import PoissonPolygons.Preliminaries.BumpFamily
public import PoissonPolygons.Preliminaries.TestLower
public import PoissonPolygons.Preliminaries.VarianceLower
public import PoissonPolygons.Preliminaries.SectionTransport

open MeasureTheory Set Real ProbabilityTheory
noncomputable section
namespace PoissonPolygons.Body
public section

/-- Uniform lower bounds for the vertex and missed-area variances. -/
theorem polygon_variance :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (P : Measure K.States)
      [IsProbabilityMeasure P], K.IsUnitPoisson P → ∀ F, F = K.vertices ∨ F = K.areaMissed →
      δ * K.L hv ≤ variance F P := by
  obtain ⟨c,hc,h1,H⟩ := protected_family
  obtain ⟨δ,hδ,lower⟩ := variance_lower (TestData.eps_pos hc) hc
  refine ⟨δ,hδ,?_⟩
  intro K hv P _ hp F hF
  obtain ⟨d,hd,sep⟩ := H K hv
  obtain ⟨⟨hn,hn'⟩,ha,ha'⟩ := K.score_moments hv hp
  have aux (G : K.States → ℝ) (hG : G = K.vertices ∨ G = -K.areaMissed)
      (hm : Measurable G) (hi : MemLp G 2 P) : δ * K.L hv ≤ variance G P := by
    refine lower K hv P G hi (fun a => (d a).T P) (fun a => (d a).meas P)
      (fun a => (d a).bound P) (fun a => (d a).mean hp) (fun a =>
        (d a).lower hp hc hm (hi.integrable (by norm_num)) (Bump.gain _ hc h1 (hd a) hG)) ?_
    intro a b hab
    simp_rw [mul_comm ((d a).T P _)]
    exact (d a).ortho hp ((d b).meas P) ((d b).locality P (d a).mD (sep a b hab))
  rcases hF with rfl|rfl
  · exact aux _ (Or.inl rfl) hn hn'
  simpa only [variance_neg] using aux _ (Or.inr rfl) ha.neg ha'.neg

/-- The full registered §9 comparison, including nonclosed containers
and arbitrary probability spaces, with no external hypotheses. -/
theorem section9 : Pardon.Section9 := section9_of_bounds polygon_variance
end
end PoissonPolygons.Body
