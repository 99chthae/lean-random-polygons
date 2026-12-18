module
public import PoissonPolygons.Preliminaries.SectionTransportLaw
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Pardon


/-- The opening comparisons of §9 in their full bounded-convex,
arbitrary-space form, reduced to the canonical variance lower bound. -/
theorem section9_of_bounds
    (hvar : ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (P : Measure K.States)
      [IsProbabilityMeasure P], K.IsUnitPoisson P → ∀ F, F = K.vertices ∨ F = K.areaMissed →
      δ * K.L hv ≤ variance F P) : Pardon.Section9 := by
  obtain ⟨c,hc,H⟩ := mean_lower
  obtain ⟨C,hC,H'⟩ := mean_upper
  obtain ⟨δ,hδ,H''⟩ := hvar
  refine ⟨min c δ,C,2,lt_min hc hδ,hC,by norm_num,?_⟩
  intro S hs hv Ω _ P _ η hp X hX
  obtain ⟨K,he,hV,hi,ha⟩ := Growth.close_body hs (by linarith)
  have hvK : 2 ≤ K.V := hv.trans_eq hV.symm
  have hae : K.carrier =ᵐ[volume] S := by
    rw [he]
    exact closure_ae_eq_of_null_frontier (hs.2.addHaar_frontier _)
  have hsub : S ⊆ K.carrier := by rw [he]; exact subset_closure
  have ht : (tangentMeasure S).real univ = K.L hvK := by
    haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
    have hu : arcSet 0 (2*π) = univ := by
      simpa [arcSet] using AddCircle.coe_image_Icc_eq (2*π) 0
    rw [← hu,Sweep.mass_closure K hvK hs.2 he hi ha hV,show 2*π+π/2 = 0+π/2+2*π by ring,
      arcMass_turn]
  obtain ⟨ξ,hm,hξ,hp'⟩ := supported_law hp hsub hae
  haveI : IsProbabilityMeasure (P.map ξ) := Measure.isProbabilityMeasure_map hm.aemeasurable
  obtain ⟨d⟩ := K.division_exists hvK equation52
  obtain ⟨hn,hA⟩ := K.global_measurable d
  have hG : ∃ G, (G = K.vertices ∨ G = K.areaMissed) ∧ Measurable G ∧ X =ᵐ[P] G ∘ ξ := by
    rcases hX with rfl|rfl
    · refine ⟨K.vertices,Or.inl rfl,hn,?_⟩
      filter_upwards [hξ] with ω hω
      simp only [Function.comp_apply,vertices,hω,polygonN]
    · refine ⟨K.areaMissed,Or.inr rfl,hA,?_⟩
      filter_upwards [hξ] with ω hω
      simp only [Function.comp_apply,areaMissed,missed,hω,polygonA]
      apply measureReal_congr
      filter_upwards [hae] with x hx
      exact propext (and_congr (iff_of_eq hx.symm) Iff.rfl)
  obtain ⟨G,hG,hmG,hXG⟩ := hG
  dsimp only
  rw [ht,integral_congr_ae hXG,variance_congr hXG,← variance_map hmG.aemeasurable hm.aemeasurable]
  have hi' : (∫ ω, (G ∘ ξ) ω ∂P) = ∫ s, G s ∂P.map ξ :=
    (integral_map hm.aemeasurable hmG.aestronglyMeasurable).symm
  rw [hi']
  have hL : 0 ≤ K.L hvK := measureReal_nonneg
  exact ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left c δ) hL).trans (H K hvK _ hp' G hG),
    H' K hvK _ hp' G hG⟩,
    (mul_le_mul_of_nonneg_right (min_le_right c δ) hL).trans (H'' K hvK _ hp' G hG)⟩

end
end PoissonPolygons.Body
