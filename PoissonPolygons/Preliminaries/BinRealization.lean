module
public import PoissonPolygons.Preliminaries.SampleLaw
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section


/-- Both manuscript distances for any independent uniform sample. The finite
set used in the scores is the sample range almost surely by cloud_pts. -/
theorem binomial_realization (h9 : Pardon.Section9Full.{0}) (h14 : Pardon.Equation14.{0})
    (h12 : Pardon.Moment2012.{0}) (hTY : TY.Theorem21Remark22.{0,0,0,0})
    (h39 : Pardon.Equation39) :
    ∃ C : ℝ, ∃ m : ℕ, 0 < C ∧ 2 ≤ m ∧ ∀ n : ℕ, m ≤ n → ∀ K : Body,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin n → Ω → Plane), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = K.uniformDraw) →
        ∀ F : Ω → ℝ, F = K.vertices ∘ K.cloud X ∨ F = K.areaMissed ∘ K.cloud X →
          let ν := ∫ ω, K.vertices (K.cloud X ω) ∂P
          0 < ν ∧ 0 < variance F P ∧ normalDistance P (standardized P F) ≤ C/√ν ∧
          TY.wasserstein P (standardized P F) ≤ ENNReal.ofReal (C/√ν) := by
  obtain ⟨C,m,hC,hm,H⟩ := corollary1_2 h9 h14 h12 hTY h39
  refine ⟨C,m,hC,hm,?_⟩
  intro n hn K Ω _ P _ X hx hi hu F hF
  have ht := K.cloud_meas X hx
  haveI := Measure.isProbabilityMeasure_map (μ := P) ht.aemeasurable
  obtain ⟨hn',ha⟩ := K.statistics_measurable
  obtain ⟨G,hg,hg',rfl⟩ : ∃ G : K.States → ℝ, (G = K.vertices ∨ G = K.areaMissed) ∧
      Measurable G ∧ G ∘ K.cloud X = F := by
    rcases hF with h|h
    · exact ⟨_,Or.inl rfl,hn',h.symm⟩
    exact ⟨_,Or.inr rfl,ha,h.symm⟩
  have h := H n hn K G hg
  dsimp only at h
  obtain ⟨_,hk⟩ := standardized_push (P := P) ht hg' (F := G ∘ K.cloud X)
    one_pos (fun ω => (one_mul _).symm)
  obtain ⟨_,hw⟩ := wasserstein_push (P := P) ht hg' (F := G ∘ K.cloud X)
    one_pos (fun ω => (one_mul _).symm)
  rw [← K.cloud_law X hx hi hu,hk,hw,variance_map hg'.aemeasurable ht.aemeasurable,
    integral_map ht.aemeasurable hn'.aestronglyMeasurable] at h
  exact h
end
end PoissonPolygons.Body
