module
public import PoissonPolygons.Preliminaries.MainUnit
public import PoissonPolygons.Preliminaries.ScalingLaw

/-! # The uniform Berry–Esseen bound at arbitrary positive intensity -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

/-- Theorem 1.1 at arbitrary positive intensity. The two positive constants
precede the body, intensity, process law and choice of functional. -/
def UniformRate : Prop :=
  ∃ C V₀ : ℝ, 0 < C ∧ 0 < V₀ ∧ ∀ (K : Body) (r : ℝ), 0 < r → V₀ ≤ r*K.V →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
    ∀ F : K.States → ℝ, F = K.vertices ∨ F = K.areaMissed →
      0 < variance F P ∧ normalDistance P (standardized P F) ≤
        C / √(∫ s, K.vertices s ∂P)

theorem global_measurable (K : Body) {hv : 2 ≤ K.V} (d : K.Division hv) :
    Measurable K.vertices ∧ Measurable K.areaMissed := by
  have hn : K.vertices = fun s => ∑ i, d.N i s := funext (fun s => (d.decompose s).1.symm)
  have ha : K.areaMissed = fun s => ∑ i, d.A i s := funext (fun s => (d.decompose s).2.symm)
  rw [hn,ha]
  exact ⟨Finset.measurable_sum _ (fun i _ => d.N_meas i),
    Finset.measurable_sum _ (fun i _ => d.A_meas i)⟩

theorem main_scaling (h52 : Pardon.Equation52) (h : UnitRate) : UniformRate := by
  obtain ⟨C,V₀,hC,hV₀,H⟩ := h
  refine ⟨C,V₀,hC,by linarith,?_⟩
  intro K r hr hV P _ hp F hF
  let T := K.scaled hr
  let t := K.scaleState hr
  have ht : Measurable t := K.scaleState_meas hr
  letI : IsProbabilityMeasure (P.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  have hVT : V₀ ≤ T.V := hV.trans_eq (K.scaled_volume hr).symm
  obtain ⟨d⟩ := T.division_exists (hV₀.trans hVT) h52
  obtain ⟨hn,ha⟩ := T.global_measurable d
  have he : (∫ s, T.vertices s ∂P.map t) = ∫ s, K.vertices s ∂P := by
    rw [integral_map ht.aemeasurable hn.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall (K.scaleState_vertices hr))
  have hg : ∃ (G : T.States → ℝ) (a : ℝ), (G = T.vertices ∨ G = T.areaMissed) ∧
      Measurable G ∧ 0 < a ∧ ∀ s, G (t s) = a * F s := by
    rcases hF with rfl|rfl
    · exact ⟨_,1,Or.inl rfl,hn,one_pos,fun s => (K.scaleState_vertices hr s).trans
        (one_mul _).symm⟩
    · exact ⟨_,r,Or.inr rfl,ha,hr,K.scaleState_area hr⟩
  obtain ⟨G,a,hchoice,hm,hpos,heq⟩ := hg
  obtain ⟨hv,hu⟩ := H T hVT (P.map t) (scaled_poisson hr hp) G hchoice
  obtain ⟨hv',hu'⟩ := standardized_push (P := P) ht hm hpos heq
  rw [hv'] at hv
  rw [hu',he] at hu
  exact ⟨pos_of_mul_pos_right hv (sq_nonneg _),hu⟩

end
end PoissonPolygons.Body
