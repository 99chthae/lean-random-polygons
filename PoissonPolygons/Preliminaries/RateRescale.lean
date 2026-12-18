module
public import PoissonPolygons.Preliminaries.RateDraw
public import PoissonPolygons.Preliminaries.WassMain
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

variable (K : Body)

instance uniformDraw_prob : IsProbabilityMeasure K.uniformDraw := by
  have he : volume K.carrier ≠ 0 := by
    intro h
    have hv := K.V_pos
    simp [V,Measure.real,h] at hv
  constructor
  rw [uniformDraw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel he K.compact.measure_ne_top]

/-- Simultaneous scaling of both reported distances. The positive factor
for the area score is n divided by the original area. -/
theorem binomial_rescale {n : ℕ} (hn : 0 < n)
    (F : K.States → ℝ) (hF : F = K.vertices ∨ F = K.areaMissed) :
    ∃ T : Body, T.V = 1 ∧ ∃ G : T.States → ℝ,
      (G = T.vertices ∨ G = (fun s => (n:ℝ) * T.areaMissed s)) ∧
      (∫ s, K.vertices s ∂K.iidLaw K.uniformDraw n) = (∫ s, T.vertices s ∂T.binLaw n) ∧
      (0 < variance G (T.binLaw n) → 0 < variance F (K.iidLaw K.uniformDraw n)) ∧
      normalDistance (K.iidLaw K.uniformDraw n) (standardized (K.iidLaw K.uniformDraw n) F) =
        normalDistance (T.binLaw n) (standardized (T.binLaw n) G) ∧
      TY.wasserstein (K.iidLaw K.uniformDraw n) (standardized (K.iidLaw K.uniformDraw n) F) =
        TY.wasserstein (T.binLaw n) (standardized (T.binLaw n) G) := by
  let r := K.V⁻¹
  have hr : 0 < r := inv_pos.mpr K.V_pos
  let T := K.scaled hr
  let t := K.scaleState hr
  let P := K.iidLaw K.uniformDraw n
  have ht : Measurable t := K.scaleState_meas hr
  haveI : IsProbabilityMeasure P := by unfold P;infer_instance
  haveI : IsProbabilityMeasure (P.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  have hV : T.V = 1 := (K.scaled_volume hr).trans (inv_mul_cancel₀ K.V_pos.ne')
  have he : T.binLaw n = P.map t := by
    have h : T.uniformDraw = volume.restrict T.carrier := by
      rw [uniformDraw,T.unit_volume hV,inv_one,one_smul]
    unfold P t
    rw [K.iid_scale hr,K.uniform_scale hr]
    change T.binLaw n = T.iidLaw T.uniformDraw n
    rw [h];rfl
  obtain ⟨hN,hA⟩ := T.statistics_measurable
  have hG : ∃ (G : T.States → ℝ) (a : ℝ),
      (G = T.vertices ∨ G = (fun s => (n:ℝ)*T.areaMissed s)) ∧
      Measurable G ∧ 0 < a ∧ ∀ s, G (t s) = a * F s := by
    rcases hF with rfl|rfl
    · exact ⟨_,1,Or.inl rfl,hN,one_pos,fun s => (K.scaleState_vertices hr s).trans
        (one_mul _).symm⟩
    refine ⟨_,(n:ℝ)*r,Or.inr rfl,measurable_const.mul hA,by positivity,?_⟩
    intro s
    rw [mul_assoc,show T.areaMissed (t s) = r*K.areaMissed s from K.scaleState_area hr s]
  obtain ⟨G,a,hchoice,hm,hpos,heq⟩ := hG
  obtain ⟨hv,hk⟩ := standardized_push (P := P) ht hm hpos heq
  obtain ⟨_,hw⟩ := wasserstein_push (P := P) ht hm hpos heq
  refine ⟨T,hV,G,hchoice,?_⟩
  rw [he,integral_map ht.aemeasurable hN.aestronglyMeasurable,hv]
  exact ⟨(integral_congr_ae (Filter.Eventually.of_forall (K.scaleState_vertices hr))).symm,
    fun h => pos_of_mul_pos_right h (sq_nonneg _),hk.symm,hw.symm⟩

end
end PoissonPolygons.Body
