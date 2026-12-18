module
public import PoissonPolygons.Preliminaries.WassUnit
public import PoissonPolygons.Preliminaries.Realization
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

theorem wasserstein_push {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {t : Ω → Ω'} [IsProbabilityMeasure (P.map t)]
    (ht : Measurable t) {G : Ω' → ℝ} (hg : Measurable G)
    {F : Ω → ℝ} {a : ℝ} (ha : 0 < a) (he : ∀ s, G (t s) = a * F s) :
    variance G (P.map t) = a^2 * variance F P ∧
    TY.wasserstein (P.map t) (standardized (P.map t) G) =
      TY.wasserstein P (standardized P F) := by
  have hv : variance G (P.map t) = a^2 * variance F P := by
    rw [variance_map hg.aemeasurable ht.aemeasurable,
      show G ∘ t = fun s => a * F s from funext he,variance_const_mul]
  have hi : (∫ s, G s ∂P.map t) = a * ∫ s, F s ∂P := by
    rw [integral_map ht.aemeasurable hg.aestronglyMeasurable]
    simp_rw [he,integral_const_mul]
  have hz (s : Ω) : standardized (P.map t) G (t s) = standardized P F s := by
    unfold standardized centered
    rw [he,hi,hv,← mul_sub,sqrt_mul (sq_nonneg _),sqrt_sq ha.le,
      mul_div_mul_left _ _ ha.ne']
  have hm : Measurable (standardized (P.map t) G) :=
    (hg.sub measurable_const).div_const _
  refine ⟨hv,?_⟩
  unfold TY.wasserstein
  apply iSup_congr
  intro h
  rw [integral_map ht.aemeasurable (show Measurable (fun x => h.val (standardized (P.map t) G x)) from h.property.continuous.measurable.comp hm).aestronglyMeasurable]
  simp only [hz]

theorem uniform_wasserstein (h9 : Pardon.Section9.{0})
    (hTY : TY.Wasserstein21Remark22.{0,0,0,0}) :
  ∃ C V₀ : ℝ, 0 < C ∧ 0 < V₀ ∧ ∀ (K : Body) (r : ℝ), 0 < r → V₀ ≤ r*K.V →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
    ∀ F : K.States → ℝ, F = K.vertices ∨ F = K.areaMissed →
      0 < variance F P ∧ TY.wasserstein P (standardized P F) ≤
        ENNReal.ofReal (C / √(∫ s, K.vertices s ∂P)) := by
  obtain ⟨C,V₀,hC,hV₀,H⟩ := unit_wasserstein h9 hTY
  refine ⟨C,V₀,hC,by linarith,?_⟩
  intro K r hr hV P _ hp F hF
  let T := K.scaled hr
  let t := K.scaleState hr
  have ht : Measurable t := K.scaleState_meas hr
  letI : IsProbabilityMeasure (P.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  have hVT : V₀ ≤ T.V := hV.trans_eq (K.scaled_volume hr).symm
  obtain ⟨d⟩ := T.division_exists (hV₀.trans hVT) Pardon.equation52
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
  obtain ⟨hv',hu'⟩ := wasserstein_push (P := P) ht hm hpos heq
  rw [hv'] at hv
  rw [hu',he] at hu
  exact ⟨pos_of_mul_pos_right hv (sq_nonneg _),hu⟩

theorem uniform_wasserstein_realization
    (h9 : Pardon.Section9.{0})
    (hTY : TY.Wasserstein21Remark22.{0,0,0,0}) :
    ∃ C V₀ : ℝ, 0 < C ∧ 0 < V₀ ∧ ∀ (K : Body) (r : ℝ), 0 < r → V₀ ≤ r*K.V →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (η : Ω → K.States), Measurable η →
      IsPoisson P (K.counting ∘ η) (ENNReal.ofReal r • volume.restrict K.carrier) →
      ∀ F : Ω → ℝ, F = K.vertices ∘ η ∨ F = K.areaMissed ∘ η →
        0 < variance F P ∧ TY.wasserstein P (standardized P F) ≤
          ENNReal.ofReal (C / √(∫ ω, K.vertices (η ω) ∂P)) := by
  obtain ⟨C,V₀,hC,hV₀,H⟩ := uniform_wasserstein h9 hTY
  refine ⟨C,V₀,hC,hV₀,?_⟩
  intro K r hr hV Ω _ P _ η hη hp F hF
  letI : IsProbabilityMeasure (P.map η) := Measure.isProbabilityMeasure_map hη.aemeasurable
  obtain ⟨hn,ha⟩ := K.statistics_measurable
  have hg : ∃ G : K.States → ℝ, (G = K.vertices ∨ G = K.areaMissed) ∧
      Measurable G ∧ G ∘ η = F := by
    rcases hF with h|h
    · exact ⟨_,Or.inl rfl,hn,h.symm⟩
    · exact ⟨_,Or.inr rfl,ha,h.symm⟩
  obtain ⟨G,hg,hm,rfl⟩ := hg
  obtain ⟨hv,hu⟩ := H K r hr hV (P.map η) (poisson_law hη hp) G hg
  obtain ⟨_,he⟩ := wasserstein_push (P := P) hη hm (F := G ∘ η) one_pos
    (fun ω => (one_mul _).symm)
  rw [variance_map hm.aemeasurable hη.aemeasurable] at hv
  rw [he,integral_map hη.aemeasurable hn.aestronglyMeasurable] at hu
  exact ⟨hv,hu⟩

end
end PoissonPolygons.Body
