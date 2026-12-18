module
public import PoissonPolygons.Preliminaries.Main

/-! # The uniform bound for a process on an arbitrary probability space -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

/-- Transport the Poisson hypotheses to the law of the random finite set. -/
theorem poisson_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Body} {η : Ω → K.States} (hη : Measurable η)
    {r : ℝ} (hp : IsPoisson P (K.counting ∘ η)
      (ENNReal.ofReal r • volume.restrict K.carrier)) :
    IsPoisson (P.map η) K.counting (ENNReal.ofReal r • volume.restrict K.carrier) := by
  letI : IsProbabilityMeasure (P.map η) := Measure.isProbabilityMeasure_map hη.aemeasurable
  letI : IsFiniteMeasure (volume.restrict K.carrier) :=
    isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  refine ⟨K.counting_meas,
    fun s => ⟨inferInstance, fun A hA => Or.inr ⟨_,K.counting_apply s A hA⟩⟩,?_,?_,?_⟩
  · intro n A hA hdis
    let f := fun (i : Fin n) (s : K.States) => K.counting s (A i)
    have hm (i : Fin n) : Measurable (f i) :=
      (Measure.measurable_coe (hA i)).comp K.counting_meas
    have h : iIndepFun (fun i => f i ∘ η) P := hp.independent n A hA hdis
    change iIndepFun f (P.map η)
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable),
      Measure.map_map (measurable_pi_lambda _ hm) hη]
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hm i).comp hη).aemeasurable)] at h
    refine h.trans (congrArg (fun m : Fin n → Measure ℝ≥0∞ => Measure.pi m) ?_)
    funext i
    exact (Measure.map_map (hm i) hη).symm
  · intro A hA hfin n
    have hm : Measurable (fun s => K.counting s A) :=
      (Measure.measurable_coe hA).comp K.counting_meas
    rw [Measure.map_apply hη (measurableSet_eq_fun hm measurable_const)]
    exact hp.finite A hA hfin n
  · intro A _ hA
    rw [Measure.smul_apply] at hA
    exact False.elim ((ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hA)

/-- Both statistics are measurable even when the unscaled area is below
the threshold used to construct an angular decomposition. -/
theorem statistics_measurable (K : Body) :
    Measurable K.vertices ∧ Measurable K.areaMissed := by
  let r := 2 / K.V
  have hr : 0 < r := div_pos (by norm_num) K.V_pos
  have hv : 2 ≤ (K.scaled hr).V := by
    rw [K.scaled_volume hr, show r * K.V = 2 from div_mul_cancel₀ _ K.V_pos.ne']
  obtain ⟨d⟩ := (K.scaled hr).division_exists_verified hv
  obtain ⟨hn,ha⟩ := (K.scaled hr).global_measurable d
  constructor
  · have he : K.vertices = (K.scaled hr).vertices ∘ K.scaleState hr :=
      funext fun s => (K.scaleState_vertices hr s).symm
    rw [he]
    exact hn.comp (K.scaleState_meas hr)
  · have he : K.areaMissed = fun s => (K.scaled hr).areaMissed (K.scaleState hr s) / r := by
      funext s
      rw [K.scaleState_area hr,mul_div_cancel_left₀ _ hr.ne']
    rw [he]
    exact (ha.comp (K.scaleState_meas hr)).div_const _

/-- Theorem 1.1 with the probability space and random configuration supplied
after the universal constants, body and intensity. -/
theorem uniform_berry_esseen_realization
    (h9 : Pardon.Section9.{0})
    (hTY : TY.Theorem21Remark22.{0,0,0,0}) :
    ∃ C V₀ : ℝ, 0 < C ∧ 0 < V₀ ∧ ∀ (K : Body) (r : ℝ), 0 < r → V₀ ≤ r*K.V →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (η : Ω → K.States), Measurable η →
      IsPoisson P (K.counting ∘ η) (ENNReal.ofReal r • volume.restrict K.carrier) →
      ∀ F : Ω → ℝ, F = K.vertices ∘ η ∨ F = K.areaMissed ∘ η →
        0 < variance F P ∧ normalDistance P (standardized P F) ≤
          C / √(∫ ω, K.vertices (η ω) ∂P) := by
  obtain ⟨C,V₀,hC,hV₀,H⟩ := uniform_berry_esseen h9 hTY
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
  obtain ⟨_,he⟩ := standardized_push (P := P) hη hm (F := G ∘ η) one_pos
    (fun ω => (one_mul _).symm)
  rw [variance_map hm.aemeasurable hη.aemeasurable] at hv
  rw [he,integral_map hη.aemeasurable hn.aestronglyMeasurable] at hu
  exact ⟨hv,hu⟩

end
end PoissonPolygons.Body
