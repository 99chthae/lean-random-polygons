module
public import PoissonPolygons.Preliminaries.IntroAtoms
public import PoissonPolygons.Preliminaries.RateAssembly
public import PoissonPolygons.Preliminaries.RateRescale
public import PoissonPolygons.Preliminaries.MixPoisson
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Pardon

theorem vertex_integer (K : Body) (s : K.States) : ∃ i : ℤ, K.vertices s = i :=
  ⟨(vertexCount s.val.pts : ℤ),by simp [vertices]⟩

theorem poisson_lower (h9 : Section9Full.{0}) (h14 : Equation14.{0}) :
    ∃ c v : ℝ, 0 < c ∧ 0 < v ∧ ∀ (K : Body) (r : ℝ), 0 < r → v ≤ r*K.V →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
    c / √(∫ s, K.vertices s ∂P) ≤ normalDistance P (standardized P K.vertices) := by
  obtain ⟨H,n₀,hH,h₀,G⟩ := poisson_moments_unit h9 h14
  have hh : 0 < H := by linarith
  refine ⟨1/(16*H),n₀,by positivity,by linarith,?_⟩
  intro K r hr hV P _ hp
  let T := K.scaled hr
  let t := K.scaleState hr
  have ht : Measurable t := K.scaleState_meas hr
  letI : IsProbabilityMeasure (P.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  have hVT : n₀ ≤ T.V := hV.trans_eq (K.scaled_volume hr).symm
  have hm := T.statistics_measurable.1
  have he : (∫ s, T.vertices s ∂P.map t) = ∫ s, K.vertices s ∂P := by
    rw [integral_map ht.aemeasurable hm.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall (K.scaleState_vertices hr))
  obtain ⟨hm₀,_,_,h⟩ := G T hVT (P.map t) (scaled_poisson hr hp)
  have hc := (h _ (Or.inl rfl)).2
  have hv := (div_pos (zero_lt_one.trans_le hm₀) hh).trans_le hc.1
  have hl := integer_rate hm T.vertex_integer hv hH (one_le_mul_of_one_le_of_one_le hH hm₀) hc.2
  have eq := (standardized_push (P:=P) ht hm (F:=K.vertices) one_pos
    (fun s => (K.scaleState_vertices hr s).trans (one_mul _).symm)).2
  rw [eq,he] at hl
  exact hl

theorem binomial_lower_unit (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (h12 : Moment2012.{0}) :
    ∃ (c : ℝ) (m : ℕ), 0 < c ∧ 2 ≤ m ∧
    ∀ n : ℕ, m ≤ n → ∀ (K : Body), K.V = 1 →
    c / √(∫ s, K.vertices s ∂K.binLaw n) ≤
      normalDistance (K.binLaw n) (standardized (K.binLaw n) K.vertices) := by
  obtain ⟨C,m,hC,_,hm,h⟩ := binomial_moments h9 h14 h12 1
  have hc : 0 < C := by linarith
  refine ⟨1/(16*(2*C* (2*C))),m,by positivity,hm,?_⟩
  intro n hn K hV
  haveI := K.bin_prob hV n
  haveI := K.poisson_prob hV n
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨_,hs,hν,hg,hm',G⟩ := h n hn K hV _ (K.poissonLaw_isPoisson hV n)
  obtain ⟨hy,hv,hx,hu,hp,_⟩ := G _ (Or.inl rfl)
  have hb := (Rate.comparable hC hn' hν hg hy hv hx hu hs).2
  have hh : 1 ≤ 2*C := by linarith
  have hlo := (div_le_iff₀ (show 0 < 2*C by positivity)).mp hm'.1
  rw [mul_comm _ (2*C)] at hlo
  apply integer_rate K.statistics_measurable.1 K.vertex_integer hp
    (one_le_mul_of_one_le_of_one_le hh hh)
  · rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hh (hν.trans hlo)
  rw [mul_assoc]
  exact hb.2.trans (mul_le_mul_of_nonneg_left hlo (by positivity))

theorem binomial_lower (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (h12 : Moment2012.{0}) :
    ∃ (c : ℝ) (m : ℕ), 0 < c ∧ 2 ≤ m ∧
    ∀ n : ℕ, m ≤ n → ∀ K : Body,
    let P := K.iidLaw K.uniformDraw n
    c / √(∫ s, K.vertices s ∂P) ≤ normalDistance P (standardized P K.vertices) := by
  obtain ⟨c,m,hc,hm,H⟩ := binomial_lower_unit h9 h14 h12
  refine ⟨c,m,hc,hm,?_⟩
  intro n hn K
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
  have hm' := T.statistics_measurable.1
  have he' : (∫ s, T.vertices s ∂P.map t) = ∫ s, K.vertices s ∂P := by
    rw [integral_map ht.aemeasurable hm'.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall (K.scaleState_vertices hr))
  have eq := (standardized_push (P:=P) ht hm' (F:=K.vertices) one_pos
    (fun s => (K.scaleState_vertices hr s).trans (one_mul _).symm)).2
  have hl := H n hn T hV
  rw [he,eq,he'] at hl
  exact hl
end
end PoissonPolygons.Body
