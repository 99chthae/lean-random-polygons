module
public import PoissonPolygons.Preliminaries.BinResidual
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
namespace WetCoupling
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Couple residual finite measures of equal mass by their normalized product. -/
theorem fill (P Q : Measure Ω) {r : ℝ≥0∞}
    (hp : P univ = r) (hq : Q univ = r) (hr : r ≠ ∞) :
    ∃ R : Measure (Ω × Ω), R.map Prod.fst = P ∧ R.map Prod.snd = Q ∧ R univ = r := by
  by_cases hz : r = 0
  · have hp' : P = 0 := Measure.measure_univ_eq_zero.mp (hp.trans hz)
    have hq' : Q = 0 := Measure.measure_univ_eq_zero.mp (hq.trans hz)
    exact ⟨0,by simp [hp'],by simp [hq'],by simp [hz]⟩
  letI : IsFiniteMeasure P := ⟨(hp.trans_ne hr).lt_top⟩
  letI : IsFiniteMeasure Q := ⟨(hq.trans_ne hr).lt_top⟩
  refine ⟨r⁻¹ • (P.prod Q),?_,?_,?_⟩
  · rw [Measure.map_smul,Measure.map_fst_prod,hq,smul_smul,ENNReal.inv_mul_cancel hz hr,one_smul]
  · rw [Measure.map_smul,Measure.map_snd_prod,hp,smul_smul,ENNReal.inv_mul_cancel hz hr,one_smul]
  rw [Measure.smul_apply,smul_eq_mul,← univ_prod_univ,Measure.prod_prod,hp,hq,← mul_assoc,
    ENNReal.inv_mul_cancel hz hr,one_mul]

theorem combine (a b : ℕ → ℝ≥0∞) (M : ℕ → Measure (Ω × Ω))
    [∀ i, IsProbabilityMeasure (M i)] (ha : ∑' i, a i = 1) (hb : ∑' i, b i = 1)
    {p : ℝ≥0} (ht : (∑' i, |(a i).toReal - (b i).toReal|) ≤ 2*(p:ℝ)) :
    ∃ R : Measure (Ω × Ω), IsProbabilityMeasure R ∧
      R.map Prod.fst = mix a (fun i => (M i).map Prod.fst) ∧
      R.map Prod.snd = mix b (fun i => (M i).map Prod.snd) ∧
      ∀ S, MeasurableSet S → (∀ i, M i S = 0) → R S ≤ p := by
  let m := fun i => min (a i) (b i)
  let r := 1 - ∑' i, m i
  have hr : r ≤ p := tv_defect ha hb ht
  have hm : (∑' i, m i) ≤ 1 := (ENNReal.tsum_le_tsum (fun i => min_le_left (a i) (b i))).trans_eq ha
  have hn := ne_top_of_le_ne_top ENNReal.one_ne_top hm
  let P := fun i => (M i).map Prod.fst
  let Q := fun i => (M i).map Prod.snd
  haveI hp (i : ℕ) : IsProbabilityMeasure (P i) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  haveI hq (i : ℕ) : IsProbabilityMeasure (Q i) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have la : m ≤ a := fun i => min_le_left _ _
  have lb : m ≤ b := fun i => min_le_right _ _
  have h₁ : mix (fun i => a i - m i) P univ = r := by rw [mix_total,ENNReal.tsum_sub hn la,ha]
  have h₂ : mix (fun i => b i - m i) Q univ = r := by rw [mix_total,ENNReal.tsum_sub hn lb,hb]
  obtain ⟨L,hl,hl',hl''⟩ := fill _ _ h₁ h₂ (ne_top_of_le_ne_top ENNReal.coe_ne_top hr)
  refine ⟨mix m M + L,⟨?_⟩,?_,?_,?_⟩
  · rw [Measure.add_apply,mix_total,hl'']
    exact add_tsub_cancel_of_le hm
  · rw [Measure.map_add _ _ measurable_fst,mix_map measurable_fst,hl]
    exact mix_residual P la
  · rw [Measure.map_add _ _ measurable_snd,mix_map measurable_snd,hl']
    exact mix_residual Q lb
  intro S hs he
  have hz : mix m M S = 0 := by
    rw [mix,Measure.sum_apply _ hs]
    simp [Measure.smul_apply,he]
  rw [Measure.add_apply,hz,zero_add]
  exact (measure_mono (subset_univ S)).trans (hl''.le.trans hr)
end WetCoupling
end
end PoissonPolygons.Body
