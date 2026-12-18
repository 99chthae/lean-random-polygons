module
public import PoissonPolygons.Preliminaries.BinDraw
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
namespace WetCoupling

variable {a b : ℕ → ℝ≥0∞}
theorem tv_defect (ha : ∑' i, a i = 1) (hb : ∑' i, b i = 1) {p : ℝ≥0}
    (ht : (∑' i, |(a i).toReal - (b i).toReal|) ≤ 2*(p:ℝ)) :
    1 - (∑' i, min (a i) (b i)) ≤ (p:ℝ≥0∞) := by
  let m := fun i => min (a i) (b i)
  have f (i : ℕ) : a i ≠ ∞ :=
    ne_of_lt ((ENNReal.le_tsum (f:=a) i).trans_lt (by rw [ha];simp))
  have g (i : ℕ) : b i ≠ ∞ :=
    ne_of_lt ((ENNReal.le_tsum (f:=b) i).trans_lt (by rw [hb];simp))
  have l (i : ℕ) : m i ≠ ∞ := ne_top_of_le_ne_top (f i) (min_le_left _ _)
  have hm : (∑' i, m i) ≤ 1 := (ENNReal.tsum_le_tsum (fun i => min_le_left (a i) (b i))).trans_eq ha
  have hn := ne_top_of_le_ne_top ENNReal.one_ne_top hm
  have sa := ENNReal.summable_toReal (ha.trans_ne ENNReal.one_ne_top)
  have sb := ENNReal.summable_toReal (hb.trans_ne ENNReal.one_ne_top)
  have sm := ENNReal.summable_toReal hn
  have eq (i : ℕ) : |(a i).toReal - (b i).toReal| =
      (a i).toReal + (b i).toReal - 2*(m i).toReal := by
    unfold m
    rw [ENNReal.toReal_min (f i) (g i)]
    rcases le_total (a i).toReal (b i).toReal with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  simp_rw [eq] at ht
  rw [(sa.add sb).tsum_sub (sm.mul_left 2),sa.tsum_add sb,tsum_mul_left,← ENNReal.tsum_toReal_eq f,
    ← ENNReal.tsum_toReal_eq g,← ENNReal.tsum_toReal_eq l,ha,hb,ENNReal.toReal_one] at ht
  change 1 - (∑' i, m i) ≤ _
  rw [← ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    ENNReal.coe_ne_top,ENNReal.toReal_sub_of_le hm ENNReal.one_ne_top,ENNReal.toReal_one,
    ENNReal.coe_toReal]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

def mix (a : ℕ → ℝ≥0∞) (P : ℕ → Measure Ω) := Measure.sum fun i => a i • P i

theorem mix_total (a : ℕ → ℝ≥0∞) (P : ℕ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] :
    mix a P univ = ∑' i, a i := by
  rw [mix,Measure.sum_apply _ MeasurableSet.univ]
  simp [Measure.smul_apply]

theorem mix_residual (P : ℕ → Measure Ω) (hle : b ≤ a) :
    mix b P + mix (fun i => a i - b i) P = mix a P := by
  ext S hS
  simp only [Measure.add_apply,mix,Measure.sum_apply _ hS,Measure.smul_apply,smul_eq_mul,
    ← ENNReal.tsum_add]
  exact tsum_congr fun i => by rw [← add_mul,add_tsub_cancel_of_le (hle i)]

theorem mix_map {Ω' : Type*} [MeasurableSpace Ω'] {f : Ω → Ω'} (hf : Measurable f)
    (a : ℕ → ℝ≥0∞) (P : ℕ → Measure Ω) :
    (mix a P).map f = mix a (fun i => (P i).map f) := by
  rw [mix,Measure.map_sum hf.aemeasurable]
  simp only [Measure.map_smul,mix]
end WetCoupling
end
end PoissonPolygons.Body
