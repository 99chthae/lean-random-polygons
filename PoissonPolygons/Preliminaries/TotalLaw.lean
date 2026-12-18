module
public import PoissonPolygons.Preliminaries.LocalMoment
public import PoissonPolygons.Preliminaries.SimplePoisson
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory Real ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Config Moments

variable {K : Body} {P : Measure K.States}

theorem IsUnitPoisson.totalLaw (hp : K.IsUnitPoisson P) : K.TotalLaw P := by
  intro n
  have he := hp.finite univ MeasurableSet.univ n
  simpa only [K.counting_apply _ _ MeasurableSet.univ, count,inter_univ,ncard_coe_finset,
    Nat.cast_inj,Measure.restrict_apply_univ,Body.V,measureReal_def,
    ENNReal.toNNReal_toReal_eq] using he

theorem TotalLaw.card_four (hp : K.TotalLaw P) :
    MemLp (fun s : K.States => (s.val.pts.card : ℝ)) 4 P := by
  let N := fun s : K.States => s.val.pts.card
  have hn : Measurable N := card_meas.comp measurable_subtype_coe
  have hd : Measurable (fun s => (N s : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hn
  have ht (n : ℕ) : P.map N {n} = ENNReal.ofReal (poissonPMFReal K.V.toNNReal n) := by
    rw [Measure.map_apply hn (measurableSet_singleton n)]
    exact hp n
  let C := poissonC K.V
  have hc : 0 < C := by unfold C poissonC; positivity
  refine (lp_four_of_bound hd.aemeasurable (show 0 ≤ C ^ (4:ℝ)⁻¹ by positivity) ?_).1
  have he : (C ^ (4:ℝ)⁻¹)^4 = C := by
    simpa using Real.rpow_inv_natCast_pow hc.le (by norm_num : (4 : ℕ) ≠ 0)
  rw [he,← lintegral_map (f := fun n : ℕ => ENNReal.ofReal (|(n:ℝ)|^4))
    (measurable_of_countable _) hn,lintegral_countable']
  have hu := poisson_four (H := K.V) (r := 0) le_rfl K.V.toNNReal
    (by rw [Real.coe_toNNReal _ K.V_pos.le]; simp)
  simp only [add_zero,one_pow,mul_one] at hu
  refine le_trans ?_ hu
  apply ENNReal.tsum_le_tsum
  intro n
  rw [ht,mul_comm,abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
    (by linarith : (n : ℝ) ≤ 1 + (1 + n : ℝ)) 4)) _

theorem IsUnitPoisson.card_sq [IsProbabilityMeasure P] (hp : K.IsUnitPoisson P) :
    MemLp (fun s : K.States => (s.val.pts.card : ℝ)) 2 P :=
  hp.totalLaw.card_four.mono_exponent (by norm_num)

end
end PoissonPolygons.Body
