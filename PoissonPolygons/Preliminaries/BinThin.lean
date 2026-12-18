module
public import PoissonPolygons.Preliminaries.BinSplit
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem thinning_weight (p q : ℝ≥0) (hp : p+q = 1) (n k j : ℕ) :
    poissonPMF n (k+j) * binMass p q (k+j) k =
      poissonPMF (n*p) k * poissonPMF (n*q) j := by
  apply (ENNReal.toReal_eq_toReal_iff' _ _).mp
  · have eq (s : ℝ≥0) (l : ℕ) : (poissonPMF s l).toReal = poissonPMFReal s l :=
      ENNReal.toReal_ofReal poissonPMFReal_nonneg
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
    rw [Nat.add_sub_cancel_left] at hc
    have hp' : (p : ℝ) + q = 1 := by exact_mod_cast hp
    simp only [binMass,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,eq,
      poissonPMFReal,ENNReal.coe_toReal,NNReal.coe_mul,NNReal.coe_natCast,Nat.add_sub_cancel_left]
    rw [div_mul_div_comm,mul_mul_mul_comm (exp _) _ (exp _) _,← exp_add]
    rw [show -(n*p : ℝ) + -(n*q : ℝ) = -(n : ℝ) by nlinarith]
    field_simp
    rw [← hc]
    push_cast
    simp only [pow_add,mul_pow]
    ring
  · unfold binMass
    exact ENNReal.mul_ne_top ((poissonPMF n).apply_ne_top _) (by finiteness)
  · exact ENNReal.mul_ne_top ((poissonPMF _).apply_ne_top _) ((poissonPMF _).apply_ne_top _)

theorem shifted_sum (f : ℕ → ℝ≥0∞) (k : ℕ) (h : ∀ i < k, f i = 0) :
    (∑' i, f i) = ∑' j, f (k+j) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [tsum_eq_zero_add' ENNReal.summable,h 0 (Nat.zero_lt_succ _),zero_add]
    refine (ih (fun i => f (i+1)) (fun i hi => h _ (Nat.succ_lt_succ hi))).trans ?_
    exact tsum_congr fun j => by rw [show k+j+1 = k+1+j by omega]

variable (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def poiMix (r : ℝ≥0) := Measure.sum fun j => poissonPMF r j • K.iidLaw ν j

instance poiMix_prob (r : ℝ≥0) : IsProbabilityMeasure (K.poiMix ν r) := by
  constructor
  rw [poiMix,Measure.sum_apply _ MeasurableSet.univ]
  simp [Measure.smul_apply]

theorem repeat_mix (r : ℝ≥0) (k : ℕ) :
    K.repeatDraw μ k (K.poiMix ν r) =
      Measure.sum fun j => poissonPMF r j • K.wetDry μ ν k j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatDraw,ih,draw_sum]
    simp only [wet_step]

theorem poisson_split (p q : ℝ≥0) (hp : p+q = 1) (n : ℕ)
    (hμ : volume.restrict K.carrier = (p : ℝ≥0∞) • μ + (q : ℝ≥0∞) • ν)
    (hV : K.V = 1) :
    K.poissonLaw n = Measure.sum fun k =>
      poissonPMF (n*p) k • K.repeatDraw μ k (K.poiMix ν (n*q)) := by
  haveI : IsProbabilityMeasure ((p : ℝ≥0∞) • μ + (q : ℝ≥0∞) • ν) := hμ ▸ K.uniform_prob hV
  ext S hS
  simp only [poissonLaw,binLaw,hμ,bin_split,repeat_mix,Measure.sum_apply _ hS,
    Measure.smul_apply,smul_eq_mul,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro k
  rw [shifted_sum _ k (fun i hi => by simp [binMass,Nat.choose_eq_zero_of_lt hi])]
  apply tsum_congr
  intro j
  rw [← mul_assoc,thinning_weight p q hp,Nat.add_sub_cancel_left,mul_assoc]
end
end PoissonPolygons.Body
