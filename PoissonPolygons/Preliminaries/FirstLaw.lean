module
public import Mathlib.Probability.Distributions.Poisson
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

open MeasureTheory Real ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace PoissonPolygons.Moments
@[expose] public section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint law still to be derived from the image point process. The atom
at V represents an empty configuration. No moment premise occurs here. -/
def FirstLaw (P : Measure Ω) (R M : Ω → ℝ) (V H : ℝ) : Prop :=
  ∀ f : ℝ → ℝ → ℝ≥0∞, Measurable (Function.uncurry f) →
    (∫⁻ ω, f (R ω) (M ω) ∂P) =
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exp (-r)) *
      (if r < V then ∑' n : ℕ,
        ENNReal.ofReal (poissonPMFReal (min V (H*(1+r)) - r).toNNReal n) * f r (1 + n)
       else f V 0)

theorem poisson_mgf (s : ℝ≥0) (t : ℝ) :
    (∑' n : ℕ, ENNReal.ofReal (poissonPMFReal s n * exp (n*t))) =
      ENNReal.ofReal (exp (s * (exp t - 1))) := by
  let u : ℝ≥0 := ⟨s * exp t, by positivity⟩
  have he (n : ℕ) : poissonPMFReal s n * exp (n*t) =
      exp (s * (exp t - 1)) * poissonPMFReal u n := by
    rw [poissonPMFReal,poissonPMFReal,exp_nat_mul]
    change _ = _ * (exp (-(s * exp t)) * (s * exp t)^n / _)
    rw [mul_pow,← mul_div_assoc,← mul_assoc,← exp_add,
      show (s : ℝ) * (exp t - 1) + -(s * exp t) = -s by ring]
    ring
  simp_rw [he, ENNReal.ofReal_mul (exp_pos _).le]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => poissonPMFReal_nonneg) (poissonPMFRealSum u).summable,
    (poissonPMFRealSum u).tsum_eq,ENNReal.ofReal_one,mul_one]

def poissonC (H : ℝ) := 384 * exp 1 * exp H

theorem poissonC_ge {H : ℝ} (h : 1 ≤ H) : 1 ≤ poissonC H := by
  unfold poissonC
  have he' : 1 ≤ exp H := one_le_exp_iff.mpr (by linarith)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_exp_iff.mpr (by norm_num))) he'

theorem power_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ (n.factorial : ℝ) * exp x := by
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
    (pow_div_factorial_le_exp _ hx n)

theorem poisson_term {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (1 + r + (1 + n : ℝ))^4 ≤
      (384 * exp 1 * (1+r)^4) * exp (n * (1 / (2*(1+r)))) := by
  let a := 2*(1+r)
  have ha : 0 < a := by unfold a; positivity
  calc
    _ ≤ (a * (1 + n * (1 / a)))^4 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_add,mul_one,← mul_assoc,← mul_div_assoc, mul_one, mul_comm a,
        mul_div_cancel_right₀ _ ha.ne']
      unfold a
      linarith
    _ ≤ a^4 * ((Nat.factorial 4 : ℝ) * exp (1 + n * (1/a))) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (power_exp (by positivity) _) (by positivity)
    _ = _ := by
      rw [exp_add]
      norm_num [Nat.factorial,a]
      ring

/-- Fourth moment of the conditional kernel, uniformly through truncation. -/
theorem poisson_four {r H : ℝ} (hr : 0 ≤ r) (s : ℝ≥0) (hs : (s : ℝ) ≤ H*(1+r)) :
    (∑' n : ℕ, ENNReal.ofReal (poissonPMFReal s n) *
        ENNReal.ofReal ((1+r+(1+n : ℝ))^4)) ≤
      ENNReal.ofReal (poissonC H * (1+r)^4) := by
  let t := 1 / (2*(1+r))
  have ht : 0 < t := by unfold t; positivity
  have ht' : |t| ≤ 1 := by
    rw [abs_of_pos ht]
    exact (div_le_iff₀ (by positivity : 0 < 2*(1+r))).mpr (by linarith)
  have hh : (s : ℝ) * (exp t - 1) ≤ H := by
    have hu := abs_exp_sub_one_le ht'
    rw [abs_of_pos ht] at hu
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) s.coe_nonneg).trans ?_
    unfold t
    field_simp
    linarith
  let B := 384 * exp 1 * (1+r)^4
  have hb : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal B *
        ENNReal.ofReal (poissonPMFReal s n * exp (n*t)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← ENNReal.ofReal_mul poissonPMFReal_nonneg,← ENNReal.ofReal_mul hb,
        mul_left_comm B]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (poisson_term hr n)
        poissonPMFReal_nonneg)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left,poisson_mgf,← ENNReal.ofReal_mul hb]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) hb).trans_eq ?_
      unfold B poissonC
      ring

end
end PoissonPolygons.Moments
