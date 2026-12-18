module
public import PoissonPolygons.Preliminaries.Restricted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Real Set
noncomputable section
namespace PoissonPolygons
@[expose] public section

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Kolmogorov distance from the standard Gaussian, using closed lower rays. -/
def normalDistance (X : Ω → ℝ) :=
  ⨆ t : ℝ, |P.real {ω | X ω ≤ t} - (gaussianReal 0 1).real (Iic t)|

theorem normalDistance_bdd (X : Ω → ℝ) :
    BddAbove (range fun t : ℝ => |P.real {ω | X ω ≤ t} - (gaussianReal 0 1).real (Iic t)|) := by
  refine ⟨1,?_⟩
  rintro _ ⟨t,rfl⟩
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

def centered (S : Ω → ℝ) (ω : Ω) := S ω - ∫ u, S u ∂P

def standardized (S : Ω → ℝ) (ω : Ω) := centered P S ω / √(variance S P)

theorem standardized_center (S : Ω → ℝ) (hs : Measurable S) (hi : MemLp S 2 P) :
    standardized P (centered P S) = standardized P S := by
  have hc : (∫ ω, centered P S ω ∂P) = 0 := by
    unfold centered
    rw [integral_sub (hi.integrable (by norm_num)) (integrable_const _)]
    simp
  have hv : variance (centered P S) P = variance S P :=
    variance_sub_const hs.aestronglyMeasurable _
  funext ω
  rw [standardized,hv,show centered P (centered P S) ω = centered P S ω - 0 by
    exact congrArg (fun r => centered P S ω - r) hc,sub_zero]
  rfl

/-- Raw fourth moments in the singleton-mark case. -/
def fourth (f : Ω → ℝ) := ∫ ω, |f ω| ^ 4 ∂P

omit [IsProbabilityMeasure P]

theorem fourth_root {f : Ω → ℝ} (hf : Measurable f) :
    fourth P f ^ (1/4 : ℝ) = lpNorm f 4 P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  norm_num [fourth,Real.norm_eq_abs, Real.rpow_natCast]

theorem fourth_square {f : Ω → ℝ} (hf : Measurable f) :
    fourth P f ^ (1/2 : ℝ) = lpNorm f 4 P ^ 2 := by
  rw [← fourth_root P hf,← Real.rpow_mul_natCast]
  · norm_num
  · exact integral_nonneg fun _ => by positivity

theorem fourth_eq {f : Ω → ℝ} (hf : Measurable f) :
    fourth P f = lpNorm f 4 P ^ 4 := by
  rw [← fourth_root P hf,← Real.rpow_mul_natCast]
  · norm_num
  · exact integral_nonneg fun _ => by positivity

namespace Body
variable (K : Body)
local notation "μ[" K "]" => volume.restrict (Body.carrier K)

/-- Numerical numerator in Remark 2.2, singleton marks. No probability inequality is assumed. -/
def rawNumerator (τ : Plane → Ω → Ω) (F : Ω → ℝ) : ℝ :=
  let U := fun x => fourth P (delta τ F x)
  let W := fun x y => fourth P (delta₂ τ F x y)
  2 * √(∫ x in K.carrier, (∫ y in K.carrier, U y ^ (1/4 : ℝ) * W x y ^ (1/4 : ℝ))^2) +
    √(∫ x in K.carrier, (∫ y in K.carrier, W x y ^ (1/2 : ℝ))^2) +
    √(4 * ∫ x in K.carrier, U x) +
    √(8 * ∫ x in K.carrier, ∫ y in K.carrier, W x y) +
    √(32 * ∫ x in K.carrier, ∫ y in K.carrier, U x ^ (1/2 : ℝ) * W x y ^ (1/2 : ℝ))

theorem numerator_eq (τ : Plane → Ω → Ω) (F : Ω → ℝ)
    (ht : Measurable (Function.uncurry τ)) (hf : Measurable F)
    (hi : FiveIntegrable μ[K] (fun x => lpNorm (delta τ F x) 4 P)
      (fun x y => lpNorm (delta₂ τ F x y) 4 P)) :
    rawNumerator P K τ F = fiveExpression μ[K] (fun x => lpNorm (delta τ F x) 4 P)
      (fun x y => lpNorm (delta₂ τ F x y) 4 P) := by
  haveI : IsFiniteMeasure μ[K] := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have hx (x : Plane) := (measurable_delta τ F ht hf).of_uncurry_left (x := x)
  have hy (x y : Plane) : Measurable (delta₂ τ F x y) :=
    (measurable_delta τ (delta τ F x) ht (hx x)).of_uncurry_left (x := y)
  obtain ⟨_,_,_,_,_,hi₄,hi₅⟩ := hi
  unfold rawNumerator fiveExpression I₁ I₂ I₃ I₄ I₅
  dsimp only
  rw [integral_prod _ hi₄,integral_prod _ hi₅]
  simp_rw [fun x => fourth_root P (hx x),fun x y => fourth_root P (hy x y),
    fun x => fourth_square P (hx x),fun x y => fourth_square P (hy x y),
    fun x => fourth_eq P (hx x),fun x y => fourth_eq P (hy x y)]

/-- Analytic implication for the manuscript's actual state space and insertion.
The antecedent after the positivity assumption is the open Poisson step. -/
theorem analytic_bound (h52 : Pardon.Equation52) (h74 : Pardon.Lemma74)
    {ε M : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Body) (hv : 2 ≤ T.V) (d : T.Division hv)
      (ν : Measure T.States) [IsProbabilityMeasure ν] (H : Fin d.m → T.States → ℝ),
      let α := fun i : Fin d.m => (d.a i.val : Angle)
      (∀ i, Measurable (H i)) → (∀ i, MemLp (H i) 2 ν) →
      T.FirstBounds T.insertAt H ν ε M α → T.SecondBounds T.insertAt H ν ε M α →
      let S := ∑ i, H i
      let F := centered ν S
      0 < variance S ν →
      normalDistance ν (standardized ν F) ≤ rawNumerator ν T T.insertAt F / variance F ν →
      normalDistance ν (standardized ν S) ≤ C * √(d.m : ℝ) / variance S ν := by
  obtain ⟨C,hC,h⟩ := proposition3_3_reduction h52 h74 he he' hm
  refine ⟨C,hC,?_⟩
  intro T hv d ν _ H α hH hi h₁ h₂ S F hV hn
  obtain ⟨hf,_,_,_,_,_,_,_,_,_,hint,hb⟩ := h T hv d T.States ν T.insertAt H T.insertAt_meas hH hi h₁ h₂
  have hs : Measurable S := by
    simpa only [S, ← Finset.sum_apply] using Finset.measurable_sum Finset.univ (fun i _ => hH i)
  have hiS : MemLp S 2 ν := memLp_finset_sum' _ (fun i _ => hi i)
  have heq : variance F ν = variance S ν := variance_sub_const hs.aestronglyMeasurable _
  rw [heq, numerator_eq ν T T.insertAt F T.insertAt_meas hf hint,
    show standardized ν F = standardized ν S from standardized_center ν S hs hiS] at hn
  exact hb _ _ hV hn

end Body
end
end PoissonPolygons
