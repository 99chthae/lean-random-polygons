module
public import PoissonPolygons.Preliminaries.WassCubic
public import PoissonPolygons.Preliminaries.WassGamma
public import PoissonPolygons.Preliminaries.SimplePoisson

/-! # The Poisson step and Remark 4.1 -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

local notation "μ[" K "]" => volume.restrict (Body.carrier K)

set_option maxHeartbeats 600000 in
/-- The probability inequality required by analytic_bound. All changes to
the state space or the differences are justified before invoking TY. -/
theorem wass_poisson (hTY : TY.Wasserstein21Remark22.{0,0,0,0})
    {K : Body} {P : Measure K.States} [IsProbabilityMeasure P] {F : K.States → ℝ}
    (hP : K.IsUnitPoisson P) (hF : Measurable F) (hi : MemLp F 2 P)
    (hc : (∫ s, F s ∂P) = 0) (hv : 0 < variance F P)
    (hd : Integrable (fun p => delta K.insertAt F p.1 p.2 ^ 2) ((μ[K]).prod P))
    {m : ℕ} {α : Fin m → Angle} {ε M D A : ℝ} (hε : 0 < ε) (hM : 0 < M) (hD : 0 < D)
    (hA : 0 ≤ A) (hq : K.weightEstimates ε α D)
    (h₁ : ∀ᵐ x ∂μ[K], MemLp (delta K.insertAt F x) 4 P ∧
      lpNorm (delta K.insertAt F x) 4 P ≤ M*K.q ε α x)
    (h₂ : ∀ᵐ p ∂(μ[K]).prod μ[K], MemLp (delta₂ K.insertAt F p.1 p.2) 4 P)
    (hint : FiveIntegrable μ[K] (fun x => lpNorm (delta K.insertAt F x) 4 P)
      (fun x y => lpNorm (delta₂ K.insertAt F x y) 4 P))
    (hfive : fiveExpression μ[K] (fun x => lpNorm (delta K.insertAt F x) 4 P)
      (fun x y => lpNorm (delta₂ K.insertAt F x y) 4 P) ≤ A) :
    TY.wasserstein P (standardized P F) ≤ ENNReal.ofReal
      (A / variance F P + (2*M^3*(ε⁻¹ + D))*m/(variance F P * √(variance F P))) := by
  letI : IsFiniteMeasure μ[K] := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  let f := K.extendScore F
  have he : f ∘ K.counting = F := funext (K.extendScore_counting F)
  have he₁ := K.first_identification_ae P F
  have he₂ := K.second_identification_ae P F
  have hd' : Integrable (fun p => TY.D K.counting f p.1 p.2 ^ 2) ((μ[K]).prod P) := by
    refine hd.congr ?_
    filter_upwards [he₁] with p hp
    exact congrArg (fun z : ℝ => z^2) hp.symm
  have hm (x : Plane) := (measurable_delta K.insertAt F K.insertAt_meas hF).of_uncurry_left (x := x)
  have hm' (x y : Plane) : Measurable (delta₂ K.insertAt F x y) :=
    (measurable_delta K.insertAt _ K.insertAt_meas (hm x)).of_uncurry_left
  have h := TY.unmarked_wass μ[K] P hTY hP.isPoisson (K.extendScore_meas F hF)
    (show MemLp (f ∘ K.counting) 2 P by rwa [he])
    (show (∫ s, (f ∘ K.counting) s ∂P) = 0 by rwa [he]) hd'
    (show 0 < variance (f ∘ K.counting) P by rwa [he])
  rw [show K.extendScore F ∘ K.counting = F from he] at h
  refine h.trans (TY.gamma_bound _ _ _ _ hv hA (by positivity) ?_ ?_)
  · rw [TY.kNumerator_eq (a := fun x => lpNorm (delta K.insertAt F x) 4 P)
      (b := fun x y => lpNorm (delta₂ K.insertAt F x y) 4 P)
      (fun _ => lpNorm_nonneg) (fun _ _ => lpNorm_nonneg) _ _ hint]
    · exact ENNReal.ofReal_le_ofReal hfive
    · filter_upwards [Measure.ae_ae_of_ae_prod he₁, h₁] with x hx hx'
      exact TY.fourthMoment_eq P hx (hm x) hx'.1
    · filter_upwards [Measure.ae_ae_of_ae_prod he₂, h₂] with p hp hp'
      exact TY.fourthMoment_eq P hp (hm' p.1 p.2) hp'
  exact TY.cubic_integral hM hq (Measure.ae_ae_of_ae_prod he₁) h₁

end
end PoissonPolygons.Body
