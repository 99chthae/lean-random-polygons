module
public import PoissonPolygons.Preliminaries.Unmarked
public import PoissonPolygons.Preliminaries.SimplePoisson

/-! # The Poisson step and Proposition 3.3 -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

local notation "μ[" K "]" => volume.restrict (Body.carrier K)

set_option maxHeartbeats 600000 in
/-- The probability inequality required by analytic_bound. All changes to
the state space or the differences are justified before invoking TY. -/
theorem normal_poisson (hTY : TY.Theorem21Remark22.{0,0,0,0})
    {K : Body} {P : Measure K.States} [IsProbabilityMeasure P] {F : K.States → ℝ}
    (hP : K.IsUnitPoisson P) (hF : Measurable F) (hi : MemLp F 2 P)
    (hc : (∫ s, F s ∂P) = 0) (hv : 0 < variance F P)
    (hd : Integrable (fun p => delta K.insertAt F p.1 p.2 ^ 2) ((μ[K]).prod P))
    (h₁ : ∀ᵐ x ∂μ[K], MemLp (delta K.insertAt F x) 4 P)
    (h₂ : ∀ᵐ p ∂(μ[K]).prod μ[K], MemLp (delta₂ K.insertAt F p.1 p.2) 4 P)
    (hint : FiveIntegrable μ[K] (fun x => lpNorm (delta K.insertAt F x) 4 P)
      (fun x y => lpNorm (delta₂ K.insertAt F x y) 4 P)) :
    normalDistance P (standardized P F) ≤ rawNumerator P K K.insertAt F / variance F P := by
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
  rw [numerator_eq P K K.insertAt F K.insertAt_meas hF hint]
  have h := TY.unmarked_real μ[K] P hTY hP.isPoisson (K.extendScore_meas F hF)
    (show MemLp (f ∘ K.counting) 2 P by rwa [he])
    (show (∫ s, (f ∘ K.counting) s ∂P) = 0 by rwa [he]) hd'
    (show 0 < variance (f ∘ K.counting) P by rwa [he])
    (a := fun x => lpNorm (delta K.insertAt F x) 4 P)
    (b := fun x y => lpNorm (delta₂ K.insertAt F x y) 4 P)
    (fun _ => lpNorm_nonneg) (fun _ _ => lpNorm_nonneg)
    (by
      filter_upwards [Measure.ae_ae_of_ae_prod he₁, h₁] with x hx hx'
      exact TY.fourthMoment_eq P hx (hm x) hx')
    (by
      filter_upwards [Measure.ae_ae_of_ae_prod he₂, h₂] with p hp hp'
      exact TY.fourthMoment_eq P hp (hm' p.1 p.2) hp') hint
  rw [show K.extendScore F ∘ K.counting = F from he] at h
  exact h

/-- Proposition 3.3, uniform in the body and in all admissible divisions.
The weight exponent ε is fixed beforehand by Lemma 3.1. -/
theorem proposition3_3 (h52 : Pardon.Equation52) (h74 : Pardon.Lemma74)
    (hTY : TY.Theorem21Remark22.{0,0,0,0})
    {ε M : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Body) (hv : 2 ≤ T.V) (d : T.Division hv)
      (ν : Measure T.States) [IsProbabilityMeasure ν] (H : Fin d.m → T.States → ℝ),
      let α := fun i : Fin d.m => (d.a i.val : Angle)
      T.IsUnitPoisson ν → (∀ i, Measurable (H i)) → (∀ i, MemLp (H i) 2 ν) →
      T.FirstBounds T.insertAt H ν ε M α → T.SecondBounds T.insertAt H ν ε M α →
      let S := ∑ i, H i
      0 < variance S ν →
      normalDistance ν (standardized ν S) ≤ C * √(d.m : ℝ) / variance S ν := by
  obtain ⟨C,hC,h⟩ := analytic_bound h52 h74 he he' hm
  obtain ⟨_,_,hr⟩ := proposition3_3_reduction h52 h74 he he' hm
  refine ⟨C,hC,?_⟩
  intro T hv d ν _ H α hP hH hi h₁ h₂ S hV
  refine h T hv d ν H hH hi h₁ h₂ hV ?_
  obtain ⟨hf,hf₂,hf₀,ha,hb,hd,_,_,_,_,hint,_⟩ :=
    hr T hv d T.States ν T.insertAt H T.insertAt_meas hH hi h₁ h₂
  have hs : Measurable S := by
    simpa only [S, ← Finset.sum_apply] using Finset.measurable_sum Finset.univ (fun i _ => hH i)
  have hp : 0 < variance (centered ν S) ν := by
    rwa [show variance (centered ν S) ν = variance S ν from
      variance_sub_const hs.aestronglyMeasurable _]
  exact normal_poisson hTY hP hf hf₂ hf₀ hp hd
    (ha.mono fun _ hx => hx.1) (hb.mono fun _ hx => hx.1) hint

end
end PoissonPolygons.Body
