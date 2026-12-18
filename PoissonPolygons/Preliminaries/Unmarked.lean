module
public import PoissonPolygons.Preliminaries.Gamma

/-! # The singleton-mark specialization of Trauthwein–Yukich -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.TY
@[expose] public section
open Body

universe u v
variable {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω]
  (ν : Measure X) [SigmaFinite ν] (P : Measure Ω) [IsProbabilityMeasure P]

theorem unmarked_intensity :
    (ν.prod (Measure.dirac (PUnit.unit : Unit))).map MeasurableEquiv.prodPUnit = ν := by
  rw [Measure.prod_dirac, Measure.map_map MeasurableEquiv.prodPUnit.measurable
    (show Measurable (fun x : X => (x,())) from measurable_id.prodMk measurable_const)]
  exact Measure.map_id

def fourthMoment (g : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (|g ω| ^ 4) ∂P

theorem unmarked (hTY : Theorem21Remark22.{u,0,u,v})
    {N : Ω → Measure X} {f : Measure X → ℝ}
    (hN : IsPoisson P N ν) (hf : Measurable f) (hi : MemLp (f ∘ N) 2 P)
    (hc : (∫ ω, f (N ω) ∂P) = 0)
    (hd : Integrable (fun p => D N f p.1 p.2 ^ 2) (ν.prod P))
    (hv : 0 < variance (f ∘ N) P) :
    ENNReal.ofReal (normalDistance P (standardized P (f ∘ N))) ≤
      kNumerator ν (fun x => fourthMoment P (D N f x)) (fun x y => fourthMoment P (D₂ N f x y)) /
      ENNReal.ofReal (variance (f ∘ N) P) := by
  have H := hTY X Unit X Ω ν (Measure.dirac ()) MeasurableEquiv.prodPUnit P N f
  dsimp only at H
  rw [unmarked_intensity] at H
  have hK := ((H hN (hf.comp measurable_subtype_coe) hi hc hd).2.2 hv).2
  unfold firstMoment secondFourth at hK
  simpa only [lintegral_dirac] using hK

omit [IsProbabilityMeasure P] in
theorem fourthMoment_eq {g h : Ω → ℝ} (he : g =ᵐ[P] h)
    (hm : Measurable h) (hi : MemLp h 4 P) :
    fourthMoment P g = ENNReal.ofReal (lpNorm h 4 P ^ 4) := by
  have hh : MemLp h (↑(4 : ℕ)) P := by simpa using hi
  have h' : Integrable (fun ω => |h ω| ^ 4) P := by
    simpa only [Real.norm_eq_abs] using hh.integrable_norm_pow (by decide)
  rw [← fourth_eq P hm, fourth, ofReal_integral_eq_lintegral_ofReal h'
    (Filter.Eventually.of_forall fun _ => by exact pow_nonneg (abs_nonneg _) _)]
  refine lintegral_congr_ae ?_
  filter_upwards [he] with ω hω
  rw [hω]

/-- Apply the singleton-mark theorem and pass from extended fourth moments to
the real expression used in the five-integral calculation. -/
theorem unmarked_real (hTY : Theorem21Remark22.{u,0,u,v})
    {N : Ω → Measure X} {f : Measure X → ℝ} {a : X → ℝ} {b : X → X → ℝ}
    (hN : IsPoisson P N ν) (hf : Measurable f) (hi : MemLp (f ∘ N) 2 P)
    (hc : (∫ ω, f (N ω) ∂P) = 0)
    (hd : Integrable (fun p => D N f p.1 p.2 ^ 2) (ν.prod P))
    (hv : 0 < variance (f ∘ N) P)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x y, 0 ≤ b x y)
    (hu : ∀ᵐ x ∂ν, fourthMoment P (D N f x) = ENNReal.ofReal (a x^4))
    (hw : ∀ᵐ p ∂ν.prod ν, fourthMoment P (D₂ N f p.1 p.2) = ENNReal.ofReal (b p.1 p.2 ^ 4))
    (hfive : FiveIntegrable ν a b) :
    normalDistance P (standardized P (f ∘ N)) ≤ fiveExpression ν a b / variance (f ∘ N) P := by
  have h := unmarked ν P hTY hN hf hi hc hd hv
  rw [kNumerator_eq ha hb hu hw hfive, ← ENNReal.ofReal_div_of_pos hv] at h
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (by unfold fiveExpression; positivity) hv.le)).mp h

end
end PoissonPolygons.TY
