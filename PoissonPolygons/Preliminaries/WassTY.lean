module
public import PoissonPolygons.Preliminaries.Unmarked
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.TY
@[expose] public section
open Body

/-- Both Wasserstein assertions only, TY v1 Theorem 2.1 and Remark 2.2. -/
def Wasserstein21Remark22 : Prop :=
  ∀ (X M Y Ω : Type*) [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace Y]
    [MeasurableSpace Ω] (ν : Measure X) [SigmaFinite ν] (Q : Measure M)
    [IsProbabilityMeasure Q] (e : X × M ≃ᵐ Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Measure Y) (f : Measure Y → ℝ),
    let intensity := (ν.prod Q).map e
    let F := f ∘ N
    let v := variance F P
    let U := firstMoment Q e P N f 4
    let W := secondFourth Q e P N f
    let T := firstMoment Q e P N f 3
    IsPoisson P N intensity →
    Measurable (fun m : {m : Measure Y // IsCounting m} => f m.val) →
    MemLp F 2 P → (∫ ω, F ω ∂P) = 0 →
    Integrable (fun p => D N f p.1 p.2 ^ 2) (intensity.prod P) →
    (wasserstein P F ≤ ENNReal.ofReal (√(2/π)) * γ₀ P F +
      ENNReal.ofReal (√(2/π)) * γ₁ ν U W +
      ENNReal.ofReal (1 / √(2*π)) * γ₂ ν W + γ₃ ν T) ∧
    (0 < v →
      wasserstein P (standardized P F) ≤
        ENNReal.ofReal (√(2/π)) * (ENNReal.ofReal v)⁻¹ * γ₁ ν U W +
        ENNReal.ofReal (1 / √(2*π)) * (ENNReal.ofReal v)⁻¹ * γ₂ ν W +
        (ENNReal.ofReal v) ^ (-3/2 : ℝ) * γ₃ ν T)

universe a b c d
theorem Wasserstein21Remark22.of_joint (h : Theorem21Remark22.{a,b,c,d}) :
    Wasserstein21Remark22.{a,b,c,d} := by
  intro X M Y Ω _ _ _ _ ν _ Q _ e P _ N f intensity F v U W T hP hf hi hc hd
  have H := h X M Y Ω ν Q e P N f hP hf hi hc hd
  exact ⟨H.1,fun hv => (H.2.2 hv).1⟩

universe u v
variable {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω]
  (ν : Measure X) [SigmaFinite ν] (P : Measure Ω) [IsProbabilityMeasure P]

def thirdMoment (g : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (|g ω| ^ 3) ∂P

theorem unmarked_wass (hTY : Wasserstein21Remark22.{u,0,u,v})
    {N : Ω → Measure X} {f : Measure X → ℝ}
    (hN : IsPoisson P N ν) (hf : Measurable f) (hi : MemLp (f ∘ N) 2 P)
    (hc : (∫ ω, f (N ω) ∂P) = 0)
    (hd : Integrable (fun p => D N f p.1 p.2 ^ 2) (ν.prod P))
    (hv : 0 < variance (f ∘ N) P) :
    let U := fun x => fourthMoment P (D N f x)
    let W := fun x y => fourthMoment P (D₂ N f x y)
    let T := fun x => thirdMoment P (D N f x)
    let v := ENNReal.ofReal (variance (f ∘ N) P)
    wasserstein P (standardized P (f ∘ N)) ≤
      ENNReal.ofReal (√(2/π)) * v⁻¹ * γ₁ ν U W +
      ENNReal.ofReal (1 / √(2*π)) * v⁻¹ * γ₂ ν W + v ^ (-3/2 : ℝ) * γ₃ ν T := by
  have H := hTY X Unit X Ω ν (Measure.dirac ()) MeasurableEquiv.prodPUnit P N f
  dsimp only at H
  rw [unmarked_intensity] at H
  have h := (H hN (hf.comp measurable_subtype_coe) hi hc hd).2 hv
  unfold firstMoment secondFourth at h
  simpa only [lintegral_dirac] using h

end
end PoissonPolygons.TY
