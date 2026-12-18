module
public import PoissonPolygons.Preliminaries.NormalBound
public import PoissonPolygons.Preliminaries.PoissonLaw

/-! # Trauthwein–Yukich, arXiv:2605.23292v1, Theorem 2.1 and Remark 2.2

An explicit external proposition. All nonnegative moment integrals use
extended values, as the statement assumes no fourth moment bounds.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.TY
@[expose] public section

variable {X M Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace M]
  [MeasurableSpace Y] [MeasurableSpace Ω]

/-- Difference by addition of a Dirac mass. This preserves multiplicity. -/
def D (N : Ω → Measure Y) (f : Measure Y → ℝ) (x : Y) (ω : Ω) : ℝ :=
  f (N ω + Measure.dirac x) - f (N ω)

/-- Dₓ(Dᵧ F). -/
def D₂ (N : Ω → Measure Y) (f : Measure Y → ℝ) (x y : Y) (ω : Ω) : ℝ :=
  (f (N ω + Measure.dirac x + Measure.dirac y) - f (N ω + Measure.dirac x)) -
    (f (N ω + Measure.dirac y) - f (N ω))

variable (Q : Measure M) (e : X × M ≃ᵐ Y) (P : Measure Ω)
  (N : Ω → Measure Y) (f : Measure Y → ℝ)

/-- Integrate each fresh mark independently of the process. -/
def firstMoment (n : ℕ) (x : X) : ℝ≥0∞ :=
  ∫⁻ m, ∫⁻ ω, ENNReal.ofReal (|D N f (e (x,m)) ω| ^ n) ∂P ∂Q

def secondFourth (x y : X) : ℝ≥0∞ :=
  ∫⁻ m, ∫⁻ m', ∫⁻ ω, ENNReal.ofReal (|D₂ N f (e (x,m)) (e (y,m')) ω| ^ 4) ∂P ∂Q ∂Q

def wasserstein (F : Ω → ℝ) : ℝ≥0∞ :=
  ⨆ h : {h : ℝ → ℝ // LipschitzWith 1 h},
    ENNReal.ofReal |(∫ ω, h.val (F ω) ∂P) - ∫ z, h.val z ∂gaussianReal 0 1|

variable (ν : Measure X) (U : X → ℝ≥0∞) (W : X → X → ℝ≥0∞)

def γ₀ (F : Ω → ℝ) := ENNReal.ofReal |1 - variance F P|

def γ₁ : ℝ≥0∞ :=
  2 * (∫⁻ x, (∫⁻ y, U y ^ (1/4 : ℝ) * W x y ^ (1/4 : ℝ) ∂ν)^2 ∂ν) ^ (1/2 : ℝ)

def γ₂ : ℝ≥0∞ :=
  2 * (∫⁻ x, (∫⁻ y, W x y ^ (1/2 : ℝ) ∂ν)^2 ∂ν) ^ (1/2 : ℝ)

def γ₃ (T : X → ℝ≥0∞) : ℝ≥0∞ := 2 * ∫⁻ y, T y ∂ν

def γ₄ : ℝ≥0∞ := (4 * ∫⁻ y, U y ∂ν) ^ (1/2 : ℝ)

def γ₅ : ℝ≥0∞ := (8 * ∫⁻ x, ∫⁻ y, W x y ∂ν ∂ν) ^ (1/2 : ℝ)

def γ₆ : ℝ≥0∞ :=
  (32 * ∫⁻ x, ∫⁻ y, W x y ^ (1/2 : ℝ) * U x ^ (1/2 : ℝ) ∂ν ∂ν) ^ (1/2 : ℝ)

def kNumerator := γ₁ ν U W + γ₂ ν W / 2 + γ₄ ν U + γ₅ ν W + γ₆ ν U W

/-- TY v1, pp. 4–5, including both distances and both normalizations.
The coordinates e allow any measurably equivalent realization of X × M.
A function on the counting subspace is represented by arbitrary values off
that subspace. Only its restriction there is required to be measurable. -/
def Theorem21Remark22 : Prop :=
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
    (ENNReal.ofReal (normalDistance P F) ≤
      γ₀ P F + γ₁ ν U W + γ₂ ν W / 2 + γ₄ ν U + γ₅ ν W + γ₆ ν U W) ∧
    (0 < v →
      (wasserstein P (standardized P F) ≤
        ENNReal.ofReal (√(2/π)) * (ENNReal.ofReal v)⁻¹ * γ₁ ν U W +
        ENNReal.ofReal (1 / √(2*π)) * (ENNReal.ofReal v)⁻¹ * γ₂ ν W +
        (ENNReal.ofReal v) ^ (-3/2 : ℝ) * γ₃ ν T) ∧
      ENNReal.ofReal (normalDistance P (standardized P F)) ≤
        kNumerator ν U W / ENNReal.ofReal v)

end
end PoissonPolygons.TY
