module
public import PoissonPolygons.Preliminaries.IndepKeep
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

/-- Start with a deterministic empty configuration. -/
def blank : K.States := ⟨(∅ : Finset Plane),by
  change ((∅ : Finset Plane) : Set Plane) ⊆ K.carrier
  simp⟩

def draw (μ : Measure Plane) (P : Measure K.States) :=
  (μ.prod P).map (Function.uncurry K.insertAt)

instance draw_prob (μ : Measure Plane) (P : Measure K.States)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] : IsProbabilityMeasure (K.draw μ P) :=
  Measure.isProbabilityMeasure_map K.insertAt_meas.aemeasurable

def repeatDraw (μ : Measure Plane) : ℕ → Measure K.States → Measure K.States
  | 0, P => P
  | n+1, P => K.draw μ (repeatDraw μ n P)

instance repeat_prob (μ : Measure Plane) (n : ℕ) (P : Measure K.States)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] : IsProbabilityMeasure (K.repeatDraw μ n P) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure P›
  | succ n ih =>
    rw [repeatDraw]
    infer_instance

/-- Law of the configuration obtained by inserting n independent draws from μ. -/
def iidLaw (μ : Measure Plane) (n : ℕ) := K.repeatDraw μ n (Measure.dirac K.blank)

instance iid_prob (μ : Measure Plane) (n : ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (K.iidLaw μ n) := by unfold iidLaw; infer_instance

/-- Uniform law on K, for unit area. -/
def binLaw (n : ℕ) := K.iidLaw (volume.restrict K.carrier) n

theorem unit_volume (h : K.V = 1) : volume K.carrier = 1 := by
  simpa [Measure.real] using (ENNReal.ofReal_toReal K.compact.measure_ne_top).symm.trans
    (congrArg ENNReal.ofReal h)

theorem uniform_prob (h : K.V = 1) : IsProbabilityMeasure (volume.restrict K.carrier) :=
  ⟨by rw [Measure.restrict_apply_univ,K.unit_volume h]⟩

theorem bin_prob (h : K.V = 1) (n : ℕ) : IsProbabilityMeasure (K.binLaw n) := by
  letI := K.uniform_prob h
  unfold binLaw
  infer_instance

def poissonLaw (n : ℕ) := Measure.sum fun k => poissonPMF n k • K.binLaw k

theorem poisson_prob (h : K.V = 1) (n : ℕ) : IsProbabilityMeasure (K.poissonLaw n) := by
  haveI := K.bin_prob h
  constructor
  rw [poissonLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp [Measure.smul_apply]
end
end PoissonPolygons.Body
