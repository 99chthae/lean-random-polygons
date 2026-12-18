module
public import PoissonPolygons.Preliminaries.MainScaling
public import PoissonPolygons.Preliminaries.GeneralPosition
public import PoissonPolygons.Preliminaries.Arrival
public import PardonAudit.Consequences

/-! # The uniform Berry–Esseen theorem for Poisson random polygons

The geometric estimates and difference bounds are proved in the project.
The remaining literature premises concern the comparison of moments
and the Poisson normal approximation inequality.
-/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace PoissonPolygons.Body
public section

theorem local_process_facts : LocalProcessFacts :=
  fun _ _ _ hp => ⟨hp.arrivalLaw,hp.general_position⟩

/-- Lemma 3.1. The constants are simultaneous for both local scores, even
allowing different choices of score on different intervals. -/
theorem lemma3_1 :
    ∃ ε M : ℝ, ε ∈ Ioo (0:ℝ) 1 ∧ 0 < M ∧
      ∀ (K : Body) (hv : 2 ≤ K.V) (d : K.Division hv)
        (P : Measure K.States) [IsProbabilityMeasure P],
      K.IsUnitPoisson P →
      ∀ F : Fin d.m → K.States → ℝ, (∀ i, F i = d.N i ∨ F i = d.A i) →
      let α := fun i : Fin d.m => (d.a i.val : Angle)
      K.FirstBounds K.insertAt F P ε M α ∧ K.SecondBounds K.insertAt F P ε M α := by
  obtain ⟨ε,M,he,hm,H⟩ := Division.lemma3_1_reduction Pardon.lemma21_depth_homothety
  exact ⟨ε,M,he,hm,fun K hv d P _ hp =>
    H K hv d P hp hp.arrivalLaw hp.full_ae hp.proj_inj⟩

/-- Proposition 3.3, with both overlap estimates proved in PardonAudit. -/
theorem proposition3_3_verified
    (hTY : TY.Theorem21Remark22.{0,0,0,0})
    {ε M : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Body) (hv : 2 ≤ T.V) (d : T.Division hv)
      (ν : Measure T.States) [IsProbabilityMeasure ν] (H : Fin d.m → T.States → ℝ),
      let α := fun i : Fin d.m => (d.a i.val : Angle)
      T.IsUnitPoisson ν → (∀ i, Measurable (H i)) → (∀ i, MemLp (H i) 2 ν) →
      T.FirstBounds T.insertAt H ν ε M α → T.SecondBounds T.insertAt H ν ε M α →
      let S := ∑ i, H i
      0 < variance S ν →
      normalDistance ν (standardized ν S) ≤ C * √(d.m : ℝ) / variance S ν :=
  proposition3_3 Pardon.equation52 Pardon.lemma74 hTY he he' hm

/-- Theorem 1.1 at unit intensity. -/
theorem unit_berry_esseen
    (h9 : Pardon.Section9.{0})
    (hTY : TY.Theorem21Remark22.{0,0,0,0}) : UnitRate :=
  main_unit_reduction Pardon.lemma21_depth_homothety Pardon.equation52 Pardon.lemma74
    h9 hTY local_process_facts

/-- Theorem 1.1. The two premises are the estimates from Pardon (2011),
Section 9, and the authorized Trauthwein–Yukich preprint input. -/
theorem uniform_berry_esseen
    (h9 : Pardon.Section9.{0})
    (hTY : TY.Theorem21Remark22.{0,0,0,0}) :
    ∃ C V₀ : ℝ, 0 < C ∧ 0 < V₀ ∧ ∀ (K : Body) (r : ℝ), 0 < r → V₀ ≤ r*K.V →
      ∀ (P : Measure K.States) [IsProbabilityMeasure P],
      IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
      ∀ F : K.States → ℝ, F = K.vertices ∨ F = K.areaMissed →
        0 < variance F P ∧ normalDistance P (standardized P F) ≤
          C / √(∫ s, K.vertices s ∂P) :=
  main_scaling Pardon.equation52 (unit_berry_esseen h9 hTY)

end
end PoissonPolygons.Body
