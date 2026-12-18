module
public import PoissonPolygons.Preliminaries.Sample
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} (X : Fin n → Ω → Plane)

def cloud (ω : Ω) : K.States := K.sample n (fun i => X i ω)

theorem cloud_meas (hm : ∀ i, Measurable (X i)) : Measurable (K.cloud X) :=
  (K.sample_meas n).comp (measurable_pi_lambda _ hm)

omit [IsProbabilityMeasure P] in
theorem cloud_pts (hm : ∀ i, Measurable (X i)) (hu : ∀ i, P.map (X i) = K.uniformDraw) :
    ∀ᵐ ω ∂P, ((K.cloud X ω).val.pts : Set Plane) = range (fun i => X i ω) := by
  have h : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ K.carrier := by
    rw [ae_all_iff]
    intro i
    apply (ae_map_iff (hm i).aemeasurable K.compact.measurableSet).mp
    rw [hu i]
    exact Measure.ae_smul_measure (ae_restrict_mem K.compact.measurableSet) _
  exact h.mono (fun ω hw => K.sample_pts _ hw)

theorem cloud_law (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hu : ∀ i, P.map (X i) = K.uniformDraw) :
    P.map (K.cloud X) = K.iidLaw K.uniformDraw n := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hi
  simp_rw [hu] at h
  rw [← K.sample_map,← h,Measure.map_map (K.sample_meas n) (measurable_pi_lambda _ hm)]
  rfl
end
end PoissonPolygons.Body
