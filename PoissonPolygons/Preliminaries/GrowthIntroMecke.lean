module
public import PoissonPolygons.Preliminaries.GrowthIntroSandwich
public import PoissonPolygons.Preliminaries.EfronPoisson
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open scoped NNReal Classical symmDiff
open MeasurableSpace Outside
namespace Growth
open Pardon

theorem mecke_compare (K : Body) (hv : K.V = 1) {r t : ℝ} (hr : 0 ≤ r)
    (ht : r ≤ t) (hd : t ≤ 2*r) {P Q : Measure K.States}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier))
    (hq : IsPoisson Q K.counting (ENNReal.ofReal t • volume.restrict K.carrier)) :
    (∫ s, K.vertices s ∂Q) ≤ 2 * ∫ s, K.vertices s ∂P := by
  let a : ℝ≥0 := ⟨r,hr⟩
  let b : ℝ≥0 := ⟨t,hr.trans ht⟩
  haveI := K.uniform_prob hv
  rw [unique K hv hr hp (K.real_poisson hv a),
    unique K hv (hr.trans ht) hq (K.real_poisson hv b),K.mecke hv b,K.mecke hv a,← mul_assoc]
  exact mul_le_mul hd (K.missed_antitone hv (show a ≤ b from ht))
    (integral_nonneg (fun s => (K.missed_bounds s).1)) (by positivity)

theorem sandwich_mecke (h9 : Section9Full.{0}) (h14 : Equation14.{0}) (h12 : Moment2012.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ K : Body, K.V = 1 →
      ∀ (P : Measure K.States) [IsProbabilityMeasure P],
      IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
      (∫ s, K.vertices s ∂P) ∈ Icc ((∫ s, K.vertices s ∂K.binLaw ⌈r⌉₊) / C)
        (C * ∫ s, K.vertices s ∂K.binLaw ⌊r⌋₊) := by
  obtain ⟨C,m,hC,_,_,G⟩ := binomial_moments h9 h14 h12 1
  have hc : 0 < C := by linarith
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (m:ℝ),eventually_ge_atTop 2] with r hr h₀
  intro K hv P _ hp
  have hr' := (Nat.cast_nonneg m).trans hr
  let i := ⌊r⌋₊
  let j := ⌈r⌉₊
  haveI := K.poisson_prob hv i
  haveI := K.poisson_prob hv j
  have hi := K.poissonLaw_isPoisson hv i
  have hj := K.poissonLaw_isPoisson hv j
  obtain ⟨_,_,_,_,hI,_⟩ := G i (Nat.le_floor hr) K hv _ hi
  obtain ⟨_,_,_,_,hJ,_⟩ := G j (Nat.cast_le.mp (hr.trans (Nat.le_ceil _))) K hv _ hj
  have hL := mecke_compare K hv (Nat.cast_nonneg i) (Nat.floor_le hr')
    (by linarith [Nat.lt_floor_add_one r]) hi hp
  have hT := mecke_compare K hv hr' (Nat.le_ceil r)
    (by linarith [Nat.ceil_lt_add_one hr']) hp hj
  constructor
  · rw [div_le_iff₀ (by positivity)]
    exact hJ.2.trans ((mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq (by ring))
  · have hh := (div_le_iff₀ (by positivity : 0 < 2*C)).mp hI.1
    exact hL.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end Growth
end
end PoissonPolygons.Body
