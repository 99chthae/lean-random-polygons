module
public import PoissonPolygons.Preliminaries.GrowthIntroLikelihood
public import PoissonPolygons.Preliminaries.IntroOptimal
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open scoped NNReal Classical symmDiff
open MeasurableSpace Outside
namespace Growth
open Pardon

theorem sandwich (h9 : Section9Full.{0}) (h14 : Equation14.{0}) (h12 : Moment2012.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ K : Body, K.V = 1 →
      ∀ (P : Measure K.States) [IsProbabilityMeasure P],
      IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
      (∫ s, K.vertices s ∂P) ∈ Icc ((∫ s, K.vertices s ∂K.binLaw ⌊r⌋₊) / C)
        (C * ∫ s, K.vertices s ∂K.binLaw ⌈r⌉₊) := by
  obtain ⟨C,m,hC,_,_,G⟩ := binomial_moments h9 h14 h12 1
  obtain ⟨_,r₀,_,_,H⟩ := poisson_moments h9 h14
  have hc : 0 < C := by linarith
  refine ⟨2*C*exp 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (m:ℝ),eventually_ge_atTop r₀] with r hr h₀
  intro K hv P _ hp
  have hr' := (Nat.cast_nonneg m).trans hr
  let i := ⌊r⌋₊
  let j := ⌈r⌉₊
  haveI := K.poisson_prob hv i
  haveI := K.poisson_prob hv j
  have hi := K.poissonLaw_isPoisson hv i
  have hj := K.poissonLaw_isPoisson hv j
  obtain ⟨_,_,_,_,hI,_⟩ := G i (Nat.le_floor hr) K hv _ hi
  obtain ⟨_,_,hJ,_,hU,_⟩ := G j (Nat.cast_le.mp (hr.trans (Nat.le_ceil _))) K hv _ hj
  have hL := mean_le K hv (Nat.cast_nonneg i) (Nat.floor_le hr') (Nat.lt_floor_add_one r).le
    hi hp (zero_lt_one.trans_le (H K hv r h₀ P hp).1)
  have hT := mean_le K hv hr' (Nat.le_ceil r) (Nat.ceil_lt_add_one hr').le hp hj
    (zero_lt_one.trans_le hJ)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    exact hI.2.trans ((mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (by ring))
  · have hh := (div_le_iff₀ (by positivity : 0 < 2*C)).mp hU.1
    exact hT.trans ((mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq (by ring))

end Growth
end
end PoissonPolygons.Body
