module
public import PoissonPolygons.Preliminaries.IntroRates
public import PoissonPolygons.Preliminaries.RateBin
public import PoissonPolygons.Preliminaries.HullBound
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Pardon

theorem poisson_optimal (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (hTY : TY.Theorem21Remark22.{0,0,0,0}) :
    ∃ c C v : ℝ, 0 < c ∧ 0 < C ∧ 0 < v ∧ ∀ (K : Body) (r : ℝ), 0 < r → v ≤ r*K.V →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
    let ν := ∫ s, K.vertices s ∂P
    normalDistance P (standardized P K.vertices) ∈ Icc (c/√ν) (C/√ν) := by
  obtain ⟨c,v,hc,hv,L⟩ := poisson_lower h9 h14
  have H : Pardon.Section9.{0} := by
    obtain ⟨c,C,v,hc,hC,hv,G⟩ := h9
    refine ⟨c,C,v,hc,hC,hv,?_⟩
    intro S hs hs' Ω _ P _ η hp X hx
    obtain ⟨he,ha⟩ := G S hs hs' Ω P η hp X hx
    exact ⟨he,ha.1⟩
  obtain ⟨C,V,hC,hV,U⟩ := uniform_berry_esseen H hTY
  refine ⟨c,C,max v V,hc,hC,hv.trans_le (le_max_left _ _),?_⟩
  intro K r hr ha P _ hp
  obtain ⟨ha',ha''⟩ := max_le_iff.mp ha
  exact ⟨L K r hr ha' P hp,(U K r hr ha'' P hp _ (Or.inl rfl)).2⟩

theorem binomial_optimal (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (h12 : Moment2012.{0}) (h39 : Equation39) (hTY : TY.Theorem21Remark22.{0,0,0,0}) :
    ∃ (c C : ℝ) (m : ℕ), 0 < c ∧ 0 < C ∧ 2 ≤ m ∧
    ∀ n : ℕ, m ≤ n → ∀ K : Body,
    let P := K.iidLaw K.uniformDraw n
    let ν := ∫ s, K.vertices s ∂P
    normalDistance P (standardized P K.vertices) ∈ Icc (c/√ν) (C/√ν) := by
  obtain ⟨c,m,hc,hm,L⟩ := binomial_lower h9 h14 h12
  obtain ⟨C,M,hC,_,U⟩ := binomial_estimates h9 h14 h12 hTY (hull_rate h9 h14 h39)
    (fun K hV n => K.poissonLaw_isPoisson hV n)
  refine ⟨c,C,max m M,hc,hC,hm.trans (le_max_left _ _),?_⟩
  intro n hn K
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  exact ⟨L n hn' K,(U n hn'' K _ (Or.inl rfl)).2.2.1⟩
end
end PoissonPolygons.Body
