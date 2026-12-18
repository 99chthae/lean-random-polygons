module
public import PoissonPolygons.Preliminaries.ExtremalOrder
public import PoissonPolygons.Preliminaries.ExtremalRates
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Pardon

theorem poisson_shape (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (hs : Equation14Sharp.{0}) (hTY : TY.Theorem21Remark22.{0,0,0,0}) (K : Body) :
    ∃ a A b B v : ℝ, 0 < a ∧ 0 < A ∧ 0 < b ∧ 0 < B ∧ 2 ≤ v ∧
    ∀ r : ℝ, v ≤ r → ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
    ∀ q : ℝ, K.shapeScale r q → K.shapeEstimates P r q a A b B := by
  obtain ⟨a,A,v,ha,hA,hv,S⟩ := shape_order h9 h14 hs K
  obtain ⟨H,u,hH,_,G⟩ := intro_moments h9 h14
  obtain ⟨c,w,hc,_,L⟩ := poisson_lower h9 h14
  have H9 : Section9.{0} := by
    obtain ⟨d,D,z,hd,hD,hz,J⟩ := h9
    refine ⟨d,D,z,hd,hD,hz,?_⟩
    intro T ht ht' Ω _ P _ η hp X hx
    obtain ⟨he,h⟩ := J T ht ht' Ω P η hp X hx
    exact ⟨he,h.1⟩
  obtain ⟨C,t,hC,_,U⟩ := uniform_berry_esseen H9 hTY
  have hh : 0 < H := by linarith
  refine ⟨a/H,H*A,c/√(H*A),C/√(a/H),max v (max u (max w t)/K.V),by positivity,
    by positivity,by positivity,by positivity,hv.trans (le_max_left _ _),?_⟩
  intro r hr P _ hp q hq
  obtain ⟨hr',hr''⟩ := max_le_iff.mp hr
  obtain ⟨hu,hw'⟩ := max_le_iff.mp ((div_le_iff₀ K.V_pos).mp hr'')
  obtain ⟨hw,ht⟩ := max_le_iff.mp hw'
  have hr₀ : 0 < r := by linarith
  obtain ⟨hq',hν⟩ := S r hr' P hp q hq
  obtain ⟨hν',_,_,_,hm,_⟩ := G K r hr₀ hu P hp
  refine shape_combine hr₀ hq' ha hA hc hC hh hν ?_ hm (L K r hr₀ hw P hp)
    (fun F hF => (U K r hr₀ ht P hp F hF).2)
  exact ⟨div_le_self (zero_le_one.trans hν') hH,
    le_mul_of_one_le_left (zero_le_one.trans hν') hH⟩

theorem binomial_shape (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (hs : Equation14Sharp.{0}) (h12 : Moment2012.{0}) (h39 : Equation39)
    (hTY : TY.Theorem21Remark22.{0,0,0,0}) (K : Body) (hK : K.V = 1) :
    ∃ (a A b B : ℝ) (m : ℕ), 0 < a ∧ 0 < A ∧ 0 < b ∧ 0 < B ∧ 2 ≤ m ∧
    ∀ n : ℕ, m ≤ n → ∀ q : ℝ, K.shapeScale n q →
      K.shapeEstimates (K.binLaw n) n q a A b B := by
  obtain ⟨a,A,v,ha,hA,_,S⟩ := shape_order h9 h14 hs K
  obtain ⟨H,u,hH,_,hu,G⟩ := binomial_moments h9 h14 h12 1
  obtain ⟨c,w,hc,_,L⟩ := binomial_lower_unit h9 h14 h12
  obtain ⟨C,t,hC,_,U⟩ := binomial_estimates h9 h14 h12 hTY (hull_rate h9 h14 h39)
    (fun T hT n => T.poissonLaw_isPoisson hT n)
  have hh : 0 < 2*H := by linarith
  obtain ⟨l,hl⟩ := exists_nat_gt v
  refine ⟨a/(2*H),2*H*A,c/√(2*H*A),C/√(a/(2*H)),max u (max l (max w t)),by positivity,
    by positivity,by positivity,by positivity,hu.trans (le_max_left _ _),?_⟩
  intro n hn q hq
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  obtain ⟨hl',hw'⟩ := max_le_iff.mp hn''
  obtain ⟨hw,ht⟩ := max_le_iff.mp hw'
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  haveI := K.poisson_prob hK n
  have hp := K.poissonLaw_isPoisson hK n
  obtain ⟨hq',hν⟩ := S n (hl.le.trans (Nat.cast_le.mpr hl')) _ hp q hq
  obtain ⟨_,hsize,hν',hg,hN,M⟩ := G n hn' K hK _ hp
  obtain ⟨hy,hv,hx,hz,_⟩ := M _ (Or.inr rfl)
  have hm := (Rate.comparable hH hn₁ hν' hg hy hv hx hz hsize).1
  rw [integral_const_mul] at hm
  refine shape_combine (zero_lt_one.trans_le hn₁) hq' ha hA hc hC hh hν hN hm
    (L n hw K hK) ?_
  intro F hF
  have he := (U n ht K F hF).2.2.1
  have heq : K.iidLaw K.uniformDraw n = K.binLaw n := by
    rw [uniformDraw,K.unit_volume hK,inv_one,one_smul];rfl
  rw [heq] at he
  exact he

end
end PoissonPolygons.Body
