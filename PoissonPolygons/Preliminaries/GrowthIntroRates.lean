module
public import PoissonPolygons.Preliminaries.GrowthIntroTransfer
public import PoissonPolygons.Preliminaries.Binomial
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open scoped NNReal Classical symmDiff
open MeasurableSpace Outside
namespace Growth
open Pardon

variable (h9 : Section9Full.{0}) (h14 : Equation14.{0}) (h12 : Moment2012.{0})
  (h39 : Equation39) (hTY : TY.Theorem21Remark22.{0,0,0,0})
  (K : Body) (P : ℝ → Measure K.States)
  (hp : ∀ r : ℝ, 0 < r → IsProbabilityMeasure (P r) ∧
    IsPoisson (P r) K.counting (ENNReal.ofReal r • volume.restrict K.carrier))

def distance (K : Body) (F : K.States → ℝ) (Q : Measure K.States) :=
  normalDistance Q (standardized Q F)

variable {ι : Type} [Preorder ι]

def Rates (K : Body) (Q : ι → Measure K.States) (g : ι → ℝ) : Prop :=
  Comparable (fun i => distance K K.vertices (Q i)) g ∧
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, distance K K.areaMissed (Q i) ≤ A*g i

theorem Rates.trans {K : Body} {Q : ι → Measure K.States} {f g : ι → ℝ}
    (h : Rates K Q f) (hg : Comparable f g) : Rates K Q g := by
  refine ⟨h.1.trans hg,?_⟩
  obtain ⟨A,hA,H⟩ := h.2
  obtain ⟨_,b,_,hb,G⟩ := hg
  refine ⟨A*b,by positivity,?_⟩
  filter_upwards [H,G] with i hi gi
  rw [mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left gi.2.2 hA.le)

theorem Rates.congr {K : Body} {Q : ι → Measure K.States} {f g : ι → ℝ}
    (h : Rates K Q f) (hg : f =ᶠ[atTop] g) : Rates K Q g := by
  obtain ⟨⟨a,b,ha,hb,H⟩,A,hA,G⟩ := h
  refine ⟨⟨a,b,ha,hb,?_⟩,A,hA,?_⟩
  · filter_upwards [H,hg] with i hi gi
    rwa [← gi]
  filter_upwards [G,hg] with i hi gi
  rwa [← gi]

include h9 h14 hTY hp in
theorem poisson_rates :
    (∀ᶠ r in atTop, 0 < mean K (P r)) ∧ Rates K P (fun r => 1/√(mean K (P r))) := by
  obtain ⟨c,C,v,hc,hC,_,D⟩ := poisson_optimal h9 h14 hTY
  obtain ⟨_,u,_,_,U⟩ := intro_moments h9 h14
  have H9 : Section9.{0} := by
    obtain ⟨a,b,z,ha,hb,hz,J⟩ := h9
    refine ⟨a,b,z,ha,hb,hz,?_⟩
    intro T ht ht' Ω _ Q _ η hη X hx
    obtain ⟨he,h⟩ := J T ht ht' Ω Q η hη X hx
    exact ⟨he,h.1⟩
  obtain ⟨A,w,hA,_,W⟩ := uniform_berry_esseen H9 hTY
  have ht : Tendsto (fun r : ℝ => r*K.V) atTop atTop := tendsto_id.atTop_mul_const K.V_pos
  have hm : ∀ᶠ r in atTop, 0 < mean K (P r) := by
    filter_upwards [ht.eventually (eventually_ge_atTop u),eventually_gt_atTop 0] with r hr h₀
    obtain ⟨hP,hQ⟩ := hp r h₀
    exact zero_lt_one.trans_le (U K r h₀ hr _ hQ).1
  refine ⟨hm,⟨c,C,hc,hC,?_⟩,A,hA,?_⟩
  · filter_upwards [ht.eventually (eventually_ge_atTop v),eventually_gt_atTop 0,hm] with r hr h₀ hm'
    obtain ⟨hP,hQ⟩ := hp r h₀
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
    exact ⟨by positivity,D K r h₀ hr _ hQ⟩
  filter_upwards [ht.eventually (eventually_ge_atTop w),eventually_gt_atTop 0] with r hr h₀
  obtain ⟨hP,hQ⟩ := hp r h₀
  rw [← mul_div_assoc,mul_one]
  exact (W K r h₀ hr _ hQ _ (Or.inr rfl)).2

include h9 h14 hTY h12 h39 in
theorem bin_rates :
    (∀ᶠ n in atTop, 0 < binMean K n) ∧ Rates K (bin K) (fun n => 1/√(binMean K n)) := by
  obtain ⟨c,C,v,hc,hC,_,D⟩ := binomial_optimal h9 h14 h12 h39 hTY
  obtain ⟨A,w,hA,_,W⟩ := corollary1_2 h9 h14 h12 hTY h39
  have hm : ∀ᶠ n in atTop, 0 < binMean K n := by
    filter_upwards [eventually_ge_atTop w] with n hn
    exact (W n hn K _ (Or.inr rfl)).1
  refine ⟨hm,⟨c,C,hc,hC,?_⟩,A,hA,?_⟩
  · filter_upwards [eventually_ge_atTop v,hm] with n hn hm'
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
    exact ⟨by positivity,D n hn K⟩
  filter_upwards [eventually_ge_atTop w] with n hn
  rw [← mul_div_assoc,mul_one]
  exact (W n hn K _ (Or.inr rfl)).2.2.1

end Growth
end
end PoissonPolygons.Body
