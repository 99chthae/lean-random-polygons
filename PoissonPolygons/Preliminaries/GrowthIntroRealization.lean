module
public import PoissonPolygons.Preliminaries.GrowthIntroStable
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

variable {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ t ∈ Ioo 0 δ, 0 < h t) (hd : ContDiffOn ℝ 1 h (Ioo 0 δ))
    (hm : ∃ ε : ℝ, 0 < ε ∧ MonotoneOn (tube h) (Ioo 0 ε))
    (hl : Tendsto (fun t => tube h t / t) (𝓝[>] 0) atTop)
include hδ hh hd hm hl

/-- Absorb the fixed volume and the Efron shift by one. -/
theorem shifted {v : ℝ} (hv : 0 < v) :
    Comparable (fun n : ℕ => (n:ℝ)/v * h (v/(n-1:ℝ))) (fun n => growth h n) := by
  let u := fun n : ℕ => ((n:ℝ)-1)/v
  have he : Comparable u (fun n => (n:ℝ)) := by
    refine ⟨1/(2*v),1/v,by positivity,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold u
    refine ⟨by linarith,?_,?_⟩ <;> field_simp <;> linarith
  have ht := growth_compare hδ hh hd hm hl he tendsto_natCast_atTop_atTop
  have H := ht
  obtain ⟨_,_,hA,_,G⟩ := H
  refine Comparable.trans ?_ ht
  refine ⟨1,2,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 2,G] with n hn hi
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : 0 < u n := div_pos (by linarith) hv
  have hh' : 0 < growth h (u n) := (mul_pos hA hi.1).trans_le hi.2.1
  refine ⟨hh',?_⟩
  unfold growth at hh' ⊢
  have hp := pos_of_mul_pos_right hh' hu.le
  simp only [u,inv_div,one_mul,← mul_assoc] at hp ⊢
  exact ⟨mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hv.le) hp.le,
    mul_le_mul_of_nonneg_right (by rw [← mul_div_assoc];gcongr;linarith) hp.le⟩

include h9 h14 h12 h39 hTY hp in
theorem deficit_rates (hb : Comparable (binMean K)
    (fun n : ℕ => (n:ℝ)/K.V * h (K.V/(n-1:ℝ)))) :
    Comparable (fun r => mean K (P r)) (growth h) ∧
    Rates K P (fun r => 1/√(growth h r)) ∧
    Rates K (bin K) (fun n => 1/√(growth h n)) :=
  prescribed h9 h14 h12 h39 hTY K P hp (growth_stable hδ hh hd hm hl K.V_pos)
    (hb.trans (shifted hδ hh hd hm hl K.V_pos))

end Growth
end
end PoissonPolygons.Body
