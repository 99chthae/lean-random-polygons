module
public import PoissonPolygons.Preliminaries.GrowthIntroRealization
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

theorem efron_body (n : ℕ) :
    binMean K (n+1) = ((n:ℝ)+1)/K.V * ∫ s, K.areaMissed s ∂bin K n := by
  let h := inv_pos.mpr K.V_pos
  let J := K.scaled h
  have hV : J.V = 1 := (K.scaled_volume h).trans (inv_mul_cancel₀ K.V_pos.ne')
  have ht := K.scaleState_meas h
  have he (m : ℕ) : J.binLaw m = (bin K m).map (K.scaleState h) := by
    have e : J.uniformDraw = volume.restrict J.carrier := by
      rw [uniformDraw,J.unit_volume hV,inv_one,one_smul]
    unfold bin
    rw [K.iid_scale h,K.uniform_scale h,e]
    rfl
  have hv := J.efron hV n
  rw [he,he,integral_map ht.aemeasurable J.statistics_measurable.1.aestronglyMeasurable,
    integral_map ht.aemeasurable J.statistics_measurable.2.aestronglyMeasurable] at hv
  change (∫ s, (K.scaled h).vertices (K.scaleState h s) ∂bin K (n+1)) =
    _ * (∫ s, (K.scaled h).areaMissed (K.scaleState h s) ∂bin K n) at hv
  simp_rw [K.scaleState_vertices h,K.scaleState_area h,integral_const_mul] at hv
  unfold binMean mean
  rw [hv,div_eq_mul_inv,mul_assoc]

theorem efron_order {h : ℝ → ℝ}
    (hb : Comparable (fun n => ∫ s, K.areaMissed s ∂bin K n)
      (fun n => h (K.V/(n:ℝ)))) :
    Comparable (binMean K) (fun n : ℕ => (n:ℝ)/K.V * h (K.V/(n-1:ℝ))) := by
  obtain ⟨a,b,ha,hb,H⟩ := hb
  obtain ⟨m,hm⟩ := eventually_atTop.1 H
  refine ⟨a,b,ha,hb,eventually_atTop.2 ⟨m+1,?_⟩⟩
  rintro (_|n) hn
  · omega
  obtain ⟨hp,hl,hu⟩ := hm n (by omega)
  simp only [efron_body,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have hv := K.V_pos
  have hq : 0 < ((n:ℝ)+1)/K.V := by positivity
  rw [mul_left_comm a,mul_left_comm b]
  exact ⟨mul_pos hq hp,mul_le_mul_of_nonneg_left hl hq.le,mul_le_mul_of_nonneg_left hu hq.le⟩

include h9 h14 h12 h39 hTY hp in
theorem deficit_area_rates {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ t ∈ Ioo 0 δ, 0 < h t) (hd : ContDiffOn ℝ 1 h (Ioo 0 δ))
    (hm : ∃ ε : ℝ, 0 < ε ∧ MonotoneOn (tube h) (Ioo 0 ε))
    (hl : Tendsto (fun t => tube h t / t) (𝓝[>] 0) atTop)
    (hb : Comparable (fun n => ∫ s, K.areaMissed s ∂bin K n)
      (fun n => h (K.V/(n:ℝ)))) :
    Comparable (fun r => mean K (P r)) (growth h) ∧
    Rates K P (fun r => 1/√(growth h r)) ∧
    Rates K (bin K) (fun n => 1/√(growth h n)) :=
  deficit_rates h9 h14 h12 h39 hTY K P hp hδ hh hd hm hl (efron_order K hb)

end Growth
end
end PoissonPolygons.Body
