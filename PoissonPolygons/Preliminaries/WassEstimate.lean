module
public import PoissonPolygons.Preliminaries.WassPoisson
public import PoissonPolygons.Preliminaries.Main
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

set_option maxHeartbeats 600000 in
theorem wass_estimate (hTY : TY.Wasserstein21Remark22.{0,0,0,0})
    {ε M : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < M) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ (T : Body) (hv : 2 ≤ T.V) (d : T.Division hv)
      (ν : Measure T.States) [IsProbabilityMeasure ν] (H : Fin d.m → T.States → ℝ),
      let α := fun i : Fin d.m => (d.a i.val : Angle)
      T.IsUnitPoisson ν → (∀ i, Measurable (H i)) → (∀ i, MemLp (H i) 2 ν) →
      T.FirstBounds T.insertAt H ν ε M α → T.SecondBounds T.insertAt H ν ε M α →
      let S := ∑ i, H i
      0 < variance S ν →
      TY.wasserstein ν (standardized ν S) ≤ ENNReal.ofReal
        (B * √(d.m : ℝ) / variance S ν + R*d.m/(variance S ν * √(variance S ν))) := by
  obtain ⟨B,hB,hr⟩ := proposition3_3_reduction Pardon.equation52 Pardon.lemma74 he he' hm
  obtain ⟨D,hD,hq⟩ := weights_for_divisions Pardon.equation52 Pardon.lemma74 he he'
  refine ⟨B,2*M^3*(ε⁻¹ + D),hB,by positivity,?_⟩
  intro T hv d ν _ H α hP hH hi h₁ h₂ S hV
  obtain ⟨hf,hf₂,hf₀,ha,hb,hd,_,_,_,_,hint,hnum⟩ :=
    hr T hv d T.States ν T.insertAt H T.insertAt_meas hH hi h₁ h₂
  have hs : Measurable S := by
    simpa only [S, ← Finset.sum_apply] using Finset.measurable_sum Finset.univ (fun i _ => hH i)
  have heq : variance (centered ν S) ν = variance S ν :=
    variance_sub_const hs.aestronglyMeasurable _
  have hp := hV.trans_eq heq.symm
  have h := wass_poisson (F:=centered ν S) hTY hP hf hf₂ hf₀ hp hd he hm hD
    (show 0 ≤ B * √(d.m : ℝ) by positivity) (hq T hv d)
    ha (hb.mono fun _ hx => hx.1) hint
    (by simpa only [div_one] using hnum _ 1 one_pos (div_one _).symm.le)
  rw [standardized_center ν S hs (memLp_finset_sum' _ (fun i _ => hi i)),heq] at h
  exact h

theorem wass_arithmetic {m L E V D c C B R : ℝ} (hm : 0 ≤ m) (hL : 0 < L)
    (hD : 0 < D) (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) (hR : 0 < R)
    (hsize : m ≤ D*L) (hE : E ∈ Icc (c*L) (C*L)) (hV : c*L ≤ V) :
    B * √m / V + R*m/(V * √V) ≤ ((B+R*√(D/c))*√(D*C)/c) / √E := by
  have hp := (mul_pos hc hL).trans_le hV
  refine le_trans ?_ (rate_arithmetic hm hL hD hc hC (show 0 < B+R*√(D/c) by positivity)
    hsize hE hV)
  have hs : √m ≤ √(D/c) * √V := by
    rw [← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    exact hsize.trans ((by field_simp;norm_num : D*L ≤ D/c*(c*L)).trans
      (mul_le_mul_of_nonneg_left hV (by positivity)))
  rw [add_mul,add_div]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) hp]
  calc
    _ = R * √m * √m * V := by rw [mul_assoc R (√m) (√m), mul_self_sqrt hm]
    _ ≤ R * (√(D/c)*√V) * √m * V := by gcongr
    _ = _ := by ring

end
end PoissonPolygons.Body
