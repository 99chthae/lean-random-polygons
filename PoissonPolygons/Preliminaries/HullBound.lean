module
public import PoissonPolygons.Preliminaries.RateScaled
public import PoissonPolygons.Preliminaries.MixPoisson
public import PoissonPolygons.Preliminaries.WetBound
public import PoissonPolygons.Preliminaries.WetLaw
public import PoissonPolygons.Preliminaries.RateHull
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Pardon

theorem wetLevel_limit : Tendsto wetLevel atTop (𝓝 0) := by
  have H := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4096*π)
  unfold wetLevel
  simpa [Function.comp_def,mul_div_assoc] using H

theorem hull_rate (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (h39 : Equation39) : HullRate := by
  obtain ⟨C,u,hC,hu,G⟩ := wet_bound h9 h14
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((wetLevel_limit.eventually (gt_mem_nhds (lt_min hu zero_lt_one))).and
      (eventually_ge_atTop 3))
  let D := C * (4096*π)^(2/3:ℝ)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D+2,m,by linarith,?_⟩
  intro n hn K hv
  obtain ⟨ht,h₃⟩ := hm n hn
  obtain ⟨htu,ht1⟩ := lt_min_iff.mp ht
  have hp := wetLevel_pos h₃
  obtain ⟨E,hE,hb,hy,hdry⟩ := K.wet_bad_log hv h₃ ht1
  have hs : K.wet (wetLevel n) ⊆ K.carrier := fun _ h => h.1
  obtain ⟨R,hr,h₁,h₂,H⟩ := K.wet_hulls h39 n hv (K.wet_meas _) hs hE
    (fun s he => K.vertices_wet hp.le (convexHull_min s.property K.convex) (hdry s he))
  refine ⟨R,hr,h₁,h₂,?_⟩
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast h₃
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl : 1 ≤ log n := (le_log_iff_exp_le hn0).mpr (exp_one_lt_three.le.trans hn')
  have hh : 1/(n:ℝ)^3 ≤ (log n/n)^(2/3:ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (div_nonneg zero_le_one hn0.le)
      (div_le_div_of_nonneg_right hl hn0.le) (by norm_num))
    rw [div_rpow zero_le_one hn0.le,one_rpow,← rpow_natCast]
    exact one_div_le_one_div_of_le (by positivity)
      (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hw := G K hv _ hp htu.le
  rw [wetLevel,mul_div_assoc,mul_rpow (by positivity)
    (div_nonneg (by linarith : 0 ≤ log n) hn0.le),← mul_assoc] at hw
  have hf := measure_ne_top_of_subset hs (K.compact.measure_ne_top (μ := volume))
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top⟩,ENNReal.ofReal_ne_top⟩)
    (H.trans (add_le_add (add_le_add le_rfl hb) hy))
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf,ENNReal.ofReal_ne_top⟩)
      ENNReal.ofReal_ne_top, ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h
  change volume.real _ ≤ D * _ at hw
  unfold Measure.real at *
  rw [wetLevel,mul_div_assoc] at h
  linarith
end
end PoissonPolygons.Body
