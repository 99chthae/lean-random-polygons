module
public import PoissonPolygons.Preliminaries.Convention
public import PoissonPolygons.Preliminaries.Realization
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Moments
variable {K : Body} {P : Measure K.States} [IsProbabilityMeasure P]

theorem convention_count {r : ℝ} (hr : 0 < r)
    (hp : IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier)) :
    let n := r*K.V
    MemLp (fun s : K.States => (s.val.pts.card : ℝ)) 2 P ∧
    (∫ s, (s.val.pts.card : ℝ) ∂P) = n ∧
    P.real {s | 3 ≤ s.val.pts.card}ᶜ = exp (-n)*(1+n+n^2/2) := by
  let T := K.scaled hr
  let t := K.scaleState hr
  have ht : Measurable t := K.scaleState_meas hr
  haveI := Measure.isProbabilityMeasure_map (μ:=P) ht.aemeasurable
  have hs : T.IsUnitPoisson (P.map t) := scaled_poisson hr hp
  have he (s : K.States) : (t s).val.pts.card = s.val.pts.card := Finset.card_map _
  have hv : T.V = r*K.V := K.scaled_volume hr
  have hL := hs.card_sq.comp_of_map ht.aemeasurable
  have hm := hs.expected_count MeasurableSet.univ
  simp only [T.counting_apply _ _ MeasurableSet.univ,Config.count,inter_univ,ncard_coe_finset,
    Measure.restrict_apply_univ] at hm
  let N (s : T.States) := (s.val.pts.card : ℝ≥0∞)
  have hn : Measurable N := (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
    (Config.card_meas.comp measurable_subtype_coe)
  have hh : (∫ s, (N s).toReal ∂P.map t) = r*K.V := by
    rw [integral_toReal hn.aemeasurable (ae_of_all _ fun s => by unfold N;finiteness),
      ← hv]
    exact congrArg ENNReal.toReal hm
  rw [integral_map ht.aemeasurable hn.ennreal_toReal.aestronglyMeasurable] at hh
  have H := hs.totalLaw.rare_prob
  rw [Measure.map_apply ht T.enough_meas.compl,hv] at H
  have h₀ := K.V_pos
  refine ⟨by simpa only [Function.comp_def,he] using hL,
    by simpa only [N,he,ENNReal.toReal_natCast] using hh,?_⟩
  have he' : t ⁻¹' {s : T.States | 3 ≤ s.val.pts.card}ᶜ =
      {s : K.States | 3 ≤ s.val.pts.card}ᶜ := by
        ext s
        change ¬ (3 ≤ (t s).val.pts.card) ↔ ¬ (3 ≤ s.val.pts.card)
        rw [he]
  rw [he'] at H
  rw [Measure.real,H,ENNReal.toReal_ofReal (by positivity)]

theorem convention_scores {r : ℝ} (hr : 0 < r)
    (hp : IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier))
    {F : K.States → ℝ} (hF : F = K.vertices ∨ F = (fun s => r*K.areaMissed s)) :
    MemLp F 2 P ∧ |∫ s, F s ∂P| ≤ r*K.V ∧
      ∀ s, s.val.pts.card < 3 → |F s| ≤ 2 + r*K.V := by
  obtain ⟨hL,hE,_⟩ := convention_count hr hp
  obtain ⟨hm,ha⟩ := K.statistics_measurable
  have hv := K.V_pos
  rcases hF with rfl|rfl
  · have hn (s : K.States) : 0 ≤ K.vertices s := by unfold vertices;positivity
    have hu (s : K.States) : K.vertices s ≤ s.val.pts.card := by
      exact Nat.cast_le.mpr (vertexCount_le_card _)
    have hi := hL.mono' hm.aestronglyMeasurable
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (hn s)];exact hu s)
    refine ⟨hi,?_,?_⟩
    · rw [abs_of_nonneg (integral_nonneg hn)]
      exact (integral_mono (hi.integrable (by norm_num)) (hL.integrable (by norm_num)) hu).trans_eq hE
    intro s hs
    rw [abs_of_nonneg (hn s)]
    exact (hu s).trans ((show (s.val.pts.card : ℝ) ≤ 2 by
      exact_mod_cast (show s.val.pts.card ≤ 2 by omega)).trans (le_add_of_nonneg_right (by positivity)))
  have hb (s : K.States) : ‖r*K.areaMissed s‖ ≤ r*K.V := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le (show 0 ≤ K.areaMissed s from measureReal_nonneg))]
    exact mul_le_mul_of_nonneg_left (measureReal_mono diff_subset K.compact.measure_ne_top) hr.le
  refine ⟨(memLp_const (r*K.V)).mono' (measurable_const.mul ha).aestronglyMeasurable
    (ae_of_all _ hb),?_,fun s _ => by rw [← Real.norm_eq_abs];linarith [hb s]⟩
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=P) (f:=fun s => r*K.areaMissed s) (ae_of_all _ hb)

end
end PoissonPolygons.Body
