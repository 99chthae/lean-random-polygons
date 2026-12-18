module
public import PardonAudit.Through

open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Body

variable (K : Body) {μ : Measure Angle} [IsFiniteMeasure μ] [NoAtoms μ] {c B : ℝ}

theorem thirds {a b : ℝ} (hab : a ≤ b) (μ : Measure Angle) [IsFiniteMeasure μ] [NoAtoms μ] :
    ∃ x y, a ≤ x ∧ x ≤ y ∧ y ≤ b ∧
      massTo μ a b / 3 ≤ massTo μ a x ∧ massTo μ a b / 3 ≤ massTo μ x y ∧
      massTo μ a b / 3 ≤ massTo μ y b := by
  have hp : 0 ≤ massTo μ a b := measureReal_nonneg
  obtain ⟨x,hx,he⟩ := massTo_cut μ hab (r := massTo μ a b / 3) (by linarith) (by linarith)
  obtain ⟨y,hy,he'⟩ := intermediate_value_Icc hx.2 (massTo_cont μ a).continuousOn
    (show 2 * massTo μ a b / 3 ∈ Icc _ _ from ⟨by linarith,by linarith⟩)
  refine ⟨x,y,hx.1,hy.1,hy.2,he.ge,?_,?_⟩
  · linarith [massTo_diff μ hx.1 hy.1]
  · linarith [massTo_diff μ (hx.1.trans hy.1) hy.2]

def rate (c B : ℝ) := min (c/3) (1/(24*(B * rowBound c)))

theorem rate_pos (hc : 0 < c) (hB : 0 < B) : 0 < rate c B :=
  lt_min (by positivity) (one_div_pos.mpr (by have := rowBound_pos hc; positivity))

theorem decay (hV : 1 ≤ K.V) (hc : 0 < c) (hB : 0 < B) (hd : PairDecay K μ c B)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + π) :
    (∫ p in K.carrier, exp (-depth (auditNormal a) K p) * exp (-depth (auditNormal b) K p)) ≤
      (B+2) * exp (-rate c B * massTo μ a b) := by
  obtain ⟨x,y,hx,hxy,hy,h₁,h₂,h₃⟩ := thirds hab μ
  let E := low K x 1 ∩ low K y 1
  let M := massTo μ a b
  let D := B * rowBound c
  let R := exp (-rate c B * M)
  let f (t : ℝ) := depth (auditNormal t) K
  have hm : 0 ≤ M := measureReal_nonneg
  have hD : 0 < D := mul_pos hB (rowBound_pos hc)
  have he : MeasurableSet E := (low_meas _ _ _).inter (low_meas _ _ _)
  have hE : volume.real E ≤ B * R := by
    refine (hd x y hxy (by linarith)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB.le)
    have h : rate c B ≤ c/3 := min_le_left _ _
    change M / 3 ≤ _ at h₂
    nlinarith
  have hsmall (p : Plane) (hp : p ∈ K.carrier)
      (hs : 4 * D * (f a p + f b p) < M/3) : p ∈ E := by
    have H (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) (hw : M/3 ≤ massTo μ u v) :
        ∃ t ∈ Icc u v, f t p < 1/2 := by
      by_contra! h
      exact hs.not_ge (hw.trans (high K hV hc hB hd hb hu hv huv hp h))
    obtain ⟨s,hs',hs₁⟩ := H a x le_rfl (hxy.trans hy) hx h₁
    obtain ⟨t,ht',ht₁⟩ := H y b (hx.trans hxy) le_rfl hy h₃
    have hh (w : ℝ) (hw : w ∈ Icc x y) : p ∈ low K w 1 := by
      have h := depth_le_sum K (a := s) (b := t) (t := w) (by linarith [hs'.1,ht'.2])
        ⟨hs'.2.trans hw.1,hw.2.trans ht'.1⟩ p
      refine ⟨h.trans ?_,hp⟩
      change f s p + f t p ≤ 1
      linarith
    exact ⟨hh x ⟨le_rfl,hxy⟩,hh y ⟨hxy,le_rfl⟩⟩
  let G (p : Plane) := exp (-(1/2) * f a p)
  let I := E.indicator (1 : Plane → ℝ)
  have hpt (p : Plane) (hp : p ∈ K.carrier) :
      exp (-f a p) * exp (-f b p) ≤ I p + R * G p := by
    rw [← exp_add]
    have ha : 0 ≤ f a p := (depth_bounds _ _ _).1
    have hb' : 0 ≤ f b p := (depth_bounds _ _ _).1
    by_cases h : p ∈ E
    · rw [show I p = 1 from indicator_of_mem h _]
      exact (exp_le_one_iff.mpr (by linarith)).trans (le_add_of_nonneg_right
        (mul_nonneg (exp_pos _).le (exp_pos _).le))
    rw [show I p = 0 from indicator_of_notMem h _,zero_add]
    unfold R G
    rw [← exp_add,exp_le_exp]
    have hh := le_of_not_gt (mt (hsmall p hp) h)
    have hδ : rate c B ≤ 1/(24*D) := min_le_right _ _
    have hl := (le_div_iff₀ (by positivity : 0 < 24*D)).mp hδ
    apply le_of_mul_le_mul_left _ hD
    nlinarith [mul_le_mul_of_nonneg_right hl hm]
  have hI : IntegrableOn I K.carrier volume := by
    exact (integrable_indicator_iff he).mpr (integrableOn_const
      (measure_ne_top_of_subset (inter_subset_left.trans inter_subset_right)
        K.compact.measure_lt_top.ne)) |>.integrableOn
  have hf (u : ℝ) : Continuous (f u) := depth_continuous _ _
  have hg : IntegrableOn G K.carrier volume :=
    ContinuousOn.integrableOn_compact K.compact (by unfold G; fun_prop)
  have hh : IntegrableOn (fun p => exp (-f a p) * exp (-f b p)) K.carrier volume :=
    ContinuousOn.integrableOn_compact K.compact (by fun_prop)
  have h := setIntegral_mono_on hh (hI.add (hg.const_mul R)) K.compact.measurableSet hpt
  simp only [Pi.add_apply] at h
  rw [integral_add hI (hg.const_mul R),integral_const_mul] at h
  have hie : ∫ p in K.carrier, I p = volume.real E := by
    unfold I
    rw [integral_indicator_one he,measureReal_restrict_apply he,
      inter_eq_self_of_subset_left (show E ⊆ K.carrier from fun _ hp => hp.1.2)]
  have hge : ∫ p in K.carrier, G p ≤ 2 := by
    simpa only [G,f,one_div, inv_inv] using integral_exp_depth_le (auditNormal a) K
      (show (0:ℝ) < 1/2 by norm_num)
  refine h.trans ?_
  change _ ≤ (B+2)*R
  have hr : 0 < R := exp_pos _
  linarith [mul_le_mul_of_nonneg_left hge hr.le]

end
end PoissonPolygons.Pardon
