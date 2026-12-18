module
public import PardonAudit.Sector
public import PardonAudit.Growth
public import PardonAudit.Sweep

/-! # Exact quarter-mass formula for centrally symmetric bodies of area two -/

open MeasureTheory Set Real Filter
open scoped ENNReal symmDiff
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
public section
open Body Growth Sector

variable (K : Body) (hv : 1 < K.V) (hV : K.V = 2)
  (hs : ∀ z ∈ K.carrier, -z ∈ K.carrier)

include hV hs

theorem central_level (a : Angle) : K.level a (unit K hv) = 0 := by
  have he : cut (a + (π : Angle)) K (-0) = Neg.neg ⁻¹' cut a K 0 := by
    ext x
    have hh : -x ∈ K.carrier ↔ x ∈ K.carrier :=
      ⟨fun h => neg_neg x ▸ hs (-x) h,hs x⟩
    simp [cut,flip_proj,hh]
  have hc := flip_area K a 0
  have hm : volume (cut (a + (π : Angle)) K (-0)) = volume (cut a K 0) := by
    rw [he]
    exact (Measure.measurePreserving_neg volume).measure_preimage (cut_meas a K 0).nullMeasurableSet
  have ht : tailArea a K 0 = 1 := by
    unfold tailArea Measure.real at *
    rw [hm] at hc
    linarith
  obtain ⟨x,hx⟩ := K.full
  have hx' := interior_subset hx
  have hz : (0 : Plane) ∈ K.carrier := by
    simpa using K.convex hx' (hs x hx') (show 0 ≤ (1/2:ℝ) by norm_num)
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  exact (tail_strict a K).injOn (K.level_spec a (unit K hv)).1
    ⟨0,hz,map_zero _⟩ ((K.level_spec a (unit K hv)).2.trans ht.symm)

private theorem radial_mem (a : Angle) {z : Plane} (hz : proj a z = 0)
    (hp : 0 < side a z) : z ∈ K.carrier ↔ side a z ≤ length K hv a / 2 := by
  have hu := (K.level_spec a (unit K hv)).1
  unfold length chord
  rw [central_level K hv hV hs] at hu ⊢
  obtain ⟨x,hx,y,hy,hd,he⟩ := ends (K := K) (a := a) hu
  have hx' := (he (-x) ⟨hs x hx.1,by rw [map_neg,hx.2,neg_zero]⟩).2
  have hy' := (he (-y) ⟨hs y hy.1,by rw [map_neg,hy.2,neg_zero]⟩).1
  rw [map_neg] at hx' hy'
  change _ ↔ side a z ≤ Metric.diam (slice K a 0) / 2
  rw [← hd]
  exact ⟨fun h => by linarith [(he z ⟨h,hz⟩).2],fun h =>
    between hx.1 hy.1 (hx.2.trans hz.symm) (hy.2.trans hz.symm) (by linarith) (by linarith)⟩

private def region (K : Body) (a b : ℝ) :=
  K.carrier ∩ {z | 0 < proj (b : Angle) z} ∩ {z | 0 < proj ((a+π : ℝ) : Angle) z}

private theorem loss_region (a b : ℝ) : loss K hv a b = volume.real (region K a b) := by
  rw [loss_swap,loss]
  apply measureReal_congr
  have hn : ∀ᵐ z ∂(volume : Measure Plane), proj (b : Angle) z ≠ 0 :=
    ae_iff.mpr (by simpa using level_null (b : Angle) 0)
  filter_upwards [hn] with z hz
  apply propext
  change z ∈ cut (b:Angle) K (K.level b (unit K hv)) \ cut (a:Angle) K (K.level a (unit K hv)) ↔ z ∈ region K a b
  simp only [cut,central_level K hv hV hs,mem_diff,mem_inter_iff,
    mem_setOf_eq,region,Angle.coe_add,flip_proj,neg_pos,le_iff_lt_or_eq (a := 0) (b := proj (b:Angle) z),
    Ne.symm hz,or_false]
  by_cases h : z ∈ K.carrier <;> simp [h]

private theorem chart_region {a b s r : ℝ} (ha : a ≤ b) (hb : b ≤ a + π)
    (ht : s ∈ Ioo (-π) π) (hr : 0 < r) :
    chart b (Complex.polarCoord.symm (r,s)) ∈ region K a b ↔
      r ≤ length K hv ((s + (b-π/2) : ℝ):Angle) / 2 ∧ s ∈ Ioo (a+π-b-π/2) (π/2) := by
  let t := s + (b-π/2)
  let z := chart b (Complex.polarCoord.symm (r,s))
  have hz : proj (t : Angle) z = 0 := by
    unfold z
    rw [chart_proj]
    simp [show s - (t-b) = π/2 by unfold t; ring]
  have hp : side (t : Angle) z = r := by
    unfold side z
    rw [← Angle.coe_add,chart_proj]
    simp [show s - (t + π/2-b) = 0 by unfold t; ring]
  have he := radial_mem K hv hV hs (t:Angle) hz (hp.symm ▸ hr)
  rw [hp] at he
  simp only [region,mem_inter_iff,mem_setOf_eq,chart_proj,sub_self,sub_zero,
    mul_pos_iff_of_pos_left hr,and_assoc,angular ht (show 0 ≤ a+π-b by linarith) (by linarith)]
  exact and_congr_left' he

omit hV hs in
private theorem integrate_radius {L : ℝ} (h : 0 < L) :
    (∫⁻ r in Ioc 0 (L/2), ENNReal.ofReal r) = ENNReal.ofReal (L^2/8) := by
  have hi : IntegrableOn (fun r : ℝ => r) (Ioc 0 (L/2)) :=
    continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : (0 : ℝ → ℝ) ≤ᶠ[ae (volume.restrict (Ioc 0 (L/2)))] (fun r => r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hr.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,← intervalIntegral.integral_of_le (by positivity),
    integral_id]
  congr 1
  ring

private theorem radial_integral {a b s : ℝ} (ha : a ≤ b) (hb : b ≤ a + π)
    (ht : s ∈ Ioo (-π) π) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r • (region K a b).indicator (1 : Plane → ℝ≥0∞)
      (chart b (Complex.polarCoord.symm (r,s)))) =
    (Ioo (a+π-b-π/2) (π/2)).indicator
      (fun t => ENNReal.ofReal (length K hv ((t + (b-π/2) : ℝ):Angle)^2/8)) s := by
  by_cases hs' : s ∈ Ioo (a+π-b-π/2) (π/2)
  · rw [indicator_of_mem hs',← integrate_radius (length_pos K hv _)]
    let L := length K hv ((s + (b-π/2) : ℝ):Angle)
    calc
      _ = ∫⁻ r in Ioi (0:ℝ), (Ioc 0 (L/2)).indicator ENNReal.ofReal r := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hp : 0 < r := hr
        have he : chart b (Complex.polarCoord.symm (r,s)) ∈ region K a b ↔ r ∈ Ioc 0 (L/2) := by
          rw [chart_region K hv hV hs ha hb ht hp]
          simp [hs',hp,L]
        dsimp only
        by_cases h : r ∈ Ioc 0 (L/2)
        · rw [indicator_of_mem (he.mpr h),indicator_of_mem h]; simp
        · rw [indicator_of_notMem (mt he.mp h),indicator_of_notMem h]; simp
      _ = _ := by rw [setLIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_left
                      (show Ioc 0 (L/2) ⊆ Ioi 0 from fun _ h => h.1)]
  rw [indicator_of_notMem hs']
  refine Eq.trans (b := ∫⁻ _ in Ioi (0:ℝ), (0:ℝ≥0∞)) ?_ (by simp)
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [indicator_of_notMem (fun h => hs' ((chart_region K hv hV hs ha hb ht hr).mp h).2)]
  simp

private theorem polar_integral {a b : ℝ} (ha : a ≤ b) (hb : b ≤ a + π) :
    volume (region K a b) = ∫⁻ s in Ioo (a+π-b-π/2) (π/2),
      ENNReal.ofReal (length K hv ((s + (b-π/2) : ℝ):Angle)^2/8) := by
  have hm : MeasurableSet (region K a b) :=
    (K.compact.measurableSet.inter
      (measurableSet_lt measurable_const (proj (b : Angle)).continuous.measurable)).inter
      (measurableSet_lt measurable_const (proj ((a+π : ℝ):Angle)).continuous.measurable)
  have hc : Continuous (fun p : ℝ × ℝ => chart b (Complex.polarCoord.symm p)) := by
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hi : Measurable ((region K a b).indicator (1 : Plane → ℝ≥0∞)) :=
    measurable_const.indicator hm
  have hf : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      (region K a b).indicator (1 : Plane → ℝ≥0∞) (chart b (Complex.polarCoord.symm p))) :=
    (measurable_fst.ennreal_ofReal).mul (hi.comp hc.measurable)
  have hsub : Ioo (a+π-b-π/2) (π/2) ⊆ Ioo (-π) π := by
    rintro x ⟨hl,hu⟩
    exact ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  rw [← lintegral_indicator_one hm,
    ← (chart b).measurePreserving.lintegral_comp_emb (chart b).toHomeomorph.measurableEmbedding,
    ← Complex.lintegral_comp_polarCoord_symm,
    show _root_.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl,Measure.volume_eq_prod,
    ← Measure.prod_restrict,lintegral_prod_symm' _ hf]
  rw [← inter_eq_self_of_subset_left hsub,← setLIntegral_indicator measurableSet_Ioo]
  exact setLIntegral_congr_fun measurableSet_Ioo (fun _ ht => radial_integral K hv hV hs ha hb ht)

theorem central_loss {a b : ℝ} (ha : a ≤ b) (hb : b ≤ a + π) :
    loss K hv a b = massI K hv a b / 8 := by
  let f (t : ℝ) := length K hv (t:Angle)^2
  let c := b-π/2
  have hi : IntervalIntegrable (fun s => f (s+c)/8) volume (a-c) (b-c) :=
    ((integrable K hv a b).comp_add_right c).div_const _
  have hm := ((intervalIntegrable_iff_integrableOn_Icc_of_le (sub_le_sub_right ha c)).mp hi).mono_set
    Ioo_subset_Icc_self
  rw [loss_region K hv hV hs,Measure.real,polar_integral K hv hV hs ha hb,
    show Ioo (a+π-b-π/2) (π/2) = Ioo (a-c) (b-c) by unfold c; congr 1 <;> ring]
  change (∫⁻ s in Ioo (a-c) (b-c), ENNReal.ofReal (f (s+c)/8)).toReal = _
  rw [← integral_eq_lintegral_of_nonneg_ae _ hm.aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (sub_le_sub_right ha c),
    intervalIntegral.integral_div,intervalIntegral.integral_comp_add_right f,sub_add_cancel,sub_add_cancel]
  · rfl
  · exact Eventually.of_forall (fun t => div_nonneg (sq_nonneg _) (by norm_num))

/-- Every short arc attains the exact quarter-mass bound, with no smoothness
or strict convexity requirement. -/
theorem central_quarter {a b : ℝ} (ha : a ≤ b) (hb : b ≤ a + π) :
    volume.real (capOne K.carrier a ∆ capOne K.carrier b) =
      (∫ t in a..b, chordLength K.carrier (exp (-1)) (t : Angle)^2)/4 := by
  have h : 1 < K.V := by linarith
  have hu (t : ℝ) : capOne K.carrier t = U K h t := by
    unfold capOne U
    rw [← sublevel_eq_cap]
    rfl
  have hm (t : ℝ) : MeasurableSet (U K h t) := cut_meas _ _ _
  have hf (t : ℝ) : volume (U K h t) ≠ ∞ := cut_finite _ _ _
  rw [hu,hu,measureReal_symmDiff_eq (hm a) (hm b) (hf a) (hf b)]
  simp only [chordLength_eq K hV.ge]
  change loss K h a b + loss K h b a = massI K h a b / 4
  rw [loss_swap K h b a,central_loss K h hV hs ha hb]
  ring

theorem central_half {a b : ℝ} (h : Adjacent K hV.ge a b) :
    K.arcMass hV.ge a b = 4 := by
  have hv' : 1 < K.V := by linarith
  have hl := central_loss K hv' hV hs h.1.le h.2.1.le
  rw [loss_eq,show volume.real (U K hv' a ∩ U K hv' b) = 1/2 from h.2.2] at hl
  have he : K.arcMass hV.ge a b = massI K hv' a b := by
    change (K.mu hV.ge (arcSet a b)).toReal = _
    rw [mu,withDensity_apply _ (arcSet_meas a b),
      Lift.lift_arc _ (by linarith [h.2.1,pi_pos] : b < a+2*π),massI,
      intervalIntegral.integral_of_le h.1.le,← integral_Icc_eq_integral_Ioc]
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le h.1.le).mp (integrable K hv' a b)
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun t => sq_nonneg _))
      hi.aestronglyMeasurable).symm
  linarith

end
end PoissonPolygons.Pardon.Sweep
