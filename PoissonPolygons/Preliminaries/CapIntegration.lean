module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace PoissonPolygons

@[expose] public section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The manuscript's planar convex body, with its usual full-dimensional convention. -/
structure Body where
  carrier : Set Plane
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  full : (interior carrier).Nonempty

def normal (θ : Real.Angle) : Plane := !₂[θ.cos, θ.sin]

def proj (θ : Real.Angle) : Plane →L[ℝ] ℝ := innerSL ℝ (normal θ)

variable (θ : Real.Angle)

theorem proj_eq (x : Plane) : proj θ x = ⟪x, normal θ⟫ := by
  rw [proj, innerSL_apply_apply, real_inner_comm]

theorem proj_normal : proj θ (normal θ) = 1 := by
  rw [proj_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [normal, dotProduct, Fin.sum_univ_two,
    ← pow_two, Real.Angle.cos_sq_add_sin_sq]

theorem norm_normal : ‖normal θ‖ = 1 := by
  have h := proj_normal θ
  rw [proj_eq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (normal θ)]

/-- Every cutting line, including a supporting line, has zero area. -/
theorem level_null (s : ℝ) : volume {x | proj θ x = s} = 0 := by
  let L := (affineSpan ℝ ({s} : Set ℝ)).comap (proj θ).toLinearMap.toAffineMap
  have mem (x : Plane) : x ∈ L ↔ proj θ x = s := by
    rw [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]
    rfl
  have proper : L ≠ ⊤ := by
    intro h
    have e (x : Plane) := (mem x).mp (by simp [h])
    have h0 := e 0
    have h1 := e (normal θ)
    rw [map_zero] at h0
    rw [proj_normal] at h1
    exact zero_ne_one (h0.trans h1.symm)
  exact measure_mono_null (fun x hx => (mem x).mpr hx)
    (Measure.addHaar_affineSubspace volume L proper)

namespace Body

variable (K : Body)

def V : ℝ := volume.real K.carrier

theorem V_pos : 0 < K.V := by
  have hp := isOpen_interior.measure_pos volume K.full
  exact ENNReal.toReal_pos (lt_of_lt_of_le hp (measure_mono interior_subset)).ne'
    K.compact.measure_lt_top.ne

def cut (s : ℝ) := {x | s ≤ proj θ x} ∩ K.carrier

def tailArea (s : ℝ) : ℝ := volume.real (cut θ K s)

/-- (2.1) (`eq:cap-definition`). The formula also defines depth outside K. -/
def depth (x : Plane) : ℝ := tailArea θ K (proj θ x)

theorem depth_eq_cap_area (x : Plane) :
    depth θ K x = volume.real {z ∈ K.carrier | ⟪x, normal θ⟫ ≤ ⟪z, normal θ⟫} := by
  unfold depth tailArea cut
  rw [inter_comm]
  simp only [proj_eq]
  rfl

theorem half_meas (s : ℝ) : MeasurableSet {x | s ≤ proj θ x} :=
  (isClosed_le continuous_const (proj θ).continuous).measurableSet

theorem cut_meas (s : ℝ) : MeasurableSet (cut θ K s) :=
  (half_meas θ s).inter K.compact.measurableSet

theorem cut_finite (s : ℝ) : volume (cut θ K s) ≠ ∞ :=
  measure_ne_top_of_subset inter_subset_right K.compact.measure_lt_top.ne

theorem depth_bounds (x : Plane) : depth θ K x ∈ Icc 0 K.V :=
  ⟨measureReal_nonneg, measureReal_mono inter_subset_right K.compact.measure_lt_top.ne⟩

theorem tail_continuous : Continuous (tailArea θ K) := by
  let μ := volume.restrict K.carrier
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using K.compact.measure_lt_top (μ := volume)⟩
  let F (s : ℝ) := {x | s ≤ proj θ x}.indicator (1 : Plane → ℝ)
  have heq : tailArea θ K = fun s => ∫ x, F s x ∂μ := by
    funext s
    rw [show (∫ x, F s x ∂μ) = _ from integral_indicator_one (μ := μ) (half_meas θ s)]
    exact (measureReal_restrict_apply (μ := volume) (s := K.carrier) (half_meas θ s)).symm
  rw [heq, continuous_iff_continuousAt]
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (F := F) (f := F s) (fun _ => 1)
  · exact Eventually.of_forall fun t => (stronglyMeasurable_const.indicator
      (half_meas θ t)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
      by_cases h : t ≤ proj θ x <;> simp [F, h]
  · exact integrable_const _
  · have hnull : ∀ᵐ x ∂μ, proj θ x ≠ s :=
      (ae_mono Measure.restrict_le_self) (ae_iff.mpr (by simpa using level_null θ s))
    filter_upwards [hnull] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with h|h
    · filter_upwards [lt_mem_nhds h] with t ht
      simp [F, h.not_ge, (show proj θ x < t from ht).not_ge]
    · filter_upwards [gt_mem_nhds h] with t ht
      simp [F, h.le, (show t < proj θ x from ht).le]

theorem depth_continuous : Continuous (depth θ K) :=
  (tail_continuous θ K).comp (proj θ).continuous

/-- An open strip between distinct attained levels meets the interior. -/
theorem strip_nonempty {a b : ℝ} (ha : a ∈ proj θ '' K.carrier)
    (hb : b ∈ proj θ '' K.carrier) (hab : a < b) :
    ((proj θ ⁻¹' Ioo a b) ∩ interior K.carrier).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  obtain ⟨c, hc, hc'⟩ := exists_between hab
  obtain ⟨z, hz, hz'⟩ := K.convex.isPreconnected.intermediate_value hx hy
    (proj θ).continuous.continuousOn (show c ∈ Icc _ _ from ⟨hc.le, hc'.le⟩)
  have hzcl : z ∈ closure (interior K.carrier) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior K.full]
    exact subset_closure hz
  exact mem_closure_iff.mp hzcl _ (isOpen_Ioo.preimage (proj θ).continuous)
    (show proj θ z ∈ Ioo _ _ by rw [hz']; exact ⟨hc, hc'⟩)

theorem tail_strict : StrictAntiOn (tailArea θ K) (proj θ '' K.carrier) := by
  intro a ha b hb hab
  have sub : cut θ K b ⊆ cut θ K a := fun x hx => ⟨hab.le.trans hx.1, hx.2⟩
  have pos : 0 < volume (cut θ K a \ cut θ K b) := by
    refine lt_of_lt_of_le (((isOpen_Ioo.preimage (proj θ).continuous).inter
      isOpen_interior).measure_pos volume (strip_nonempty θ K ha hb hab)) (measure_mono ?_)
    intro x hx
    exact ⟨⟨hx.1.1.le, interior_subset hx.2⟩, fun h => hx.1.2.not_ge h.1⟩
  have hr := ENNReal.toReal_pos pos.ne'
    (measure_ne_top_of_subset diff_subset (cut_finite θ K a))
  rw [← measureReal_def, measureReal_diff sub (cut_meas θ K b) (cut_finite θ K a)] at hr
  exact sub_pos.mp hr

/-- A minimum projection cuts off all of K, a maximum only its exposed face. -/
theorem depth_endpoints :
    (∃ x ∈ K.carrier, depth θ K x = 0) ∧ (∃ y ∈ K.carrier, depth θ K y = K.V) := by
  have ne := K.full.mono interior_subset
  obtain ⟨x,hx,hmax⟩ := K.compact.exists_isMaxOn ne (proj θ).continuous.continuousOn
  obtain ⟨y,hy,hmin⟩ := K.compact.exists_isMinOn ne (proj θ).continuous.continuousOn
  constructor
  · have h : volume (cut θ K (proj θ x)) = 0 :=
      measure_mono_null (fun z hz => le_antisymm (hmax hz.2) hz.1) (level_null θ _)
    exact ⟨x,hx, by simp [depth, tailArea, measureReal_def, h]⟩
  · have h : cut θ K (proj θ y) = K.carrier :=
      Subset.antisymm inter_subset_right (fun z hz => ⟨hmin hz, hz⟩)
    exact ⟨y,hy, by rw [depth, tailArea, h, V]⟩

theorem level_exists_unique {r : ℝ} (hr : r ∈ Icc 0 K.V) :
    ∃! s, s ∈ proj θ '' K.carrier ∧ tailArea θ K s = r := by
  obtain ⟨⟨x,hx,h0⟩,y,hy,hV⟩ := depth_endpoints θ K
  rw [← h0, ← hV] at hr
  obtain ⟨z,hz,he⟩ := K.convex.isPreconnected.intermediate_value hx hy
    (depth_continuous θ K).continuousOn hr
  exact ⟨proj θ z, ⟨mem_image_of_mem _ hz, he⟩, fun _ hw =>
    (tail_strict θ K).injOn hw.1 (mem_image_of_mem _ hz) (hw.2.trans he.symm)⟩

/-- The area-parametrized cap, including the exposed face at zero and K at V. -/
def cap (r : Icc 0 K.V) : Set Plane :=
  cut θ K (level_exists_unique θ K r.property).choose

theorem cap_area (r : Icc 0 K.V) : volume.real (cap θ K r) = r :=
  (level_exists_unique θ K r.property).choose_spec.1.2

/-- Sublevels of depth inside K are precisely the prescribed caps. -/
theorem sublevel_eq_cap (r : Icc 0 K.V) :
    depth θ K ⁻¹' Iic (r : ℝ) ∩ K.carrier = cap θ K r := by
  let s := (level_exists_unique θ K r.property).choose
  have hs : s ∈ proj θ '' K.carrier ∧ tailArea θ K s = r :=
    (level_exists_unique θ K r.property).choose_spec.1
  ext x
  change tailArea θ K (proj θ x) ≤ (r : ℝ) ∧ x ∈ K.carrier ↔
    s ≤ proj θ x ∧ x ∈ K.carrier
  by_cases hx : x ∈ K.carrier
  · rw [← hs.2, (tail_strict θ K).le_iff_ge (mem_image_of_mem _ hx) hs.1]
  · simp [hx]

/-- At the upper endpoint the whole body is selected. -/
theorem cap_full : cap θ K ⟨K.V, K.V_pos.le, le_rfl⟩ = K.carrier := by
  rw [← sublevel_eq_cap]
  exact inter_eq_self_of_subset_right fun x _ => (depth_bounds θ K x).2

/-- At zero the entire exposed face is retained, even for a flat side. -/
theorem cap_zero : cap θ K ⟨0, le_rfl, K.V_pos.le⟩ =
    {x ∈ K.carrier | ∀ y ∈ K.carrier, proj θ y ≤ proj θ x} := by
  rw [← sublevel_eq_cap]
  ext x
  change depth θ K x ≤ 0 ∧ x ∈ K.carrier ↔
    x ∈ K.carrier ∧ ∀ y ∈ K.carrier, proj θ y ≤ proj θ x
  constructor
  · rintro ⟨hx, hK⟩
    exact ⟨hK, fun y hy => ((tail_strict θ K).le_iff_ge
      (mem_image_of_mem _ hK) (mem_image_of_mem _ hy)).mp
      (hx.trans (depth_bounds θ K y).1)⟩
  · rintro ⟨hK, hmax⟩
    obtain ⟨y,hy,he⟩ := (depth_endpoints θ K).1
    exact ⟨he ▸ (show depth θ K x ≤ depth θ K y from
      ((tail_strict θ K).le_iff_ge (mem_image_of_mem _ hK)
        (mem_image_of_mem _ hy)).mpr (hmax y hy)), hK⟩

/-- The pushforward in the argument following (2.2), with no normalization by V. -/
theorem map_depth :
    (volume.restrict K.carrier).map (depth θ K) = volume.restrict (Icc 0 K.V) := by
  haveI : IsFiniteMeasure (volume.restrict K.carrier) :=
    ⟨by simpa using K.compact.measure_lt_top (μ := volume)⟩
  apply Measure.ext_of_Iic
  intro r
  rw [Measure.map_apply (depth_continuous θ K).measurable measurableSet_Iic,
    Measure.restrict_apply ((depth_continuous θ K).measurable measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge r 0 with h|h
  · have hl : depth θ K ⁻¹' Iic r = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => h.not_ge ((depth_bounds θ K x).1.trans hx)
    have hr : Iic r ∩ Icc 0 K.V = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx => h.not_ge (hx.2.1.trans hx.1)
    rw [hl, empty_inter, hr, measure_empty, measure_empty]
  rcases le_total r K.V with hv|hv
  · have hr : Iic r ∩ Icc 0 K.V = Icc 0 r :=
      Subset.antisymm (fun _ hx => ⟨hx.2.1, hx.1⟩)
        (fun _ hx => ⟨hx.2, hx.1, hx.2.trans hv⟩)
    let u : Icc 0 K.V := ⟨r,h,hv⟩
    rw [hr, Real.volume_Icc, sub_zero, sublevel_eq_cap θ K u]
    exact (ENNReal.ofReal_toReal (cut_finite θ K _)).symm.trans
      (congrArg ENNReal.ofReal (cap_area θ K u))
  · have hl : K.carrier ⊆ depth θ K ⁻¹' Iic r := fun x _ =>
      (depth_bounds θ K x).2.trans hv
    have hr : Icc 0 K.V ⊆ Iic r := fun x hx => hx.2.trans hv
    rw [inter_eq_self_of_subset_right hl, inter_eq_self_of_subset_right hr,
      Real.volume_Icc, sub_zero]
    exact (ENNReal.ofReal_toReal K.compact.measure_lt_top.ne).symm

/-- The depth value in its actual target interval. -/
def depthIn (x : Plane) : Icc 0 K.V := ⟨depth θ K x, depth_bounds θ K x⟩

/-- Equation (2.2) (`eq:cap-integration`). Every measurable nonnegative extended
test on [0,V] is allowed. The proof works even below the standing area cutoff. -/
theorem equation2_2 (g : Icc 0 K.V → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in K.carrier, g (depthIn θ K x)) =
      ∫⁻ r : Icc 0 K.V, g r ∂Measure.comap Subtype.val volume := by
  have hd : Measurable (depthIn θ K) :=
    (depth_continuous θ K).measurable.subtype_mk
  rw [← lintegral_map hg hd]
  have hm : (volume.restrict K.carrier).map (depthIn θ K) =
      Measure.comap Subtype.val volume := by
    apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
    rw [Measure.map_map measurable_subtype_coe hd, map_comap_subtype_coe measurableSet_Icc]
    exact map_depth θ K
  rw [hm]

/-- Ambient form of (2.2) for tests defined on all real numbers. -/
theorem cap_lintegral (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in K.carrier, g (depth θ K x)) = ∫⁻ r in Icc 0 K.V, g r := by
  rw [← lintegral_map hg (depth_continuous θ K).measurable, map_depth]

/-- The exponential test used in Lemmas 2.2 and 3.2. -/
theorem integral_exp_depth_le {ε : ℝ} (hε : 0 < ε) :
    (∫ x in K.carrier, Real.exp (-ε * depth θ K x)) ≤ ε⁻¹ := by
  have hg : Continuous (fun t : ℝ => Real.exp (-ε * t)) := by fun_prop
  rw [← integral_map (depth_continuous θ K).measurable.aemeasurable
    hg.aestronglyMeasurable, map_depth, integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, Real.exp (-ε * t) :=
      setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hx => hx.1)
    _ = _ := by rw [integral_exp_mul_Ioi (neg_neg_of_pos hε)]; simp

end Body
end
end PoissonPolygons
