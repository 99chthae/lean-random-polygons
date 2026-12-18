module
public import PoissonPolygons.Preliminaries.CapIntegration
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  exact inferInstanceAs (CompactSpace (AddCircle (2 * π)))

theorem continuous_normal : Continuous normal := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.Angle.continuous_cos
  · exact Real.Angle.continuous_sin

theorem continuous_proj : Continuous (fun p : Real.Angle × Plane => proj p.1 p.2) := by
  simp only [proj_eq]
  exact continuous_snd.inner (continuous_normal.comp continuous_fst)

variable (K : Body)

/- Moving half-planes, with any fixed measurable clipping region inside K. -/
set_option maxHeartbeats 350000 in
theorem continuous_clipped {B : Set Plane} (hs : B ⊆ K.carrier) :
    Continuous (fun p : Real.Angle × ℝ =>
      volume.real ({x | p.2 ≤ proj p.1 x} ∩ B)) := by
  let μ := volume.restrict B
  haveI : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict B from rfl, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hs) K.compact.measure_lt_top⟩
  let F (p : Real.Angle × ℝ) := {x | p.2 ≤ proj p.1 x}.indicator (1 : Plane → ℝ)
  have heq (p : Real.Angle × ℝ) :
      volume.real ({x | p.2 ≤ proj p.1 x} ∩ B) = ∫ x, F p x ∂μ := by
    rw [show (∫ x, F p x ∂μ) = _ from integral_indicator_one (μ := μ) (half_meas p.1 p.2)]
    exact (measureReal_restrict_apply (μ := volume) (s := B) (half_meas p.1 p.2)).symm
  simp_rw [heq]
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_integral_filter_of_dominated_convergence (F := F) (f := F p) (fun _ => 1)
  · exact Eventually.of_forall fun t => (stronglyMeasurable_const.indicator
      (half_meas t.1 t.2)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
      by_cases h : t.2 ≤ proj t.1 x <;> simp [F, h]
  · exact integrable_const _
  · have hnull : ∀ᵐ x ∂μ, proj p.1 x ≠ p.2 :=
      (ae_mono Measure.restrict_le_self) (ae_iff.mpr (by simpa using level_null p.1 p.2))
    filter_upwards [hnull] with x hx
    apply tendsto_const_nhds.congr'
    have hc : Continuous (fun t : Real.Angle × ℝ => proj t.1 x) :=
      by simp only [proj_eq]; exact continuous_const.inner (continuous_normal.comp continuous_fst)
    rcases lt_or_gt_of_ne hx with h|h
    · filter_upwards [(isOpen_lt hc continuous_snd).mem_nhds h] with t ht
      simp [F, h.not_ge, (show proj t.1 x < t.2 from ht).not_ge]
    · filter_upwards [(isOpen_lt continuous_snd hc).mem_nhds h] with t ht
      simp [F, h.le, (show t.2 < proj t.1 x from ht).le]

theorem continuous_tail_joint :
    Continuous (fun p : Real.Angle × ℝ => tailArea p.1 K p.2) :=
  continuous_clipped K Subset.rfl

theorem continuous_depth_joint :
    Continuous (fun p : Real.Angle × Plane => depth p.1 K p.2) :=
  (continuous_tail_joint K).comp (continuous_fst.prodMk continuous_proj)

def level (θ : Real.Angle) (r : Icc 0 K.V) : ℝ :=
  (level_exists_unique θ K r.property).choose

theorem level_spec (θ : Real.Angle) (r : Icc 0 K.V) :
    K.level θ r ∈ proj θ '' K.carrier ∧ tailArea θ K (K.level θ r) = r :=
  (level_exists_unique θ K r.property).choose_spec.1

def depthPair (p : Real.Angle × K.carrier) : Real.Angle × Icc 0 K.V :=
  (p.1, depthIn p.1 K p.2)

theorem depthPair_onto : Function.Surjective K.depthPair := by
  rintro ⟨θ,r⟩
  obtain ⟨⟨x,hx,he⟩,hr⟩ := K.level_spec θ r
  refine ⟨(θ,⟨x,hx⟩), Prod.ext rfl (Subtype.ext ?_)⟩
  change tailArea θ K (proj θ x) = r
  rw [he, hr]

def forget (p : Real.Angle × K.carrier) : Real.Angle × Plane := (p.1,p.2.val)

theorem continuous_forget : Continuous K.forget :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem continuous_depthPair : Continuous K.depthPair := by
  have hc := (continuous_depth_joint K).comp K.continuous_forget
  exact continuous_fst.prodMk (hc.subtype_mk (fun p => depth_bounds p.1 K p.2))

theorem level_comp :
    (fun p : Real.Angle × Icc 0 K.V => K.level p.1 p.2) ∘ K.depthPair =
    (fun p : Real.Angle × Plane => proj p.1 p.2) ∘ K.forget := by
  funext p
  apply (tail_strict p.1 K).injOn (K.level_spec p.1 (depthIn p.1 K p.2)).1
    (mem_image_of_mem _ p.2.property)
  exact (K.level_spec p.1 (depthIn p.1 K p.2)).2

/-- Descend projection along the compact surjection (θ,x) ↦ (θ,aθ(x)).
Uniqueness is needed only for the projection, never for the point x. -/
theorem continuous_level :
    Continuous (fun p : Real.Angle × Icc 0 K.V => K.level p.1 p.2) := by
  letI : CompactSpace K.carrier := isCompact_iff_compactSpace.mp K.compact
  have hq : Topology.IsQuotientMap K.depthPair :=
    K.continuous_depthPair.isClosedMap.isQuotientMap K.continuous_depthPair K.depthPair_onto
  apply hq.continuous_iff.mpr
  rw [K.level_comp]
  exact continuous_proj.comp K.continuous_forget

end
end PoissonPolygons.Body
