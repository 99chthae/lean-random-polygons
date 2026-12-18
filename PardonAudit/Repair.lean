module
public import PardonAudit.Decay
public import Mathlib.Analysis.Convex.Measure
open MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Body

/-- Unit caps are the closed depth sublevels in the original set.
This definition is used only when a unit cut exists. -/
def unitSet (S : Set Plane) (a : ℝ) := {p | A S p a ≤ 1} ∩ S

/-- Pardon (2011), Lemma 7.3. Tangent angles, full range of unit caps. -/
def Lemma73 : Prop :=
  ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ S : Set Plane, Bornology.IsBounded S →
    Convex ℝ S → 1 ≤ volume.real S → ∀ a b : ℝ, a ≤ b → b ≤ a + π →
      volume.real (unitSet S a ∩ unitSet S b) ≤
        B * exp (-c * (tangentMeasure S).real (arcSet a b))

theorem tangent_finite {S : Set Plane} (hs : Bornology.IsBounded S) :
    IsFiniteMeasure (tangentMeasure S) := by
  apply isFiniteMeasure_withDensity
  apply ne_top_of_le_ne_top (b := ∫⁻ _ : Angle, ENNReal.ofReal (Metric.diam S ^ 2))
  · rw [lintegral_const]; finiteness
  · apply lintegral_mono
    intro t
    apply ENNReal.ofReal_le_ofReal
    unfold chordLength
    split
    · exact pow_le_pow_left₀ Metric.diam_nonneg (Metric.diam_mono (fun _ hx => hx.1) hs) _
    · simp [sq_nonneg]

theorem small {S : Set Plane} (hs : Bornology.IsBounded S) (hv : volume.real S ≤ 1)
    (a b : ℝ) :
    (∫ p in S, exp (-A S p a) * exp (-A S p b)) ≤ 1 ∧
      (tangentMeasure S).real (arcSet a b) = 0 := by
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
    (measure_ne_top_of_subset subset_closure hs.isCompact_closure.measure_lt_top.ne)
  constructor
  · apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall ?_)) ?_
    · intro p
      rw [← exp_add,norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
      exact add_nonpos (neg_nonpos.mpr measureReal_nonneg) (neg_nonpos.mpr measureReal_nonneg)
    · simpa [measureReal_def] using hv
  · simp [tangentMeasure,small_chord S hv,measureReal_def]

/-- The corrected proof of (7.6). No compactness of cap configurations,
swept-area formula, or extra size restriction. -/
theorem lemma74_of_lemma73 (h : Lemma73) : Lemma74 := by
  obtain ⟨c,B,hc,hB,H⟩ := h
  refine ⟨rate c B,B+2,rate_pos hc hB,by linarith,?_⟩
  intro S hs hcv a b hab hb
  rcases le_total (volume.real S) 1 with hv|hv
  · obtain ⟨hi,hz⟩ := small hs hv a b
    rw [hz,mul_zero,exp_zero,mul_one]
    linarith
  have hz := hcv.addHaar_frontier (volume : Measure Plane)
  have he := closure_ae_eq_of_null_frontier hz
  have hi : (interior S).Nonempty := by
    by_contra! h'
    have h0 := measure_interior_of_null_frontier hz
    rw [h',measure_empty] at h0
    simp [measureReal_def,← h0] at hv
    linarith
  let K : Body := ⟨closure S,hs.isCompact_closure,hcv.closure,
    hi.mono (interior_mono subset_closure)⟩
  have hV : 1 ≤ K.V := by
    change 1 ≤ volume.real (closure S)
    rwa [measureReal_def,measure_congr he]
  have hae : K.carrier =ᵐ[volume] S := he
  have ha (p : Plane) (t : ℝ) : A S p t = depth (auditNormal t) K p := by
    unfold A areaAt depth tailArea cut
    simp only [measureReal_def]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with z hz'
    exact propext (and_congr Iff.rfl (iff_of_eq hz'.symm))
  haveI := tangent_finite hs
  haveI : NoAtoms (tangentMeasure S) := by unfold tangentMeasure; infer_instance
  have hd : PairDecay K (tangentMeasure S) c B := by
    intro x y hxy hy
    have hu (t : ℝ) : low K t 1 =ᵐ[volume] unitSet S t := by
      filter_upwards [hae] with p hp
      change (depth (auditNormal t) K p ≤ 1 ∧ p ∈ K.carrier) = (A S p t ≤ 1 ∧ p ∈ S)
      rw [ha,show (p ∈ K.carrier) = (p ∈ S) from hp]
    let U : Set Plane := low K x 1 ∩ low K y 1
    let W : Set Plane := unitSet S x ∩ unitSet S y
    have hxy' : U =ᵐ[volume] W := by
      filter_upwards [hu x,hu y] with p hx hy'
      exact propext (and_congr (iff_of_eq hx) (iff_of_eq hy'))
    rw [measureReal_def,show volume (low K x 1 ∩ low K y 1) = volume W from measure_congr hxy']
    exact H S hs hcv hv x y hxy hy
  simp only [ha,← Measure.restrict_congr_set hae]
  exact decay K hV hc hB hd hab hb

end
end PoissonPolygons.Pardon
