module
public import PardonAudit.SweepMass
public import PardonAudit.SweepClosure
public import PardonAudit.Intersection
open MeasureTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body

variable (K : Body) (hv : 1 < K.V)

theorem loss_global {a b : ℝ} (hab : a ≤ b) :
    8 * loss K hv a b ≤ massI K hv a b := by
  have H (ε : ℝ) (he : 0 < ε) : 8 * loss K hv a b ≤ massI K hv a b + ε*(b-a) := by
    let S := {t : ℝ | 8 * loss K hv a t ≤ massI K hv a t + ε*(t-a)}
    have hc : Continuous (loss K hv a) := by
      simp only [show loss K hv a = fun t => 1 - volume.real (U K hv a ∩ U K hv t) from
        funext (loss_eq K hv a)]
      exact continuous_const.sub (overlap_cont K hv a)
    have hm : Continuous (massI K hv a) := intervalIntegral.continuous_primitive (integrable K hv) a
    have hs : IsClosed S := isClosed_le (continuous_const.mul hc)
      (hm.add (continuous_const.mul (continuous_id.sub continuous_const)))
    have ha : a ∈ S := by
      simp [S,loss,massI]
    suffices Icc a b ⊆ S from this (right_mem_Icc.mpr hab)
    apply (hs.inter isClosed_Icc).Icc_subset_of_forall_exists_gt ha
    rintro x ⟨hx,hax,hxb⟩ y hy
    change x < y at hy
    have h₁ : ∀ᶠ t in 𝓝[>] x, t < y := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hy)
    have h₂ : ∀ᶠ t in 𝓝[>] x, t < b := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hxb)
    obtain ⟨t,ht,hy',hb',hx'⟩ := ((local_loss K hv x he).and (h₁.and (h₂.and
      (show ∀ᶠ t in 𝓝[>] x, x < t from self_mem_nhdsWithin)))).exists
    refine ⟨t,?_,hx',hy'.le⟩
    change 8 * loss K hv a x ≤ massI K hv a x + ε*(x-a) at hx
    change 8 * loss K hv a t ≤ massI K hv a t + ε*(t-a)
    have heq : massI K hv a x + massI K hv x t = massI K hv a t :=
      intervalIntegral.integral_add_adjacent_intervals (integrable K hv a x) (integrable K hv x t)
    linarith [loss_triangle K hv a x t]
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), 8 * loss K hv a b ≤ massI K hv a b + ε*(b-a) :=
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).mono H
  have ht : Continuous (fun ε : ℝ => massI K hv a b + ε*(b-a)) := by fun_prop
  simpa using ge_of_tendsto ht.continuousWithinAt.tendsto h

open scoped symmDiff in
/-- The area exchanged by rotating a unit cut is at most one quarter of
the affine mass. Real lifts may cross the seam or cover a full turn. -/
theorem symmetric_difference {a b : ℝ} (hab : a ≤ b) :
    volume.real (U K hv a ∆ U K hv b) ≤ massI K hv a b / 4 := by
  have h : volume.real (U K hv a ∆ U K hv b) ≤ loss K hv a b + loss K hv b a :=
    measureReal_union_le _ _
  rw [loss_swap K hv b a] at h
  linarith [loss_global K hv hab]

/-- Unit caps in the outward normal convention. At total area one this
is the whole set, with the source cutoff for the chord length. -/
def capOne (S : Set Plane) (t : ℝ) := {x | areaAt S x t ≤ 1} ∩ S

open scoped symmDiff in
/-- The quarter-mass bound, with the ordinary integral over the real lift. -/
theorem quarter_mass {S : Set Plane} (hs : BoundedConvex S) (hV : 1 ≤ volume.real S)
    {a b : ℝ} (hab : a ≤ b) :
    volume.real (capOne S a ∆ capOne S b) ≤
      (∫ t in a..b, chordLength S (exp (-1)) (t : Angle) ^ 2) / 4 := by
  rcases hV.eq_or_lt with he|hv
  · have hu (t : ℝ) : capOne S t = S := by
      refine Subset.antisymm inter_subset_right (fun x hx => ⟨?_,hx⟩)
      change volume.real (_ ∩ S) ≤ 1
      exact (measureReal_mono inter_subset_right
        (measure_ne_top_of_subset subset_closure hs.1.isCompact_closure.measure_ne_top)).trans_eq he.symm
    simp [hu,small_chord S he.ge]
  obtain ⟨K,he,hK,hi,ha⟩ := Growth.close_body hs (by linarith)
  have hk : 1 < K.V := hv.trans_eq hK.symm
  have hsub : S ⊆ K.carrier := he.symm ▸ subset_closure
  have hu (t : ℝ) (x : Plane) (hx : x ∈ S) : x ∈ capOne S t ↔ x ∈ U K hk t := by
    unfold capOne U
    rw [← sublevel_eq_cap]
    simp only [mem_inter_iff,mem_setOf_eq,hx,hsub hx,and_true,ha]
    rfl
  have sub : capOne S a ∆ capOne S b ⊆ U K hk a ∆ U K hk b := by
    rintro x (⟨hx,hy⟩|⟨hx,hy⟩)
    · exact Or.inl ⟨(hu _ _ hx.2).mp hx,mt (hu _ _ hx.2).mpr hy⟩
    exact Or.inr ⟨(hu _ _ hx.2).mp hx,mt (hu _ _ hx.2).mpr hy⟩
  have hb : U K hk a ∆ U K hk b ⊆ K.carrier :=
    union_subset (diff_subset.trans (unit_sub K hk a)) (diff_subset.trans (unit_sub K hk b))
  simp only [chord_closure K hk hs.2 he hi ha hK]
  exact (measureReal_mono sub (measure_ne_top_of_subset hb K.compact.measure_ne_top)).trans
    (symmetric_difference K hk hab)

theorem half_lower {K : Body} {hv : 2 ≤ K.V} {a b : ℝ} (h : Adjacent K hv a b) :
    4 ≤ K.arcMass hv a b := by
  have hv' : 1 < K.V := by linarith
  have hl := loss_global K hv' h.1.le
  rw [loss_eq,show volume.real (U K hv' a ∩ U K hv' b) = 1/2 from h.2.2] at hl
  have he : K.arcMass hv a b = massI K hv' a b := by
    change (K.mu hv (arcSet a b)).toReal = _
    rw [mu,withDensity_apply _ (arcSet_meas a b),
      Lift.lift_arc _ (by linarith [h.2.1,pi_pos] : b < a+2*π),massI,
      intervalIntegral.integral_of_le h.1.le,← integral_Icc_eq_integral_Ioc]
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le h.1.le).mp (integrable K hv' a b)
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun t => sq_nonneg _))
      hi.aestronglyMeasurable).symm
  linarith

end
end PoissonPolygons.Pardon.Sweep

namespace PoissonPolygons.Pardon
public section
open Body

theorem adjacent_bounds : ∃ C : ℝ, 0 < C ∧ MassBounds 4 C := by
  obtain ⟨c,B,hc,hB,H⟩ := lemma73
  refine ⟨|log (2*B)|/c + 1,by positivity,?_⟩
  intro K hv a b h
  refine ⟨Sweep.half_lower h,?_⟩
  have hh := H K.carrier K.compact.isBounded K.convex (show 1 ≤ K.V by linarith)
    (a-π/2) (b-π/2) (by linarith [h.1]) (by linarith [h.2.1])
  have he (t : ℝ) : unitSet K.carrier (t-π/2) = K.unitCap hv t := by
    unfold unitSet unitCap
    rw [← sublevel_eq_cap]
    simp only [A_eq]
    rfl
  rw [he,he,show volume.real (K.unitCap hv a ∩ K.unitCap hv b) = 1/2 from h.2.2,
    tangentMeasure_eq,mass_eq K hv] at hh
  have hl : exp (c*K.arcMass hv a b) ≤ 2*B := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at hh
    linarith
  have hl' := (le_log_iff_exp_le (by positivity : 0 < 2*B)).mpr hl
  have hu := (le_div_iff₀ hc).mpr (show K.arcMass hv a b * c ≤ |log (2*B)| by
    linarith [le_abs_self (log (2*B))])
  linarith

theorem equation52 : Equation52 := by
  obtain ⟨C,hC,h⟩ := adjacent_bounds
  exact equation52_of_bounds ⟨4,C,by norm_num,hC,h⟩

end
end PoissonPolygons.Pardon
