module
public import PardonAudit.Counterexample
public import PoissonPolygons.Preliminaries.Visible
public import PoissonPolygons.Preliminaries.Pardon
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.TriangleAudit
@[expose] public section

def wedge (t c : ℝ) : Set Plane := {p | |p 0| < p 1 ∧ p 1 + t*p 0 < c}
def triangle (R : ℝ) : Set Plane := {p | |p 0| ≤ p 1 ∧ p 1 ≤ R}

theorem projection (t : ℝ) (p : Plane) :
    proj ((-arctan t + π/2 : ℝ) : Angle) p = (p 1 + t*p 0)/√(1+t^2) := by
  rw [VisibleArc.proj_real,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two,
    cos_neg,sin_neg,cos_arctan,sin_arctan]
  ring

theorem side_null (t : ℝ) : ∀ᵐ p : Plane ∂volume, p 1 + t*p 0 ≠ 0 := by
  have h : ∀ᵐ p : Plane ∂volume, proj ((-arctan t + π/2 : ℝ) : Angle) p ≠ 0 :=
    ae_iff.mpr (by simpa using level_null ((-arctan t + π/2 : ℝ) : Angle) 0)
  filter_upwards [h] with p hp
  intro he
  apply hp
  rw [projection,he,zero_div]

theorem wedge_eq {t c : ℝ} (ht : t ∈ Ioo (-1) 1) :
    wedge t c = (fun p : Plane => (p 0,p 1)) ⁻¹'
      regionBetween (fun x : ℝ => |x|) (fun x => c-t*x) (Icc (leftX c t) (rightX c t)) := by
  ext p
  change (|p 0| < p 1 ∧ p 1 + t*p 0 < c) ↔
    (leftX c t ≤ p 0 ∧ p 0 ≤ rightX c t) ∧ |p 0| < p 1 ∧ p 1 < c-t*p 0
  rw [leftX,rightX,div_le_iff₀ (by linarith [ht.2] : 0 < 1-t),
    le_div_iff₀ (by linarith [ht.1] : 0 < 1+t)]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨⟨by linarith [neg_le_abs (p 0)],by linarith [le_abs_self (p 0)]⟩,h,by linarith⟩
  · rintro ⟨_,h,k⟩
    exact ⟨h,by linarith⟩

theorem wedge_volume {t c : ℝ} (ht : t ∈ Ioo (-1) 1) (hc : 0 < c) :
    volume (wedge t c) = ENNReal.ofReal (c^2/(1-t^2)) := by
  let l := leftX c t
  let r := rightX c t
  have ha := sub_pos.mpr ht.2
  have hb : 0 < 1+t := by linarith [ht.1]
  have hl : l ≤ 0 := (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) ha).le
  have hr : 0 ≤ r := (div_pos hc hb).le
  let f (x : ℝ) := c - t*x - |x|
  have hpres : MeasurePreserving (fun p : Plane => (p 0,p 1)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hs (x : ℝ) (hx : x ∈ Icc l r) : |x| ≤ c-t*x := by
    have hu := (le_div_iff₀ hb).mp hx.2
    have hd := (div_le_iff₀ ha).mp hx.1
    rw [abs_le]
    constructor <;> linarith
  rw [wedge_eq ht,hpres.measure_preimage
    (measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Icc).nullMeasurableSet]
  change volume.prod volume _ = _
  rw [volume_regionBetween_eq_integral
    (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop))
    (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop))
    measurableSet_Icc hs,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (hl.trans hr)]
  have hi : Continuous f := by unfold f; fun_prop
  apply congrArg ENNReal.ofReal
  change (∫ x in l..r, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable l 0) (hi.intervalIntegrable 0 r)]
  have h₁ : ∫ x in l..0, f x = ∫ x in l..0, c + (1-t)*x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hl] at hx
    unfold f
    rw [abs_of_nonpos hx.2]
    ring
  have h₂ : ∫ x in (0:ℝ)..r, f x = ∫ x in (0:ℝ)..r, c + (-1-t)*x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr] at hx
    unfold f
    rw [abs_of_nonneg hx.1]
    ring
  rw [h₁,h₂,intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun x : ℝ => (1-t)*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun x : ℝ => (-1-t)*x) by fun_prop).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const,intervalIntegral.integral_const_mul _ (fun x : ℝ => x),
    integral_id,smul_eq_mul,l,r,leftX,rightX,show 1-t^2=(1-t)*(1+t) by ring]
  field_simp
  ring

theorem sides_ae : ∀ᵐ p : Plane ∂volume, |p 0| ≠ p 1 := by
  filter_upwards [side_null 1,side_null (-1)] with p ha hb
  intro h
  rcases le_total (p 0) 0 with hx|hx
  · rw [abs_of_nonpos hx] at h
    apply ha
    linarith
  rw [abs_of_nonneg hx] at h
  apply hb
  linarith

theorem triangle_volume {R : ℝ} (hR : 0 < R) :
    volume (triangle R) = ENNReal.ofReal (R^2) := by
  have he : triangle R =ᵐ[volume] wedge 0 R := by
    have hz : ∀ᵐ p : Plane ∂volume, p 1 ≠ R := by
      have h := level_null ((-arctan 0 + π/2 : ℝ) : Angle) R
      simp only [projection] at h
      exact ae_iff.mpr (by simpa using h)
    filter_upwards [hz,sides_ae] with p hp h
    change (|p 0| ≤ p 1 ∧ p 1 ≤ R) = (|p 0| < p 1 ∧ p 1 + 0*p 0 < R)
    rw [zero_mul,add_zero,le_iff_lt_or_eq,le_iff_lt_or_eq (a := p 1)]
    simp [hp,h]
  rw [measure_congr he,wedge_volume (by constructor <;> norm_num) hR]
  simp

theorem depth_formula {R t c : ℝ} (hr : 0 < R) (ht : t ∈ Ioo (-1) 1)
    (hc : 0 < c) (hu : c ≤ R*(1-|t|)) :
    A (triangle R) !₂[0,c] (-arctan t) = area R t c := by
  let L : Set Plane := {p | c ≤ p 1 + t*p 0}
  have he : A (triangle R) !₂[0,c] (-arctan t) = volume.real (triangle R ∩ L) := by
    unfold A areaAt
    rw [inter_comm]
    have h : 0 < √(1+t^2) := by positivity
    simp only [projection,div_le_div_iff_of_pos_right h]
    simp [L]
  have hw : (triangle R \ L : Set Plane) =ᵐ[volume] wedge t c := by
    filter_upwards [sides_ae] with p hp
    change ((|p 0| ≤ p 1 ∧ p 1 ≤ R) ∧ ¬ c ≤ p 1 + t*p 0) =
      (|p 0| < p 1 ∧ p 1 + t*p 0 < c)
    apply propext
    constructor
    · exact fun h => ⟨lt_of_le_of_ne h.1.1 hp,lt_of_not_ge h.2⟩
    rintro ⟨ha,hb⟩
    refine ⟨⟨ha.le,?_⟩,hb.not_ge⟩
    have h : 0 < 1-|t| := sub_pos.mpr (abs_lt.mpr ht)
    have hm := neg_le_abs (t*p 0)
    rw [abs_mul] at hm
    apply le_of_mul_le_mul_right _ h
    nlinarith [mul_le_mul_of_nonneg_left ha.le (abs_nonneg t)]
  have hm : MeasurableSet L := measurableSet_le measurable_const (by fun_prop)
  have h := measureReal_diff_add_inter (μ := volume) (s := triangle R) hm
    (by rw [triangle_volume hr]; finiteness)
  rw [he,area]
  unfold Measure.real at *
  rw [measure_congr hw,wedge_volume ht hc,triangle_volume hr,
    ENNReal.toReal_ofReal (by exact div_nonneg (sq_nonneg _) (denom ht).le),
    ENNReal.toReal_ofReal (sq_nonneg _)] at h
  linarith

theorem planar_witness {R : ℝ} (hR : 2 ≤ R) :
    let p : Plane := !₂[0,ordinate R]
    let s := slope R
    let q := third R
    p ∈ triangle R ∧ A (triangle R) p (-arctan s) < 1 ∧
    A (triangle R) p (-arctan (-s)) < 1 ∧
    1 < A (triangle R) p (-arctan q) ∧ 1 < A (triangle R) p (-arctan (-q)) := by
  have he (t : ℝ) (ht : |t| ≤ slope R) :=
    depth_formula (by linarith : 0 < R) (in_range hR ht)
      (witness_valid hR ht).1 (witness_valid hR ht).2.1.le
  have hs := (abs_of_pos (slope_bounds hR).1).le
  have hq := (abs_of_pos (third_bounds hR).1).trans_le (third_bounds hR).2.le
  have hu := witness_valid hR hs
  dsimp only
  rw [he _ hs,he (-slope R) (by rwa [abs_neg]),he _ hq,he (-third R) (by rwa [abs_neg])]
  exact ⟨by simpa [triangle] using And.intro hu.1.le hu.2.2.le,witness hR⟩

end
end PoissonPolygons.Pardon.TriangleAudit
