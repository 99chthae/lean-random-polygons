module
public import PoissonPolygons.Preliminaries.CapIntegration
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.LinearCombination

/-! # Area of two central half-disks -/

open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons.Pardon
public section
namespace Sector

/-- Use a polar chart whose positive real axis has angle a. -/
private def turn (a : ℝ) : ℂ →ₗᵢ[ℝ] Plane where
  toFun z := !₂[z.re * cos a - z.im * sin a, z.re * sin a + z.im * cos a]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c z := by ext i; fin_cases i <;> simp <;> ring
  norm_map' z := by
    rw [EuclideanSpace.norm_eq,Complex.norm_def,Complex.normSq_apply]
    congr 1
    simp [Fin.sum_univ_two]
    linear_combination (z.re^2 + z.im^2) * cos_sq_add_sin_sq a

def chart (a : ℝ) : ℂ ≃ₗᵢ[ℝ] Plane :=
  (turn a).toLinearIsometryEquiv (by rw [Complex.finrank_real_complex]; simp [Plane])

theorem chart_proj (a b : ℝ) (p : ℝ × ℝ) :
    proj (b : Angle) (chart a (Complex.polarCoord.symm p)) =
      p.1 * cos (p.2 - (b-a)) := by
  change proj (b : Angle) (turn a (Complex.polarCoord.symm p)) = _
  rw [proj_eq,EuclideanSpace.inner_eq_star_dotProduct,Complex.polarCoord_symm_apply]
  simp [normal,turn,dotProduct,Fin.sum_univ_two,cos_sub,sin_sub,-Complex.ofReal_sin,-Complex.ofReal_cos]
  ring

theorem angular {s d : ℝ} (hs : s ∈ Ioo (-π) π) (hd : 0 ≤ d) (hd' : d ≤ π) :
    (0 < cos s ∧ 0 < cos (s-d)) ↔ s ∈ Ioo (d-π/2) (π/2) := by
  obtain ⟨hl,hu⟩ := hs
  constructor
  · rintro ⟨h,h'⟩
    have hs₁ : -(π/2) < s := by
      by_contra! hle
      exact h.not_ge (by
        rw [← cos_neg]
        exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos]))
    constructor
    · by_contra! hle
      exact h'.not_ge (by
        rw [← cos_neg]
        exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
    · by_contra! hle
      exact h.not_ge (cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [pi_pos]))
  · rintro ⟨hl',hu'⟩
    exact ⟨cos_pos_of_mem_Ioo ⟨by linarith,hu'⟩,
      cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩⟩

private def wedge (r a b : ℝ) :=
  Metric.closedBall (0 : Plane) r ∩ {z | 0 < proj (a : Angle) z} ∩ {z | 0 < proj (b : Angle) z}

private theorem wedge_meas (r a b : ℝ) : MeasurableSet (wedge r a b) :=
  ((Metric.isClosed_closedBall.measurableSet.inter
    (measurableSet_lt measurable_const (proj (a : Angle)).continuous.measurable)).inter
    (measurableSet_lt measurable_const (proj (b : Angle)).continuous.measurable))

private theorem chart_mem {r a b : ℝ} (ha : a ≤ b) (hb : b ≤ a + π)
    {p : ℝ × ℝ} (hp : p ∈ _root_.polarCoord.target) :
    chart a (Complex.polarCoord.symm p) ∈ wedge r a b ↔
      p ∈ Ioc 0 r ×ˢ Ioo (b-a-π/2) (π/2) := by
  have ht : 0 < p.1 := hp.1
  simp only [wedge,mem_inter_iff,Metric.mem_closedBall,dist_zero_right,
    LinearIsometryEquiv.norm_map,Complex.norm_polarCoord_symm,abs_of_pos ht,
    mem_setOf_eq,chart_proj,sub_self,sub_zero,mul_pos_iff_of_pos_left ht]
  rw [and_assoc,angular hp.2 (sub_nonneg.mpr ha) (by linarith)]
  simp [ht]

private theorem wedge_integral {r a b : ℝ} (ha : a ≤ b) (hb : b ≤ a + π) :
    volume.real (wedge r a b) =
      ∫ p in Ioc 0 r ×ˢ Ioo (b-a-π/2) (π/2), p.1 := by
  let W := Ioc 0 r ×ˢ Ioo (b-a-π/2) (π/2)
  have hw : MeasurableSet W := measurableSet_Ioc.prod measurableSet_Ioo
  have hsub : W ⊆ _root_.polarCoord.target := by
    rintro p ⟨⟨hp,_⟩,hl,hu⟩
    exact ⟨hp,by linarith [pi_pos],by linarith [pi_pos]⟩
  rw [← integral_indicator_one (wedge_meas r a b),
    ← (chart a).measurePreserving.integral_comp (chart a).toHomeomorph.measurableEmbedding,
    ← Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ p in _root_.polarCoord.target, W.indicator (fun p => p.1) p := by
      apply setIntegral_congr_fun _root_.polarCoord.open_target.measurableSet
      intro p hp
      change p.1 • (wedge r a b).indicator (1 : Plane → ℝ) (chart a (Complex.polarCoord.symm p)) = _
      by_cases h : p ∈ W
      · rw [indicator_of_mem ((chart_mem ha hb hp).mpr h),indicator_of_mem h]
        simp
      · rw [indicator_of_notMem (mt (chart_mem ha hb hp).mp h),indicator_of_notMem h]
        simp
    _ = _ := by rw [setIntegral_indicator hw,inter_eq_self_of_subset_right hsub]

private theorem radial {r u v : ℝ} (hr : 0 < r) (hu : u ≤ v) :
    (∫ p in Ioc 0 r ×ˢ Ioo u v, p.1) = (v-u)*r^2/2 := by
  have h := integral_prod_mul (μ := (volume : Measure ℝ).restrict (Ioc 0 r))
    (ν := (volume : Measure ℝ).restrict (Ioo u v)) (fun x => x) (fun _ => (1:ℝ))
  rw [Measure.prod_restrict,← intervalIntegral.integral_of_le hr.le,integral_id,
    setIntegral_const,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hu),smul_eq_mul] at h
  simp only [mul_one] at h
  exact h.trans (by ring)

end Sector

open Sector

/-- The area of the intersection of two central half-disks whose outward
normals make an angle in [0,π]. Both bounding diameters are included. -/
theorem sector_area {r a b : ℝ} (hr : 0 < r) (ha : a ≤ b) (hb : b ≤ a + π) :
    volume.real (Metric.closedBall (0:Plane) r ∩ {z | 0 ≤ proj (a:Angle) z} ∩
      {z | 0 ≤ proj (b:Angle) z}) = (π - (b-a)) * r^2 / 2 := by
  have hn (t : ℝ) : ∀ᵐ z ∂(volume : Measure Plane), proj (t : Angle) z ≠ 0 :=
    ae_iff.mpr (by simpa using level_null (t : Angle) 0)
  refine Eq.trans (b := volume.real (wedge r a b)) (measureReal_congr ?_) ?_
  · filter_upwards [hn a,hn b] with z h₁ h₂
    apply propext
    change ((_ ∧ 0 ≤ proj (a:Angle) z) ∧ 0 ≤ proj (b:Angle) z) ↔
      ((_ ∧ 0 < proj (a:Angle) z) ∧ 0 < proj (b:Angle) z)
    rw [le_iff_lt_or_eq,le_iff_lt_or_eq]
    simp [Ne.symm h₁,Ne.symm h₂]
  rw [wedge_integral ha hb,radial hr (by linarith)]
  ring

end
end PoissonPolygons.Pardon
