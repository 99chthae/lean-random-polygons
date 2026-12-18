module
public import PardonAudit.Example
public import PoissonPolygons.Preliminaries.Scaling
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
open MeasureTheory Real Set
open scoped ENNReal symmDiff RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep.Example
@[expose] public section
open Body

open scoped Pointwise

theorem hscale : 0 < π/2 := by positivity

def original := body.scaled hscale

theorem cancel : √(π/2) * radius = 1 := by
  rw [radius,← sqrt_mul hscale.le]
  have h := pi_pos
  rw [show (π/2)*(2/π) = 1 by field_simp, sqrt_one]

theorem original_set : original.carrier =
    convexHull ℝ (insert (!₂[-6/5,0] : Plane) (Metric.closedBall (0 : Plane) 1)) := by
  have ha : dilate hscale apex = (!₂[-6/5,0] : Plane) := by
    rw [dilate_apply]
    ext i
    fin_cases i <;> simp [apex]
    have e := cancel
    rw [sqrt_div pi_pos.le] at e
    nlinarith
  have hd : dilate hscale '' disk.carrier = Metric.closedBall (0 : Plane) 1 := by
    change √(π/2) • Metric.closedBall (0 : Plane) radius = _
    rw [smul_closedBall _ _ radius_pos.le,smul_zero,Real.norm_eq_abs,abs_of_pos
      (sqrt_pos.mpr hscale),cancel]
  change dilate hscale '' convexHull ℝ (insert apex disk.carrier) = _
  refine ((dilate hscale).toLinearEquiv.toLinearMap.image_convexHull _).trans ?_
  change convexHull ℝ (dilate hscale '' insert apex disk.carrier) = _
  rw [image_insert_eq,ha,hd]

theorem original_large : π < original.V := by
  rw [original,scaled_volume]
  nlinarith [mul_lt_mul_of_pos_left larger hscale]

theorem original_asymmetry :
    ¬ ∃ c : Plane, ∀ x ∈ original.carrier, c + c - x ∈ original.carrier := by
  rintro ⟨c,hc⟩
  apply nonsymmetric
  refine ⟨(dilate hscale).symm c,fun x hx => ?_⟩
  obtain ⟨z,hz,he⟩ : c+c-dilate hscale x ∈ dilate hscale '' body.carrier :=
    hc _ (show dilate hscale x ∈ dilate hscale '' body.carrier from mem_image_of_mem _ hx)
  have e := congrArg (dilate hscale).symm he
  simp only [map_sub,map_add,ContinuousLinearEquiv.symm_apply_apply] at e
  exact e ▸ hz

def target : Icc 0 original.V :=
  ⟨π/2,hscale.le,by linarith [original_large,pi_pos]⟩

theorem cut_map (t : ℝ) : cut t original 0 = dilate hscale '' cut t body 0 := by
  have h (x : Plane) : 0 ≤ proj t (dilate hscale x) ↔ 0 ≤ proj t x := by
    rw [dilate_apply,map_smul,smul_eq_mul,mul_nonneg_iff_of_pos_left (sqrt_pos.mpr hscale)]
  ext y
  constructor
  · rintro ⟨hp,x,hx,rfl⟩
    exact ⟨x,⟨(h x).mp hp,hx⟩,rfl⟩
  rintro ⟨x,⟨hp,hx⟩,rfl⟩
  exact ⟨(h x).mpr hp,mem_image_of_mem _ hx⟩

theorem original_level {t : ℝ} (ht : t ∈ Icc (-π/4) (π/4)) : original.level t target = 0 := by
  have hm : (0 : Plane) ∈ original.carrier := by
    change (0 : Plane) ∈ dilate hscale '' body.carrier
    exact ⟨0,incl disk_zero,map_zero _⟩
  refine ((level_exists_unique (t : Angle) original target.property).choose_spec.2 0
    ⟨⟨0,hm,map_zero _⟩,?_⟩).symm
  rw [tailArea,cut_map,dilate_area,cut_eq ht,← tailArea,disk_tail,mul_one]
  rfl


theorem original_cap {t : ℝ} (ht : t ∈ Icc (-π/4) (π/4)) :
    cap t original target = dilate hscale '' cap t body (one body larger.le) := by
  change cut t original (original.level t target) =
    dilate hscale '' cut t body (body.level t (one body larger.le))
  rw [original_level ht,level_zero ht,cut_map]

theorem original_overlap :
    volume.real (cap (-π/4 : ℝ) original target ∩ cap (π/4 : ℝ) original target) = π/4 := by
  have ha : -π/4 ≤ π/4 := by linarith [pi_pos]
  rw [original_cap ⟨le_rfl,ha⟩,original_cap ⟨ha,le_rfl⟩,← image_inter (dilate hscale).injective,
    dilate_area,show volume.real (cap (-π/4 : ℝ) body (one body larger.le) ∩
      cap (π/4 : ℝ) body (one body larger.le)) = 1/2 from half.1.2.2]
  ring

theorem original_length {t : ℝ} (ht : t ∈ Icc (-π/4) (π/4)) :
    Metric.diam (original.chord t target) = 2 := by
  have he : original.chord t target = dilate hscale '' body.chord t (one body larger.le) := by
    ext y
    simp only [chord,mem_setOf_eq,original_level ht,level_zero ht]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hp⟩
      change proj t (dilate hscale x) = 0 at hp
      rw [dilate_apply,map_smul,smul_eq_mul] at hp
      exact ⟨x,⟨hx,(mul_eq_zero.mp hp).resolve_left (sqrt_pos.mpr hscale).ne'⟩,rfl⟩
    rintro ⟨x,⟨hx,hp⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    dsimp only
    rw [dilate_apply,map_smul,hp,smul_zero]
  rw [he]
  change Metric.diam (√(π/2) • body.chord t (one body larger.le)) = _
  rw [diam_smul₀,Real.norm_eq_abs,abs_of_pos (sqrt_pos.mpr hscale)]
  change √(π/2) * body.ell larger.le t = _
  rw [ell_eq ht]
  nlinarith [cancel]

theorem original_mass :
    (∫ t in (-π/4 : ℝ)..(π/4), Metric.diam (original.chord t target)^2) = 2*π := by
  trans ∫ _ in (-π/4 : ℝ)..(π/4), (2:ℝ)^2
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [pi_pos] : -π/4 ≤ π/4)]
    exact fun _ ht => congrArg (·^2) (original_length ht)
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

end
end PoissonPolygons.Pardon.Sweep.Example
