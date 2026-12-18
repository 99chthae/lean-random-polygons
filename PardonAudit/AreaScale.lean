module
public import PardonAudit.AreaScaleFrame
open MeasureTheory Real Set
open scoped ENNReal symmDiff RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep.AreaScale
@[expose] public section
open Body

open scoped Pointwise
variable (K : Body) (r : Icc 0 K.V) (hr : 0 < (r:ℝ)) (hr' : (r:ℝ) < K.V)

local notation "R" => (r:ℝ)⁻¹
local notation "f" => dilate (inv_pos.mpr hr)
local notation "W" => K.scaled (inv_pos.mpr hr)

def mass (a b : ℝ) := ∫ t in a..b, Metric.diam (K.chord t r)^2

local notation "H" => large K r hr hr'

theorem length_scale (t : ℝ) :
    length W H t = √R * Metric.diam (K.chord t r) := by
  rw [length,chord_scale K r hr hr']
  change Metric.diam (√R • K.chord t r) = _
  rw [diam_smul₀,Real.norm_eq_abs,abs_of_pos (sqrt_pos.mpr (inv_pos.mpr hr))]

theorem mass_scale (a b : ℝ) :
    massI W H a b = R * mass K r a b := by
  unfold massI mass
  simp only [length_scale K r hr hr',mul_pow,Real.sq_sqrt (inv_pos.mpr hr).le,
    intervalIntegral.integral_const_mul]

theorem loss_scale (a b : ℝ) :
    2 * loss W H a b = R * volume.real (cap a K r ∆ cap b K r) := by
  rw [← diff_loss,cap_scale K r hr hr',cap_scale K r hr hr',← image_symmDiff (f).injective,dilate_area]

theorem equal_iff (a b : ℝ) :
    volume.real (cap a K r ∆ cap b K r) = mass K r a b / 4 ↔
      8 * loss W H a b = massI W H a b := by
  rw [mass_scale K r hr hr',← mul_right_inj' (inv_pos.mpr hr).ne',
    ← mul_div_assoc,← loss_scale K r hr hr']
  constructor <;> intro h <;> linarith

include hr hr' in
theorem quarter (a b : ℝ) (hab : a ≤ b) :
    volume.real (cap a K r ∆ cap b K r) ≤ mass K r a b / 4 := by
  have h := loss_global W H hab
  rw [mass_scale K r hr hr'] at h
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr hr)).mp
  rw [← mul_div_assoc,← loss_scale K r hr hr']
  linarith

end
end PoissonPolygons.Pardon.Sweep.AreaScale
