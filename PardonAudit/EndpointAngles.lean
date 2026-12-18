module
public import PardonAudit.Through

open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section

/-- The polar angle is used only in identities multiplied by the norm,
so the arbitrary value at zero is harmless. -/
def polar (z : Plane) := (polarCoord z).arg
def transverse (z : Plane) := polar z + π/2

def cross2 (x y : Plane) := x 0 * y 1 - x 1 * y 0

theorem polar_eq (z : Plane) : ‖z‖ • normal (polar z) = z := by
  have he := congrArg (fun x : Plane => ‖x‖) (polar_repr z)
  simp only [norm_smul,norm_normal,mul_one,norm_norm] at he
  rw [← he]
  exact polar_repr z

theorem proj_polar (t : ℝ) (z : Plane) :
    proj t z = ‖z‖ * cos (t - polar z) := by
  calc
    _ = proj t (‖z‖ • normal (polar z)) := congrArg (proj t) (polar_eq z).symm
    _ = _ := by
      rw [map_smul,smul_eq_mul,VisibleArc.proj_real,cos_sub]
      simp [normal]

theorem cross2_transverse (z w : Plane) :
    cross2 z w = ‖z‖ * proj (transverse z) w := by
  calc
    _ = cross2 (‖z‖ • normal (polar z)) w := congrArg (fun x => cross2 x w) (polar_eq z).symm
    _ = _ := by
      rw [VisibleArc.proj_real]
      simp [cross2,normal,transverse,cos_add,sin_add]
      ring

theorem cross2_coords (t : ℝ) (z w : Plane) :
    cross2 z w = proj t z * proj ((t + π/2 : ℝ) : Angle) w -
      proj t w * proj ((t + π/2 : ℝ) : Angle) z := by
  simp only [cross2,VisibleArc.proj_real,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two]
  linear_combination -(z 0 * w 1 - z 1 * w 0) * (sin_sq_add_cos_sq t)

theorem chord_height {z w : Plane} {t : ℝ} (he : proj t z = proj t w) :
    dist z w * |proj t z| ≤ |cross2 z w| := by
  have hp : proj t (z - w) = 0 := by rw [map_sub,he,sub_self]
  have h := VisibleArc.proj_turn t (polar (z-w)) (z-w)
  rw [hp,mul_zero,zero_add,proj_polar (polar (z-w)) (z-w),sub_self,cos_zero,mul_one,
    map_sub] at h
  have hl := congrArg abs h
  rw [abs_of_nonneg (norm_nonneg _),abs_mul] at hl
  rw [cross2_coords t,← he,← mul_sub,abs_mul,abs_sub_comm,dist_eq_norm,mul_comm]
  exact mul_le_mul_of_nonneg_left (hl.le.trans (mul_le_of_le_one_left (abs_nonneg _)
    (abs_sin_le_one _))) (abs_nonneg _)

/-- The sine of a separation is bounded by the two individual projections
after multiplication by the witness norm. This avoids any branch of the angle. -/
theorem sine_proj (t b : ℝ) (z : Plane) :
    ‖z‖ * |sin (t-b)| ≤ |proj t z| + |proj b z| := by
  have he : ‖z‖ * sin (t-b) =
      proj b z * sin (t - polar z) - proj t z * sin (b - polar z) := by
    rw [proj_polar,proj_polar,show t-b = (t-polar z)-(b-polar z) by ring,
      sin_sub (t-polar z) (b-polar z)]
    ring
  rw [← abs_of_nonneg (norm_nonneg z),← abs_mul,he,add_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

theorem proj_close_of_neg {t b : ℝ} {z : Plane} (h : proj b z < 0)
    (hs : 0 ≤ sin (b-t) * proj ((t + π/2 : ℝ) : Angle) z) :
    |proj b z| ≤ |proj t z| := by
  rw [abs_of_neg h,VisibleArc.proj_turn t b z]
  have hh : |cos (b-t) * proj t z| ≤ |proj t z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  linarith [(abs_le.mp hh).1]

theorem near_of_proj {t b L : ℝ} {z : Plane} (hL : 0 ≤ L)
    (hz : L ≤ 2 * ‖z‖) (hh : L * |proj t z| ≤ 4) (hb : L * |proj b z| ≤ 4) :
    L^2 * |sin (t-b)| ≤ 16 := by
  calc
    _ ≤ L * (2 * ‖z‖) * |sin (t-b)| :=
      mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_left hz hL) (abs_nonneg _)
    _ = 2 * L * (‖z‖ * |sin (t-b)|) := by ring
    _ ≤ 2 * L * (|proj t z| + |proj b z|) :=
      mul_le_mul_of_nonneg_left (sine_proj _ _ _) (by positivity)
    _ ≤ _ := by linarith

theorem near_fixed {t L : ℝ} {z w : Plane} (hL : 0 ≤ L)
    (hz : L ≤ 2 * ‖z‖) (hh : L * |proj t z| ≤ 4)
    (hw : ‖z‖ ≤ ‖w‖) (ha : |cross2 w z| ≤ 2) :
    L^2 * |sin (t-transverse w)| ≤ 16 := by
  apply near_of_proj hL hz hh
  rw [cross2_transverse,abs_mul,abs_of_nonneg (norm_nonneg _)] at ha
  have h : L ≤ 2 * ‖w‖ := by linarith
  linarith [mul_le_mul_of_nonneg_right h (abs_nonneg (proj (transverse w) z))]

theorem near_outside {u v t L : ℝ} {z : Plane} (hL : 0 ≤ L)
    (hz : L ≤ 2 * ‖z‖) (hh : L * |proj t z| ≤ 4) (hv : v ≤ u + π) (ht : t ∈ Icc u v)
    (hu' : proj u z < 0) (hv' : proj v z < 0) :
    L^2 * |sin (t-u)| ≤ 16 ∨ L^2 * |sin (t-v)| ≤ 16 := by
  rcases le_total (proj ((t + π/2 : ℝ) : Angle) z) 0 with hn|hn
  · have hs : sin (u-t) ≤ 0 := by
      rw [← neg_sub t u,sin_neg,neg_nonpos]
      exact sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.1) (by linarith [ht.2])
    have h := proj_close_of_neg (t := t) hu' (mul_nonneg_of_nonpos_of_nonpos hs hn)
    exact Or.inl (near_of_proj hL hz hh ((mul_le_mul_of_nonneg_left h hL).trans hh))
  have hs : 0 ≤ sin (v-t) :=
    sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2) (by linarith [ht.1])
  have h := proj_close_of_neg (t := t) hv' (mul_nonneg hs hn)
  exact Or.inr (near_of_proj hL hz hh ((mul_le_mul_of_nonneg_left h hL).trans hh))

end
end PoissonPolygons.Pardon
