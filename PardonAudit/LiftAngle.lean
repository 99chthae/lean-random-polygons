module
public import PardonAudit.LiftBase
open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons.Pardon.Lift
@[expose] public section

variable (T : Transform) (u : ℝ)
def X (t : ℝ) := cos u * w T t 0 + sin u * w T t 1
def Y (t : ℝ) := cos u * w T t 1 - sin u * w T t 0
def F (t : ℝ) := u + (π/2 - arctan (X T u t / Y T u t))

theorem wr (hd : (lin T).det = 1) (t s : ℝ) :
    X T u t * Y T u s - Y T u t * X T u s = sin (s-t) := by
  rw [← cross_unit,← det_cross T hd]
  change _ = cross (w T t) (w T s)
  unfold X Y cross
  linear_combination (w T t 0 * w T s 1 - w T t 1 * w T s 0) * cos_sq_add_sin_sq u

theorem sq_norm (t : ℝ) : X T u t ^ 2 + Y T u t ^ 2 = ‖w T t‖^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,X,Y]
  linear_combination (w T t 0 ^ 2 + w T t 1 ^ 2) * cos_sq_add_sin_sq u

theorem direction {t : ℝ} (hy : 0 < Y T u t) : w T t = ‖w T t‖ • e (F T u t) := by
  let d := √(1+(X T u t / Y T u t)^2)
  have hp : 0 < d := by unfold d; positivity
  have hh : w T t = (Y T u t * d) • e (F T u t) := by
    ext i
    fin_cases i <;> simp [e,F,cos_add,sin_add,cos_sub,sin_sub,sin_arctan,cos_arctan]
    all_goals
      rw [show √(1+(X T u t / Y T u t)^2) = d from rfl]
      field_simp
      unfold X Y
    · linear_combination -(w T t 0) * cos_sq_add_sin_sq u
    · linear_combination -(w T t 1) * cos_sq_add_sin_sq u
  have he := congrArg norm hh
  rw [norm_smul,norm_e,mul_one,Real.norm_of_nonneg (by positivity)] at he
  rwa [he]

theorem derivative (hd : (lin T).det = 1) {t : ℝ} (hy : 0 < Y T u t) :
    HasDerivAt (F T u) (1 / ‖w T t‖^2) t := by
  have hx : HasDerivAt (X T u) (X T u (t+π/2)) t :=
    ((w_deriv T 0 t).const_mul (cos u)).add ((w_deriv T 1 t).const_mul (sin u))
  have hz : HasDerivAt (Y T u) (Y T u (t+π/2)) t :=
    ((w_deriv T 1 t).const_mul (cos u)).sub ((w_deriv T 0 t).const_mul (sin u))
  have h := wr T u hd t (t+π/2)
  rw [add_sub_cancel_left,sin_pi_div_two] at h
  convert ((((hx.div hz hy.ne').arctan).const_sub (π/2)).const_add u) using 1
  simp only [Pi.div_apply, ← sq_norm T u]
  have he : X T u (t+π/2) * Y T u t - X T u t * Y T u (t+π/2) = -1 := by linarith
  rw [he]
  field_simp
  ring
end
end PoissonPolygons.Pardon.Lift
