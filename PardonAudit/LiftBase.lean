module
public import PoissonPolygons.Preliminaries.Reflection
public import PoissonPolygons.Preliminaries.Visible
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.LinearCombination

open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons.Pardon.Lift
@[expose] public section

def cross (x y : Plane) := x 0 * y 1 - x 1 * y 0

def e (t : ℝ) : Plane := !₂[cos t,sin t]

theorem lin_coord (T : Transform) (p : Plane) (i : Fin 2) :
    lin T p i = p 0 * lin T !₂[1,0] i + p 1 * lin T !₂[0,1] i := by
  have he : p = p 0 • (!₂[1,0] : Plane) + p 1 • (!₂[0,1] : Plane) := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  rfl

theorem det_cross (T : Transform) (hd : (lin T).det = 1) (p q : Plane) :
    cross (lin T p) (lin T q) = cross p q := by
  have h : cross (lin T !₂[1,0]) (lin T !₂[0,1]) = 1 := by
    rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 2)), Matrix.det_fin_two] at hd
    simp only [LinearMap.toMatrix_apply, PiLp.basisFun_repr] at hd
    have h₀ : (PiLp.basisFun 2 ℝ (Fin 2)) 0 = (!₂[1,0] : Plane) := by
      ext i
      fin_cases i <;> simp [PiLp.basisFun_apply]
    have h₁ : (PiLp.basisFun 2 ℝ (Fin 2)) 1 = (!₂[0,1] : Plane) := by
      ext i
      fin_cases i <;> simp [PiLp.basisFun_apply]
    rw [h₀,h₁] at hd
    unfold cross; linarith
  unfold cross at *
  simp only [lin_coord T p,lin_coord T q]
  linear_combination (p 0*q 1 - p 1*q 0) * h

theorem cross_unit (a b : ℝ) : cross (e a) (e b) = sin (b-a) := by
  simp [cross,e,sin_sub,mul_comm]

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  simp [EuclideanSpace.norm_eq,Fin.sum_univ_two,e,cos_sq_add_sin_sq]

def n (t : ℝ) : Angle := ((t + π/2 : ℝ) : Angle)

theorem proj_cross (t : ℝ) (p : Plane) : proj (n t) p = cross (e t) p := by
  rw [n,VisibleArc.proj_real]
  simp [cross,e,cos_add,sin_add]
  ring

def w (T : Transform) (t : ℝ) := lin T (e t)

theorem w_pos (T : Transform) (t : ℝ) : 0 < ‖w T t‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hz : e t = 0 := T.toAffineEquiv.linear.injective
    (show lin T (e t) = lin T 0 by rw [map_zero]; exact h)
  simpa [hz] using norm_e t

theorem ray (T : Transform) (a : ℝ) : ∃ b : ℝ, w T a = ‖w T a‖ • e b := by
  let z : ℂ := ⟨w T a 0,w T a 1⟩
  have he : ‖w T a‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def,Complex.normSq_apply]
    simp [Fin.sum_univ_two,z,sq]
  refine ⟨z.arg,?_⟩
  rw [he]
  ext i
  fin_cases i <;> simp [e,z]

theorem w_deriv (T : Transform) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun x => w T x i) (w T (t+π/2) i) t := by
  have hw (s : ℝ) : w T s i = cos s * lin T !₂[1,0] i + sin s * lin T !₂[0,1] i := lin_coord T (e s) i
  simp only [hw,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two]
  convert ((hasDerivAt_cos t).mul_const (lin T !₂[1,0] i)).add
    ((hasDerivAt_sin t).mul_const (lin T !₂[0,1] i)) using 1
  simp

end
end PoissonPolygons.Pardon.Lift
