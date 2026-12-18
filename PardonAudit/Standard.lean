module
public import PardonAudit.StandardWidth
public import PardonAudit.Normalize

open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Lift

/-- A positive multiple of e(s) as the image of the tangent determines
both the oriented half-plane and the stretch of every parallel chord. -/
theorem align_tangent {T : Transform} (hd : (lin T).det = 1) {t s m d : ℝ}
    (hm : 0 < m) (hd' : 0 < d)
    (he : lin T (d⁻¹ • (m • e t)) = e s) :
    Carries T (n t) (n s) ∧ ‖w T t‖ * m = d := by
  have hw : w T t = (d/m) • e s := by
    rw [← he,map_smul,map_smul,smul_smul,smul_smul,
      show d/m * d⁻¹ * m = 1 by field_simp,one_smul]
    rfl
  have hn : ‖w T t‖ = d/m := by
    rw [hw,norm_smul,norm_e,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact ⟨carries hd (by rw [hn,hw]),by rw [hn,div_mul_cancel₀ _ hm.ne']⟩

/-- The oriented pair of tangent vectors with lengths m and k spans a
positive-area parallelogram. Normalizing both by its square-root area
gives a special linear frame. -/
theorem align_pair {t u m k : ℝ} (ht : t < u) (hu : u < t+π)
    (hm : 0 < m) (hk : 0 < k) :
    ∃ T : Transform, (lin T).det = 1 ∧ Carries T (n t) firstDir ∧
      Carries T (n u) secondDir ∧ ‖w T t‖ * m = ‖w T u‖ * k := by
  let L := Frame.axes (m • e t) (k • e u)
  have he : L.det = m*k*sin (u-t) := by
    rw [Frame.axes_det,← cross_unit]
    simp only [Frame.cross,cross,PiLp.smul_apply,smul_eq_mul]
    ring
  have hp : 0 < L.det := by
    rw [he]
    exact mul_pos (mul_pos hm hk) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  let d := √L.det
  have hd : 0 < d := sqrt_pos.mpr hp
  have hdet : (d⁻¹ • L).det = 1 := by
    rw [LinearMap.det_smul,finrank_euclideanSpace_fin,inv_pow,
      show d^2 = L.det from sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  obtain ⟨T,hT,h⟩ := Frame.inverse_affine hdet 0
  have hinv (x : Plane) : lin T (d⁻¹ • L x) = x := by
    have h₀ : T 0 = 0 := by simpa using h 0
    rw [← sub_zero (d⁻¹ • L x),lin_sub,h₀,sub_zero]
    simpa only [zero_add,LinearMap.smul_apply] using h x
  have h₁ : L (e 0) = m • e t := by simp [L,Frame.axes_apply,e]
  have h₂ : L (e (π/2)) = k • e u := by simp [L,Frame.axes_apply,e]
  obtain ⟨h₃,h₄⟩ := align_tangent (t := t) (s := 0) hT hm hd (h₁ ▸ hinv (e 0))
  obtain ⟨h₅,h₆⟩ := align_tangent (t := u) (s := π/2) hT hk hd (h₂ ▸ hinv (e (π/2)))
  exact ⟨T,hT,h₃,h₅,h₄.trans h₆.symm⟩

/-- Pardon §6 before (6.3). The overlap and compatibility restrictions
are unnecessary for the frame construction. The two containers can be
different, and neither needs to be closed. -/
theorem standardPosition : StandardPosition := by
  intro S U hs hu vs vu t u ht htu x y _ _ hx hy _ _ _
  change depthAt S (n t) x = 1 at hx
  change depthAt U (n u) y = 1 at hy
  have hm := width_pos (t := t) (x := x) hs (by rw [hx]; norm_num)
    (by rw [hx]; linarith)
  have hk := width_pos (t := u) (x := y) hu (by rw [hy]; norm_num)
    (by rw [hy]; linarith)
  obtain ⟨T,hT,h₁,h₂,he⟩ := align_pair ht htu hm hk
  exact ⟨T,hT,h₁,h₂,(width_image h₁ hs.1 x).trans
    (he.trans (width_image h₂ hu.1 y).symm)⟩

end
end PoissonPolygons.Pardon
