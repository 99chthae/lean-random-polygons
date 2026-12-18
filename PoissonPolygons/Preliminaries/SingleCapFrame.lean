module
public import PardonAudit.Normalize
public import PoissonPolygons.Preliminaries.Normalized
open MeasureTheory Set Real TopologicalSpace
noncomputable section
namespace PoissonPolygons.Pardon.Frame
public section

theorem transverse {a : Angle} {v u : Plane}
    (hv : v ≠ 0) (he : proj a v = 0) (hu : 0 < proj a u) : cross v u ≠ 0 := by
  induction a using Angle.induction_on
  rename_i a
  intro h
  unfold cross at h
  rw [VisibleArc.proj_real] at he hu
  apply hv
  ext i
  apply mul_right_cancel₀ hu.ne'
  rw [PiLp.zero_apply,zero_mul]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · linear_combination u 0 * he + sin a * h
  · linear_combination u 1 * he - cos a * h

/-- Above a positively oriented base with endpoints p and q, normalize the
apex to lie above the midpoint. The image height is twice the triangle area. -/
theorem apex_frame {a : Angle} {p q z : Plane}
    (he : proj a q = proj a p) (hz : proj a p < proj a z)
    (hd : 0 < cross (q-p) (z-p)) :
    ∃ (T : Transform) (h m : ℝ), (lin T).det = 1 ∧ 0 < h ∧ 0 < m ∧
      T z = !₂[1/2,h] ∧ (∀ x, T (p + x • (q-p)) = !₂[x,0]) ∧
      ∀ x, proj a x = proj a p + (T x) 1 * m := by
  let D := cross (q-p) (z-p)
  let v := q-p
  let w := D⁻¹ • (z-p-(1/2:ℝ) • v)
  have hd' : D ≠ 0 := hd.ne'
  have hL : (axes v w).det = 1 := by
    rw [axes_det]
    simp only [w,cross,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    field_simp
    simp only [D,v,cross,PiLp.sub_apply]
    ring
  obtain ⟨T,ht,h⟩ := inverse_affine hL p
  have hw : 0 < proj a w := by
    have hu : 0 < D := hd
    simp only [w,v,map_smul,map_sub,he,sub_self,mul_zero,sub_zero,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hu) (sub_pos.mpr hz)
  refine ⟨T,D,proj a w,ht,hd,hw,?_,?_,?_⟩
  · have eq : p + axes v w !₂[1/2,D] = z := by
      rw [axes_apply]
      change p + ((1/2:ℝ) • v + D • (D⁻¹ • (z-p-(1/2:ℝ) • v))) = z
      rw [smul_smul,mul_inv_cancel₀ hd',one_smul]
      abel
    exact (congrArg T eq.symm).trans (h _)
  · intro x
    simpa [axes_apply,v] using h !₂[x,0]
  intro x
  have hx := T.injective (h (T x))
  rw [axes_apply] at hx
  conv_lhs => rw [← hx]
  simp [v,he]

end
end PoissonPolygons.Pardon.Frame
