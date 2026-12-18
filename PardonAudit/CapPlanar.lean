module
public import PardonAudit.CapEuclidean
public import PoissonPolygons.Preliminaries.ProjectionCone

open MeasureTheory Real Module
noncomputable section
namespace PoissonPolygons
public section
namespace CapDepth

theorem factor_two : factor 2 (1/2) ^ (2*2) = 68 + 48*√2 := by
  obtain ⟨hq,hlt,he⟩ := root_spec (d:=2) (by decide) (τ:=1/2) (by constructor <;> norm_num)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hr : root 2 (1/2) = √2/2 := by
    apply (sq_eq_sq₀ hq (by positivity : 0 ≤ √2/2)).mp
    nlinarith
  have hf : factor 2 (1/2) = 2+√2 := by
    rw [factor,inv_eq_one_div,div_eq_iff (sub_pos.mpr hlt).ne',hr]
    nlinarith
  rw [hf, pow_mul, show (2+√2)^2 = 6+4*√2 by nlinarith]
  nlinarith

theorem factor_lt : 68 + 48*√2 < 136 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

end CapDepth
namespace Pardon
open Body

theorem half_depth (K : Body) (hv : 2 ≤ K.V) (a b : Angle)
    (hc : Half K hv a b) (p : Plane) (hp : p ∈ K.carrier) :
    depth b K p ≤ (68 + 48*√2) * max 1 (depth a K p) ∧
    depth a K p ≤ (68 + 48*√2) * max 1 (depth b K p) := by
  have nz (t : Angle) : proj t ≠ 0 := by
    intro h
    have H := proj_normal t
    rw [h] at H
    exact zero_ne_one H
  have hd : finrank ℝ Plane = 2 := by simp [Plane]
  have H := CapDepth.compare_depths volume (show 0 < finrank ℝ Plane by omega)
    K.compact.isBounded K.convex (nz a) (nz b) (s:=1) (τ:=1/2)
    ⟨by norm_num, show 1 < K.V by linarith⟩ (by constructor <;> norm_num)
    (a:=K.level a (one K hv)) (b:=K.level b (one K hv))
    (cap_area a K (one K hv)) (cap_area b K (one K hv))
    (by rw [mul_one]; exact le_of_eq hc.symm) p hp
  rw [hd,CapDepth.factor_two] at H
  exact H

theorem depth136 : DepthComparison 136 := by
  intro K hv a b _ _ h p hp
  have aux (t : Angle) : (68+48*√2)*max 1 (depth t K p) ≤ 136*(1+depth t K p) :=
    mul_le_mul CapDepth.factor_lt.le
      (max_le (le_add_of_nonneg_right (depth_bounds t K p).1) (by linarith))
      (le_max_of_le_left zero_le_one) (by norm_num)
  obtain ⟨h₁,h₂⟩ := half_depth K hv a b h p hp
  exact ⟨h₁.trans (aux a),h₂.trans (aux b)⟩

theorem lemma21_depth_homothety : ∃ H₀ : ℝ, 0 < H₀ ∧ DepthComparison H₀ :=
  ⟨136, by norm_num, depth136⟩

end Pardon
end
end PoissonPolygons
