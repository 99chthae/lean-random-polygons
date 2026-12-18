module
public import PoissonPolygons.Preliminaries.GrowthIntroProfile
public import Mathlib.Analysis.Convex.Slope
open Set Real Filter Topology
noncomputable section
namespace PoissonPolygons.Body.Growth
@[expose] public section

theorem concave_bound {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hp : ∀ t ∈ Ici a, 0 < f t) (hm : MonotoneOn f (Ici a))
    (hc : ConcaveOn ℝ (Ici a) f) {x y C : ℝ} (hx : 2*a ≤ x) (hy : 2*a ≤ y)
    (hC : 0 < C) (h : y ≤ C*x) : f y ≤ (1+2*C)*f x := by
  have hx' : a < x := by linarith
  have hy' : a < y := by linarith
  have hf := hp x hx'.le
  rcases le_or_gt y x with h'|h'
  · exact (hm hy'.le hx'.le h').trans (le_mul_of_one_le_left hf.le (by linarith))
  have hs := (div_le_div_iff₀ (sub_pos.mpr h') (sub_pos.mpr hx')).mp
    (hc.slope_anti_adjacent (self_mem_Ici) hy'.le hx' h')
  have hf' := hm hx'.le hy'.le h'.le
  have hh : (f y-f x)*(x/2) ≤ f x*(C*x) := calc
    _ ≤ (f y-f x)*(x-a) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ (f x-f a)*(y-x) := hs
    _ ≤ _ := mul_le_mul (sub_le_self _ (hp a self_mem_Ici).le) (by linarith)
      (by linarith) hf.le
  apply (mul_le_mul_iff_left₀ (ha.trans hx')).mp
  linarith

theorem concave_comparable {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hp : ∀ t ∈ Ici a, 0 < f t) (hm : MonotoneOn f (Ici a))
    (hc : ConcaveOn ℝ (Ici a) f) {ι : Type} [Preorder ι] {u v : ι → ℝ}
    (hu : Comparable u v) (hv : Tendsto v atTop atTop) :
    Comparable (fun t => f (u t)) (fun t => f (v t)) := by
  obtain ⟨A,B,hA,hB,H⟩ := hu
  refine ⟨(1+2*A⁻¹)⁻¹,1+2*B,by positivity,by positivity,?_⟩
  filter_upwards [H,hv.eventually (eventually_ge_atTop (2*a)),
    (hv.const_mul_atTop hA).eventually (eventually_ge_atTop (2*a))] with x hx h₁ h₂
  have h₃ := h₂.trans hx.2.1
  refine ⟨hp _ (show a ≤ v x by linarith),?_,concave_bound ha hp hm hc h₁ h₃ hB hx.2.2⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  exact concave_bound ha hp hm hc h₃ h₁ (inv_pos.mpr hA)
    ((le_inv_mul_iff₀ hA).mpr hx.2.1)

end
end PoissonPolygons.Body.Growth
