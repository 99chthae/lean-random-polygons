module
public import PoissonPolygons.Preliminaries.GrowthIntro
public import PoissonPolygons.Preliminaries.GrowthIntroConcavity
public import PoissonPolygons.Preliminaries.GrowthIntroDeficit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set Real Filter Topology
noncomputable section
namespace PoissonPolygons.Body.Growth
@[expose] public section

def growth (h : ℝ → ℝ) (x : ℝ) := x*h x⁻¹

theorem growth_eq {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    growth h x = transform h (x^((3:ℝ)⁻¹)) := by
  have he : (x^((3:ℝ)⁻¹))^3 = x := by
    simpa using rpow_inv_natCast_pow hx.le (show 3 ≠ (0:ℕ) by decide)
  rw [growth,transform,inv_pow,he,div_inv_eq_mul,mul_comm]

theorem growth_compare {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ t ∈ Ioo 0 δ, 0 < h t) (hd : ContDiffOn ℝ 1 h (Ioo 0 δ))
    (hm : ∃ ε : ℝ, 0 < ε ∧ MonotoneOn (tube h) (Ioo 0 ε))
    (hl : Tendsto (fun t => tube h t / t) (𝓝[>] 0) atTop)
    {ι : Type} [Preorder ι] {u v : ι → ℝ} (hu : Comparable u v) (hv : Tendsto v atTop atTop) :
    Comparable (fun t => growth h (u t)) (fun t => growth h (v t)) := by
  obtain ⟨a,ha,hp,hmono,hc⟩ := transform_concavity hδ hh hd hm hl
  obtain ⟨A,B,hA,hB,H⟩ := concave_comparable ha hp hmono hc (hu.pow ((3:ℝ)⁻¹))
    ((tendsto_rpow_atTop (by positivity : 0 < (3:ℝ)⁻¹)).comp hv)
  obtain ⟨c,_,hc,_,G⟩ := hu
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [H,G] with x hx h'
  rw [growth_eq h'.1,growth_eq ((mul_pos hc h'.1).trans_le h'.2.1)]
  exact hx

theorem growth_stable {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ t ∈ Ioo 0 δ, 0 < h t) (hd : ContDiffOn ℝ 1 h (Ioo 0 δ))
    (hm : ∃ ε : ℝ, 0 < ε ∧ MonotoneOn (tube h) (Ioo 0 ε))
    (hl : Tendsto (fun t => tube h t / t) (𝓝[>] 0) atTop)
    {v : ℝ} (hv : 0 < v) : Stable v (growth h) := by
  have h₀ : Stable v id := by
    simpa only [show profile 1 0 = id from by funext x; simp [profile]] using profile_stable hv 1 0
  exact ⟨growth_compare hδ hh hd hm hl h₀.1 tendsto_id,growth_compare hδ hh hd hm hl h₀.2 tendsto_id⟩

end
end PoissonPolygons.Body.Growth
