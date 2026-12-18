module
public import PoissonPolygons.Preliminaries.GrowthIntroOrder
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv
open Set Real Filter Topology
noncomputable section
namespace PoissonPolygons.Body.Growth
@[expose] public section

/-- The quantity in Thäle–Winter (13), defined locally near zero. -/
def tube (h : ℝ → ℝ) (t : ℝ) := -t^2 * deriv (fun s => h (s^3)/s^3) t

def transform (h : ℝ → ℝ) (y : ℝ) := h (y⁻¹^3) / y⁻¹^3

theorem transform_deriv {h : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hd : DifferentiableAt ℝ h (y⁻¹^3)) :
    HasDerivAt (transform h) (tube h y⁻¹) y := by
  let f := fun t : ℝ => h (t^3)/t^3
  have hf : DifferentiableAt ℝ f y⁻¹ :=
    (hd.comp (f := fun t : ℝ => t^3) (y⁻¹) ((differentiableAt_id (𝕜 := ℝ) (x := y⁻¹)).pow 3)).div ((differentiableAt_id (𝕜 := ℝ) (x := y⁻¹)).pow 3) (by
      change y⁻¹^3 ≠ 0
      positivity)
  have he := hf.hasDerivAt.comp y (hasDerivAt_inv hy.ne')
  rw [mul_comm,← inv_pow] at he
  exact he

/-- Only monotonicity and eventual positivity of the tube proxy are needed. -/
theorem transform_concavity {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ t ∈ Ioo 0 δ, 0 < h t) (hd : ContDiffOn ℝ 1 h (Ioo 0 δ))
    (hm : ∃ ε : ℝ, 0 < ε ∧ MonotoneOn (tube h) (Ioo 0 ε))
    (hl : Tendsto (fun t => tube h t / t) (𝓝[>] 0) atTop) :
    ∃ a : ℝ, 0 < a ∧ (∀ y ∈ Ici a, 0 < transform h y) ∧
      MonotoneOn (transform h) (Ici a) ∧ ConcaveOn ℝ (Ici a) (transform h) := by
  obtain ⟨ε,hε,hm⟩ := hm
  have hi : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
  have he : Tendsto (fun y : ℝ => y⁻¹^3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3
  have H : ∀ᶠ y : ℝ in atTop, 0 < y ∧ y⁻¹ ∈ Ioo 0 ε ∧ y⁻¹^3 ∈ Ioo 0 δ ∧
      0 < tube h y⁻¹ := by
    filter_upwards [eventually_gt_atTop 0,hi.mono_right nhdsWithin_le_nhds |>.eventually
      (gt_mem_nhds hε),he.eventually (gt_mem_nhds hδ),
      (hl.comp hi).eventually (eventually_gt_atTop 0)] with y hy hy' hδ' h
    exact ⟨hy,⟨by positivity,hy'⟩,⟨by positivity,hδ'⟩,
      (div_pos_iff_of_pos_right (inv_pos.mpr hy)).mp h⟩
  obtain ⟨a,ha⟩ := eventually_atTop.1 H
  have hD (y : ℝ) (hy : y ∈ Ici a) : HasDerivAt (transform h) (tube h y⁻¹) y :=
    transform_deriv (ha y hy).1
      ((hd.differentiableOn_one _ (ha y hy).2.2.1).differentiableAt
        (isOpen_Ioo.mem_nhds (ha y hy).2.2.1))
  have hs : DifferentiableOn ℝ (transform h) (Ici a) :=
    fun y hy => (hD y hy).differentiableAt.differentiableWithinAt
  refine ⟨a,(ha a le_rfl).1,fun y hy => div_pos (hh _ (ha y hy).2.2.1)
    (ha y hy).2.2.1.1,monotoneOn_of_deriv_nonneg (convex_Ici _) hs.continuousOn
    (hs.mono interior_subset) ?_,AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    hs.continuousOn (hs.mono interior_subset) ?_⟩
  · intro y hy
    rw [(hD y (interior_subset hy)).deriv]
    exact (ha y (interior_subset hy)).2.2.2.le
  intro x hx y hy hxy
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  rw [(hD x hx').deriv,(hD y hy').deriv]
  exact hm (ha y hy').2.1 (ha x hx').2.1 ((inv_le_inv₀ (ha y hy').1 (ha x hx').1).mpr hxy)

end
end PoissonPolygons.Body.Growth
