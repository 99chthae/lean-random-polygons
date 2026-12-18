module
public import PardonAudit.CapScale
public import Mathlib.MeasureTheory.Measure.Real
open MeasureTheory Set Module AffineMap
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.CapDepth
@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E}

variable {f g : E →ᴬ[ℝ] ℝ} {s τ : ℝ}

/-- If a point violates the bound, a smaller copy of the first cap would
fit in its difference with the second, exceeding the permitted volume. -/
theorem on_cap (hd : 0 < finrank ℝ E) (hc : IsCompact S) (hv : Convex ℝ S)
    (hg : ∀ x ∈ S, 0 ≤ g x) (ht : τ ∈ Ioc (0:ℝ) 1) (hs : 0 < s)
    (hu : μ.real (below S f 1) = s)
    (ho : τ*s ≤ μ.real (below S f 1 ∩ below S g 1)) :
    ∀ x ∈ below S f 1, g x ≤ factor (finrank ℝ E) τ := by
  intro x hx
  by_contra! h
  obtain ⟨r,hr,hr',ht',he⟩ := choose_ratio hd ht h
  have sub : homothety x r '' below S f 1 ⊆ below S f 1 \ below S g 1 := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨inside_below hv hx hy hr.le hr'.le,fun hh => ?_⟩
    have hh' : g (homothety x r y) ≤ 1 := hh.1
    rw [affine_eval] at hh'
    linarith [mul_nonneg hr.le (hg y hy.2)]
  have hf : μ (below S f 1) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right hc.measure_ne_top
  have hmeas : MeasurableSet (below S g 1) :=
    (isClosed_le g.continuous continuous_const).measurableSet.inter hc.measurableSet
  have hsum := measureReal_diff_add_inter hmeas hf
  have ha := measureReal_mono sub (measure_ne_top_of_subset diff_subset hf)
  rw [image_volume μ x hr.le,hu] at ha
  linarith [mul_lt_mul_of_pos_right he hs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem extend_control (hv : Convex ℝ S) (hz : ∃ z ∈ S, f z = 0)
    (hg : ∀ x ∈ S, 0 ≤ g x) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ x ∈ below S f 1, g x ≤ B) :
    ∀ x ∈ S, max 1 (g x) ≤ B * max 1 (f x) := by
  obtain ⟨z,hz,hz'⟩ := hz
  intro x hx
  let F := max 1 (f x)
  have h₁ : 1 ≤ F := le_max_left _ _
  have hp := zero_lt_one.trans_le h₁
  have hi := inv_pos.mpr hp
  have hi' := (inv_le_one₀ hp).mpr h₁
  have hy : homothety z F⁻¹ x ∈ below S f 1 := by
    refine ⟨?_,inside hv hz hx hi.le hi'⟩
    change f _ ≤ 1
    rw [affine_eval,hz',mul_zero,zero_add,inv_mul_le_iff₀ hp,mul_one]
    exact le_max_right _ _
  have hh := h _ hy
  rw [affine_eval] at hh
  apply max_le (one_le_mul_of_one_le_of_one_le hB h₁)
  change g x ≤ B * F
  rw [mul_comm,← inv_mul_le_iff₀ hp]
  exact le_trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hi') (hg z hz))) hh

/-- Sublevel comparison after the pointwise estimates in both directions. -/
theorem volume_control (hc : IsCompact S) (hv : Convex ℝ S)
    (hz : ∃ z ∈ S, f z = 0) {B : ℝ} (hB : 1 ≤ B)
    (hfg : ∀ x ∈ S, max 1 (g x) ≤ B * max 1 (f x))
    (hgf : ∀ x ∈ S, max 1 (f x) ≤ B * max 1 (g x)) (p : E) (hp : p ∈ S) :
    μ.real (below S g (g p)) ≤ B^(2*finrank ℝ E) *
      max (μ.real (below S f 1)) (μ.real (below S f (f p))) := by
  obtain ⟨z,hz,hz'⟩ := hz
  have hB' := zero_lt_one.trans_le hB
  have hsq := sq_pos_of_pos hB'
  have sub : homothety z (B^2)⁻¹ '' below S g (g p) ⊆ below S f (max 1 (f p)) := by
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    refine ⟨?_,inside hv hz hx' (inv_pos.mpr hsq).le ((inv_le_one₀ hsq).mpr (one_le_pow₀ hB))⟩
    change f _ ≤ _
    rw [affine_eval,hz',mul_zero,zero_add,inv_mul_le_iff₀ hsq,sq,mul_assoc]
    exact (le_max_right _ _).trans ((hgf x hx').trans (mul_le_mul_of_nonneg_left
      ((max_le_max le_rfl (show g x ≤ g p from hx)).trans (hfg p hp)) hB'.le))
  have h := measureReal_mono (μ := μ) sub (measure_ne_top_of_subset inter_subset_right hc.measure_ne_top)
  rw [image_volume μ z (inv_pos.mpr hsq).le,inv_pow,inv_mul_le_iff₀ (by positivity)] at h
  rw [pow_mul]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total (f p) 1 with hp'|hp'
  · rw [max_eq_left hp']
    exact le_max_left _ _
  · rw [max_eq_right hp']
    exact le_max_right _ _
end
end PoissonPolygons.CapDepth
