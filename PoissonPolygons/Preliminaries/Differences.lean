module
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Insertion differences and their moments

The insertion map is a parameter. Set insertion and addition of a Dirac
mass are separate applications. No equivalence of their laws is used here.
-/

open MeasureTheory Finset
noncomputable section
namespace PoissonPolygons
@[expose] public section

variable {X Ω : Type*} (τ : X → Ω → Ω) (H : Ω → ℝ)

def delta (x : X) (ω : Ω) : ℝ := H (τ x ω) - H ω

def delta₂ (x y : X) : Ω → ℝ := delta τ (delta τ H x) y

theorem delta_center (c : ℝ) (x : X) :
    delta τ (fun ω => H ω - c) x = delta τ H x := by
  ext ω
  exact sub_sub_sub_cancel_right _ _ _

theorem delta₂_center (c : ℝ) (x y : X) :
    delta₂ τ (fun ω => H ω - c) x y = delta₂ τ H x y := by
  rw [delta₂, delta_center]
  rfl

variable {ι : Type*} [Fintype ι] (F : ι → Ω → ℝ)

theorem delta_sum (x : X) :
    delta τ (∑ i, F i) x = ∑ i, delta τ (F i) x := by
  ext ω
  simp only [delta, sum_apply, sum_sub_distrib]

theorem delta₂_sum (x y : X) :
    delta₂ τ (∑ i, F i) x y = ∑ i, delta₂ τ (F i) x y := by
  rw [delta₂, delta_sum, delta_sum]
  rfl

variable [MeasurableSpace X] [MeasurableSpace Ω]

theorem measurable_delta (hτ : Measurable (Function.uncurry τ)) (hH : Measurable H) :
    Measurable (Function.uncurry (delta τ H)) :=
  (hH.comp hτ).sub (hH.comp measurable_snd)

theorem measurable_delta₂ (hτ : Measurable (Function.uncurry τ)) (hH : Measurable H) :
    Measurable (fun p : (X × X) × Ω => delta₂ τ H p.1.1 p.1.2 p.2) := by
  have hx : Measurable (fun p : (X × X) × Ω => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : (X × X) × Ω => τ p.1.2 p.2) :=
    hτ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hd := measurable_delta τ H hτ hH
  exact (hd.comp (hx.prodMk hy)).sub (hd.comp (hx.prodMk measurable_snd))

variable {P : Measure Ω}

theorem minkowski_four {M : ℝ} {w : ι → ℝ}
    (h : ∀ i, MemLp (F i) 4 P ∧ lpNorm (F i) 4 P ≤ M * w i) :
    MemLp (∑ i, F i) 4 P ∧ lpNorm (∑ i, F i) 4 P ≤ M * ∑ i, w i := by
  rw [mul_sum]
  refine ⟨memLp_finset_sum' _ (fun i _ => (h i).1),?_⟩
  exact (lpNorm_sum_le (fun i _ => (h i).1) (by norm_num)).trans
    (sum_le_sum fun i _ => (h i).2)

variable [IsProbabilityMeasure P]

theorem measurable_norm_four (P : Measure Ω) [IsProbabilityMeasure P]
    {f : X → Ω → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => lpNorm (f x) 4 P) := by
  have he (x : X) := lpNorm_eq_integral_norm_rpow_toReal (p := 4) (μ := P)
    (by norm_num) (by simp) (hf.of_uncurry_left (x := x)).aestronglyMeasurable
  simp_rw [he]
  exact ((hf.norm.pow_const _).stronglyMeasurable.integral_prod_right.measurable).pow_const _

theorem integral_sq_le_four {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω => f ω ^ 2) P ∧ (∫ ω, f ω ^ 2 ∂P) ≤ lpNorm f 4 P ^ 2 := by
  have h₂ : MemLp f 2 P := hf.mono_exponent (by norm_num)
  have hle : lpNorm f 2 P ≤ lpNorm f 4 P := by
    rw [← toReal_eLpNorm hf.1, ← toReal_eLpNorm hf.1]
    exact ENNReal.toReal_mono hf.2.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hf.1)
  refine ⟨h₂.integrable_sq, le_trans (le_of_eq ?_) (pow_le_pow_left₀ lpNorm_nonneg hle 2)⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.1]
  norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [← Real.rpow_mul_natCast (integral_nonneg (fun _ => sq_nonneg _))]
  norm_num

end
end PoissonPolygons
