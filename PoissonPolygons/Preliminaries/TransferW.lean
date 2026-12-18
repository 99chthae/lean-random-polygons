module
public import PoissonPolygons.Preliminaries.TransferMoment
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Transfer
@[expose] public section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

theorem lip_int {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hx : Integrable X P) :
    Integrable (fun ω => f (X ω)) P := by
  refine (hx.abs.add (integrable_const |f 0|)).mono'
    (hf.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  have h := hf.dist_le_mul (X ω) 0
  simp [Real.dist_eq] at h
  simp only [Real.norm_eq_abs, Pi.add_apply]
  linarith [abs_sub_abs_le_abs_sub (f (X ω)) (f 0)]

theorem cost (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hu : 0 < variance X P) (hv : 0 < variance Y P) :
    (∫ ω, |standardized P X ω - standardized P Y ω| ∂P) ≤
    ((∫ ω, |X ω - Y ω| ∂P) + |(∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P| +
      |√(variance X P) - √(variance Y P)|) / √(variance Y P) := by
  let a := √(variance X P)
  let b := √(variance Y P)
  let d := (∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P
  have ha : 0 < a := Real.sqrt_pos.mpr hu
  have hb : 0 < b := Real.sqrt_pos.mpr hv
  have ix : Integrable (centered P X) P :=
    (hx.integrable (by norm_num)).sub (integrable_const _)
  have iy : Integrable (centered P Y) P :=
    (hy.integrable (by norm_num)).sub (integrable_const _)
  have iz : Integrable (fun ω => |X ω - Y ω|) P :=
    ((hx.sub hy).integrable (by norm_num)).abs
  have H := integral_mono (((ix.div_const a).sub (iy.div_const b)).abs)
    (((iz.add (integrable_const |d|)).add (ix.abs.const_mul (|a-b|/a))).div_const b)
    (fun ω => show |centered P X ω/a - centered P Y ω/b| ≤
        (|X ω-Y ω| + |d| + |a-b|/a * |centered P X ω|)/b by
      rw [show centered P X ω/a - centered P Y ω/b =
        ((X ω-Y ω-d) - (a-b)/a*centered P X ω)/b by
          unfold centered d; field_simp; ring, abs_div, abs_of_pos hb]
      apply div_le_div_of_nonneg_right _ hb.le
      refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) ?_)
      rw [abs_mul, abs_div, abs_of_pos ha])
  simp only [Pi.add_apply,Pi.sub_apply] at H
  rw [integral_div,integral_add (show Integrable (fun ω => |X ω-Y ω| + |d|) P from iz.add (integrable_const _)) (ix.abs.const_mul _),
    integral_const_mul, integral_add iz (integrable_const _)] at H
  simp only [integral_const,probReal_univ,one_smul] at H
  refine H.trans (div_le_div_of_nonneg_right (add_le_add le_rfl ?_) hb.le)
  exact (mul_le_mul_of_nonneg_left (centered_abs hx)
    (show 0 ≤ |a-b| / a by positivity)).trans (le_of_eq (div_mul_cancel₀ _ ha.ne'))

end
end PoissonPolygons.Transfer
