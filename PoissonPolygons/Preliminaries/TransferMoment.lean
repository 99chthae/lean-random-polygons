module
public import PoissonPolygons.Preliminaries.TrauthweinYukich
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Transfer
@[expose] public section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

theorem supported (hx : MemLp X 2 P) {S : Set Ω} (hs : MeasurableSet S)
    (hz : ∀ ω ∉ S, X ω = 0) :
    (∫ ω, |X ω| ∂P) ≤ √((∫ ω, (X ω)^2 ∂P) * P.real S) := by
  let g := S.indicator (fun _ => (1:ℝ))
  have hg : MemLp g 2 P := (memLp_const (1:ℝ)).indicator hs
  have ha : MemLp (fun ω => |X ω|) 2 P := hx.abs
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun ω => abs_nonneg (X ω))
    (Filter.Eventually.of_forall fun ω => show 0 ≤ g ω from
      indicator_nonneg (fun _ _ => zero_le_one) _)
    (by norm_num; exact ha) (by norm_num; exact hg)
  have he (ω) : |X ω| * g ω = |X ω| := by
    by_cases hw : ω ∈ S <;> simp [g, hw, show ω ∉ S → X ω = 0 from hz ω]
  have hg2 (ω) : g ω ^ 2 = g ω := by
    by_cases hw : ω ∈ S <;> simp [g,hw]
  simp only [he, Real.rpow_two, sq_abs, hg2, ← Real.sqrt_eq_rpow] at h
  unfold g at h
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] at h
  rwa [Real.sqrt_mul (integral_nonneg (fun ω => sq_nonneg (X ω)))]

theorem centered_abs (hx : MemLp X 2 P) :
    (∫ ω, |centered P X ω| ∂P) ≤ √(variance X P) := by
  have h := supported (X := centered P X) (P := P)
    (hx.sub (memLp_const _)) MeasurableSet.univ (by simp)
  rw [variance_eq_integral hx.aemeasurable]
  simpa [centered] using h

theorem square (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    (∫ ω, (X ω - Y ω)^2 ∂P) ≤
      3 * (variance X P + variance Y P + ((∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P)^2) := by
  let d := (∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P
  have ha : MemLp (centered P X) 2 P := hx.sub (memLp_const _)
  have hb : MemLp (centered P Y) 2 P := hy.sub (memLp_const _)
  have h := integral_mono (hx.sub hy).integrable_sq
    (((ha.integrable_sq.add hb.integrable_sq).add (integrable_const (d^2))).const_mul (3:ℝ))
    (fun ω => show (X ω - Y ω)^2 ≤ 3 * ((centered P X ω)^2 + (centered P Y ω)^2 + d^2) by
      have e : X ω - Y ω = centered P X ω - centered P Y ω + d := by unfold centered d; ring
      rw [e]
      nlinarith [sq_nonneg (centered P X ω + centered P Y ω),
        sq_nonneg (centered P X ω - d), sq_nonneg (centered P Y ω + d)])
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_const_mul, integral_add (show Integrable (fun ω => (centered P X ω)^2 + (centered P Y ω)^2) P from ha.integrable_sq.add hb.integrable_sq)
    (integrable_const _), integral_add ha.integrable_sq hb.integrable_sq] at h
  rw [variance_eq_integral hx.aemeasurable,variance_eq_integral hy.aemeasurable]
  simpa [centered,d] using h
end
end PoissonPolygons.Transfer
