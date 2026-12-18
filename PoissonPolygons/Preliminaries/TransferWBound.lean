module
public import PoissonPolygons.Preliminaries.TransferW
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Transfer
@[expose] public section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

theorem wasserstein (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hu : 0 < variance X P) (hv : 0 < variance Y P)
    {S : Set Ω} (hs : MeasurableSet S) (hz : ∀ ω ∉ S, X ω = Y ω)
    {r : ℝ} (hr : 0 ≤ r)
    (h : TY.wasserstein P (standardized P Y) ≤ ENNReal.ofReal r) :
    TY.wasserstein P (standardized P X) ≤ ENNReal.ofReal
      (r + (√(3 * (variance X P + variance Y P +
        ((∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P)^2) * P.real S) +
        |(∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P| +
        |√(variance X P) - √(variance Y P)|) / √(variance Y P)) := by
  have hi {Z : Ω → ℝ} (l : MemLp Z 2 P) : Integrable (standardized P Z) P :=
    ((l.integrable (by norm_num)).sub (integrable_const _)).div_const _
  unfold TY.wasserstein at *
  apply iSup_le
  intro f
  have hh := (ENNReal.ofReal_le_ofReal_iff hr).mp ((le_iSup _ f).trans h)
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ (∫ ω, f.val (standardized P Y ω) ∂P) _).trans ?_
  rw [add_comm]
  refine add_le_add hh ?_
  have hX := lip_int f.property (hi hx)
  have hY := lip_int f.property (hi hy)
  rw [← integral_sub hX hY]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hX.sub hY).abs
    ((hi hx).sub (hi hy)).abs (fun ω => ?_)).trans ((cost hx hy hu hv).trans ?_))
  · simpa [Real.dist_eq] using f.property.dist_le_mul (standardized P X ω) (standardized P Y ω)
  · refine div_le_div_of_nonneg_right (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      (Real.sqrt_nonneg _)
    exact (supported (hx.sub hy) hs (fun ω hw => sub_eq_zero.mpr (hz ω hw))).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (square hx hy) measureReal_nonneg))
end
end PoissonPolygons.Transfer
