module
public import PoissonPolygons.Preliminaries.BinTransfer
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Transfer
@[expose] public section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

def dK (P : Measure Ω) (X Y : Ω → ℝ) :=
  ⨆ t : ℝ, |P.real {ω | X ω ≤ t} - P.real {ω | Y ω ≤ t}|

def dW (P : Measure Ω) (X Y : Ω → ℝ) :=
  ⨆ h : {h : ℝ → ℝ // LipschitzWith 1 h},
    ENNReal.ofReal |(∫ ω, h.val (X ω) ∂P) - ∫ ω, h.val (Y ω) ∂P|

theorem cdf_pair {S : Set Ω} (hz : ∀ ω ∉ S, X ω = Y ω) :
    dK P X Y ≤ P.real S := by
  refine ciSup_le fun t => coupled fun ω hw => ?_
  simp only [mem_setOf_eq,hz ω hw]

theorem lip_pair (hx : Integrable X P) (hy : Integrable Y P) :
    dW P X Y ≤ ENNReal.ofReal (∫ ω, |X ω-Y ω| ∂P) := by
  apply iSup_le
  intro f
  apply ENNReal.ofReal_le_ofReal
  have hX := lip_int f.property hx
  have hY := lip_int f.property hy
  rw [← integral_sub hX hY]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hX.sub hY).abs (hx.sub hy).abs (fun ω => ?_))
  simpa [Real.dist_eq] using f.property.dist_le_mul (X ω) (Y ω)

theorem standardized_pair (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hu : 0 < variance X P) (hv : 0 < variance Y P) {S : Set Ω} (hs : MeasurableSet S)
    (hz : ∀ ω ∉ S, X ω = Y ω) :
    dW P (standardized P X) (standardized P Y) ≤ ENNReal.ofReal
      ((√(3 * (variance X P + variance Y P +
        ((∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P)^2) * P.real S) +
        |(∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P| +
        |√(variance X P) - √(variance Y P)|) / √(variance Y P)) := by
  have hi {Z : Ω → ℝ} (l : MemLp Z 2 P) : Integrable (standardized P Z) P :=
    ((l.integrable (by norm_num)).sub (integrable_const _)).div_const _
  refine (lip_pair (hi hx) (hi hy)).trans (ENNReal.ofReal_le_ofReal ((cost hx hy hu hv).trans ?_))
  refine div_le_div_of_nonneg_right (add_le_add (add_le_add ?_ le_rfl) le_rfl) (Real.sqrt_nonneg _)
  exact (supported (hx.sub hy) hs (fun ω hw => sub_eq_zero.mpr (hz ω hw))).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (square hx hy) measureReal_nonneg))
end
end PoissonPolygons.Transfer
