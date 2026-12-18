module
public import PoissonPolygons.Preliminaries.TransferScale
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Transfer
@[expose] public section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

theorem coupled {S A B : Set Ω} (h : ∀ ω ∉ S, ω ∈ A ↔ ω ∈ B) :
    |P.real A - P.real B| ≤ P.real S := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · exact (measureReal_mono (show A ⊆ S ∪ B from fun ω hw =>
      or_iff_not_imp_left.mpr fun hn => (h ω hn).mp hw)).trans (measureReal_union_le _ _)
  · exact (measureReal_mono (show B ⊆ S ∪ A from fun ω hw =>
      or_iff_not_imp_left.mpr fun hn => (h ω hn).mpr hw)).trans (measureReal_union_le _ _)

theorem kolmogorov (hu : 0 < variance X P) (hv : 0 < variance Y P)
    {S : Set Ω} (hz : ∀ ω ∉ S, X ω = Y ω)
    {r : ℝ} (h : normalDistance P (standardized P Y) ≤ r) :
    normalDistance P (standardized P X) ≤
      r + P.real S + (|(∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P| +
      |√(variance X P) - √(variance Y P)|) / √(variance Y P) +
      |√(variance X P) - √(variance Y P)| / √(variance X P) := by
  apply ciSup_le
  intro t
  let d := (∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P
  let q := (t * √(variance X P) + d) / √(variance Y P)
  let A := P.real {ω | standardized P X ω ≤ t}
  let B := P.real {ω | standardized P Y ω ≤ q}
  have ha := Real.sqrt_pos.mpr hu
  have hb := Real.sqrt_pos.mpr hv
  have h₁ : |A-B| ≤ P.real S := by
    apply coupled
    intro ω hw
    simp only [mem_setOf_eq,standardized,centered,q,d, hz ω hw, div_le_iff₀ ha,
      div_le_div_iff_of_pos_right hb]
    constructor <;> intro H <;> linarith
  have h₂ : |B-Φ q| ≤ r :=
    (le_ciSup (normalDistance_bdd P (standardized P Y)) q).trans h
  change |A-Φ t| ≤ _
  have h₃ := shift t d ha hb
  unfold q at *
  linarith [abs_sub_le A B (Φ t),abs_sub_le B (Φ ((t * √(variance X P) + d) / √(variance Y P))) (Φ t)]
end
end PoissonPolygons.Transfer
