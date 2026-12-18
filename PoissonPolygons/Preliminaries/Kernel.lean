module
public import PoissonPolygons.Preliminaries.Angular

open MeasureTheory Finset Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

/-- The kernel B of (2.11), extended by the same formula off K × K. -/
def B (K : Body) {m : ℕ} (ε : ℝ) (α : Fin m → Angle) (x y : Plane) :=
  ∑ i, K.weight ε (α i) x * K.weight ε (α i) y

variable (K : Body) {m : ℕ} (ε : ℝ) (α : Fin m → Angle) (x y : Plane)

theorem B_symm : K.B ε α x y = K.B ε α y x := by
  unfold B
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem B_nonneg : 0 ≤ K.B ε α x y := by
  unfold B weight
  exact sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem Division.nonempty {K : Body} {hv : 2 ≤ K.V} (d : K.Division hv) :
    (univ : Finset (Fin d.m)).Nonempty := ⟨⟨0,d.positive⟩,mem_univ _⟩

/-- Lemma 3.2 in the manuscript's maximum notation, uniformly in the division. -/
theorem lemma3_2_max (h52 : Pardon.Equation52) (h74 : Pardon.Lemma74)
    {δ : ℝ} (he : 0 < δ) (he' : δ ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (T : Body) (hv : 2 ≤ T.V) (d : T.Division hv),
    let a := fun i : Fin d.m => (d.a i.val : Angle)
    univ.sup' d.nonempty (fun i => ∫ z in T.carrier, T.weight δ (a i) z) ≤ δ⁻¹ ∧
    (∫ z in T.carrier, (T.q δ a z)^4) ≤ D * (d.m : ℝ) ∧
    univ.sup' d.nonempty (fun i => ∑ j, T.gram δ a i j) ≤ D := by
  obtain ⟨D,hD,H⟩ := weights_for_divisions h52 h74 he he'
  exact ⟨D,hD,fun T hv d => (T.weightEstimates_iff_max δ (fun i : Fin d.m => (d.a i.val : Angle)) D d.nonempty).mp (H T hv d)⟩

end
end PoissonPolygons.Body
