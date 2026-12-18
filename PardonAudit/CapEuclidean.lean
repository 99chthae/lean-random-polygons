module
public import PardonAudit.CapComparison
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory Set Module AffineMap
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.CapDepth
@[expose] public section

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)

theorem direction_ne {u : Space} (hu : ‖u‖ = 1) : innerSL ℝ u ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h u
  change ⟪u,u⟫ = 0 at he
  rw [real_inner_self_eq_norm_sq,hu] at he
  norm_num at he

/-- The comparison in Euclidean coordinates, with the original unit normals,
common volume, relative overlap and exponent. -/
theorem euclidean (hd : 1 ≤ d) {S : Set Space} (hb : Bornology.IsBounded S)
    (hv : Convex ℝ S) {u w : Space} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    {a b s τ : ℝ} (hs : s ∈ Ioo 0 (volume.real S)) (ht : τ ∈ Ioc (0:ℝ) 1)
    (hU : volume.real ({x | a ≤ ⟪u,x⟫} ∩ S) = s)
    (hW : volume.real ({x | b ≤ ⟪w,x⟫} ∩ S) = s)
    (ho : τ*s ≤ volume.real (({x | a ≤ ⟪u,x⟫} ∩ S) ∩ ({x | b ≤ ⟪w,x⟫} ∩ S)))
    (p : Space) (hp : p ∈ S) :
    let A := fun v : Space => volume.real ({x | ⟪v,p⟫ ≤ ⟪v,x⟫} ∩ S)
    let B : ℝ := 1 / (1-(1-τ) ^ (1 / (d : ℝ)))
    A w ≤ B^(2*d) * max s (A u) ∧ A u ≤ B^(2*d) * max s (A w) := by
  have hdim : finrank ℝ Space = d := by simp
  have h := compare_depths volume (show 0 < finrank ℝ Space by rwa [hdim])
    hb hv (direction_ne hu) (direction_ne hw) hs ht (a := a) (b := b) hU hW ho p hp
  rw [hdim] at h
  simp only [one_div]
  exact h
end
end PoissonPolygons.CapDepth
