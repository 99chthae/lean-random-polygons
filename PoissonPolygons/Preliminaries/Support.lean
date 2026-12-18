module
public import PoissonPolygons.Preliminaries.MovingCaps
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Real Metric Topology
noncomputable section
namespace PoissonPolygons
@[expose] public section

def support (S : Set Plane) (θ : Angle) := sSup (proj θ '' S)

theorem support_attained {S : Set Plane} (hc : IsCompact S) (hne : S.Nonempty) (θ : Angle) :
    ∃ x ∈ S, proj θ x = support S θ :=
  (hc.image (proj θ).continuous).sSup_mem (hne.image _)

theorem le_support {S : Set Plane} (hc : IsCompact S) {x : Plane} (hx : x ∈ S) (θ : Angle) :
    proj θ x ≤ support S θ :=
  le_csSup (hc.image (proj θ).continuous).bddAbove (mem_image_of_mem _ hx)

theorem support_mono {S T : Set Plane} (hne : S.Nonempty) (h : S ⊆ T)
    (hc : IsCompact T) (θ : Angle) : support S θ ≤ support T θ := by
  apply csSup_le (hne.image _)
  rintro _ ⟨x,hx,rfl⟩
  exact le_support hc (h hx) θ

theorem support_hull (s : Finset Plane) (θ : Angle) :
    support (convexHull ℝ (s : Set Plane)) θ = support (s : Set Plane) θ := by
  by_cases hs : s.Nonempty
  · have ne := Finset.coe_nonempty.mpr hs
    have h := subset_convexHull ℝ (s : Set Plane)
    refine le_antisymm ?_ (support_mono ne h s.finite_toSet.isCompact_convexHull θ)
    apply csSup_le ((ne.mono h).image _)
    rintro _ ⟨x,hx,rfl⟩
    exact convexHull_min (fun p hp => le_support s.finite_toSet.isCompact hp θ)
      (convex_halfSpace_le (proj θ).isLinear _) hx
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem support_max (s : Finset Plane) (hs : s.Nonempty) (θ : Angle) :
    support (s : Set Plane) θ = s.sup' hs (proj θ) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun _ hx =>
    le_support s.finite_toSet.isCompact hx θ)
  apply csSup_le ((Finset.coe_nonempty.mpr hs).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact Finset.le_sup' (proj θ) hx

end
end PoissonPolygons
