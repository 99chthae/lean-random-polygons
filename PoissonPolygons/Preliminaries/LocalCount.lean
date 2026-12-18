module
public import PoissonPolygons.Preliminaries.SideTurns
public import PoissonPolygons.Preliminaries.Angular
public import Mathlib.Data.Set.Card.Arithmetic

open Real Set Filter Topology
noncomputable section
namespace PoissonPolygons
@[expose] public section

def vertexCount (s : Finset Plane) : ℕ :=
  ((convexHull ℝ (s : Set Plane)).extremePoints ℝ).ncard

theorem vertexCount_le_card (s : Finset Plane) : vertexCount s ≤ s.card := by
  simpa only [vertexCount, Set.ncard_coe_finset] using
    (Set.ncard_le_ncard (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (s : Set Plane)))
      s.finite_toSet)

theorem nonempty_of_full {s : Finset Plane}
    (h : (interior (convexHull ℝ (s : Set Plane))).Nonempty) : s.Nonempty :=
  Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (h.mono interior_subset))

namespace Body.Division
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)

/-- Angular vertex contribution (L881–888, L1026–1027), with the prescribed
fractional convention for empty, singleton and collinear configurations. -/
def localCount (i : Fin d.m) (s : Finset Plane) : ℝ := by
  classical
  exact if (interior (convexHull ℝ (s : Set Plane))).Nonempty then
    ({θ | SideNormal s θ ∧ θ ∈ d.I i}.ncard : ℝ) else (vertexCount s : ℝ) / d.m

theorem localCount_full (i : Fin d.m) {s : Finset Plane}
    (hs : (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
    d.localCount i s = ({θ | SideNormal s θ ∧ θ ∈ d.I i}.ncard : ℝ) := by
  simp [localCount,hs]

/-- Equality on the untruncated J implies equality on a neighborhood of each
lifted interior direction of I, even at the last interval. -/
theorem sideNormal_congr (i : Fin d.m) {s u : Finset Plane}
    (hs : s.Nonempty) (hu : u.Nonempty)
    (he : EqOn (support (convexHull ℝ (s : Set Plane)))
      (support (convexHull ℝ (u : Set Plane))) (d.J i))
    {t : ℝ} (ht : t ∈ Ioo (d.a i) (d.right i)) :
    SideNormal s t ↔ SideNormal u t := by
  have heq : (fun r : ℝ => support (s : Set Plane) r) =ᶠ[𝓝 t]
      (fun r : ℝ => support (u : Set Plane) r) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    rw [← support_hull,← support_hull]
    exact he (d.I_subset_J i ⟨r,⟨hr.1.le,hr.2⟩,rfl⟩)
  rw [sideNormal_iff_not_diff s hs,sideNormal_iff_not_diff u hu]
  exact not_congr ⟨fun h => h.congr_of_eventuallyEq heq.symm,
    fun h => h.congr_of_eventuallyEq heq⟩

/-- L1008–1017. The right endpoint is excluded by construction, so only
the two left endpoint exclusions are actually used. -/
theorem localCount_congr (i : Fin d.m) {s u : Finset Plane}
    (hs : (interior (convexHull ℝ (s : Set Plane))).Nonempty)
    (hu : (interior (convexHull ℝ (u : Set Plane))).Nonempty)
    (he : EqOn (support (convexHull ℝ (s : Set Plane)))
      (support (convexHull ℝ (u : Set Plane))) (d.J i))
    (hns : ¬ SideNormal s (d.a i)) (hnu : ¬ SideNormal u (d.a i)) :
    d.localCount i s = d.localCount i u := by
  have eq : {θ | SideNormal s θ ∧ θ ∈ d.I i} = {θ | SideNormal u θ ∧ θ ∈ d.I i} := by
    ext θ
    simp only [mem_setOf_eq]
    apply and_congr_left
    rintro ⟨r,⟨hr,hr'⟩,rfl⟩
    rcases hr.eq_or_lt with rfl|hr
    · simp [hns,hnu]
    exact d.sideNormal_congr i (nonempty_of_full hs) (nonempty_of_full hu) he ⟨hr,hr'⟩
  rw [d.localCount_full i hs,d.localCount_full i hu,eq]

end Body.Division
end
end PoissonPolygons
