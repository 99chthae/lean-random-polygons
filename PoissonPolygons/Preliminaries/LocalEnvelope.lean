module
public import PoissonPolygons.Preliminaries.ProjectionCone

open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons
@[expose] public section
open Body Config
open scoped Classical

namespace Config

theorem count_filter (B : Set Plane) (s : Config) :
    count B s = (s.pts.filter (· ∈ B)).card := by
  rw [← Set.ncard_coe_finset,Finset.coe_filter]
  rfl

theorem count_growth (B : Set Plane) {s t : Config} (hs : s.pts ⊆ t.pts)
    (ht : t.pts.card ≤ s.pts.card + 2) : count B t ≤ count B s + 2 := by
  rw [count_filter,count_filter]
  have sub : t.pts.filter (· ∈ B) ⊆ s.pts.filter (· ∈ B) ∪ (t.pts \ s.pts) := by
    intro x hx
    obtain ⟨h,hB⟩ := Finset.mem_filter.mp hx
    by_cases hm : x ∈ s.pts
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hm,hB⟩))
    exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨h,hm⟩))
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_sdiff_of_subset hs]
  omega

theorem full_mono {s t : Config} (hs : s ∈ Config.full) (ht : s.pts ⊆ t.pts) : t ∈ Config.full := by
  exact Set.Nonempty.mono (interior_mono (convexHull_mono (𝕜 := ℝ)
    (show (s.pts : Set Plane) ⊆ t.pts from ht))) hs

end Config

namespace Body.Division
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)
variable (i : Fin d.m) {H₀ : ℝ} {s t : K.States}

theorem localCap_of_support (h₀ : 0 < H₀) (hc : DepthComparison H₀)
    (hs : s.val.pts.Nonempty) {Q : Set Plane} (hq : IsCompact Q)
    (hp : convexHull ℝ (s.val.pts : Set Plane) ⊆ Q)
    {z : Plane} (hz : z ∈ K.carrier) {θ : Angle} (ht : θ ∈ d.J i)
    (he : support Q θ ≤ proj θ z) :
    z ∈ localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val) :=
  d.localCap_of_above i h₀ hc hs hz ht
    ((support_mono (Finset.coe_nonempty.mpr hs) ((subset_convexHull ℝ _).trans hp) hq θ).trans he)

theorem localArea_envelope (h₀ : 0 < H₀) (hc : DepthComparison H₀) (hs : s.val ∈ Config.full)
    (ht : s.val.pts ⊆ t.val.pts) :
    d.A i t ≤ enlargement H₀ * (1 + minDepth K (d.a i) s.val) := by
  have hf : (interior (convexHull ℝ (t.val.pts : Set Plane))).Nonempty := full_mono hs ht
  let Q := asPolygon t.val.pts hf
  let B := localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val)
  have hsub : d.piece i Q ∩ K.carrier ⊆ B := by
    rintro z ⟨hz,hK⟩
    obtain ⟨θ,hθ,he⟩ := d.piece_witness i Q hz
    exact d.localCap_of_support i h₀ hc (full_sub hs) t.val.pts.finite_toSet.isCompact_convexHull
      (convexHull_mono ht) hK hθ he.le
  have hfin : volume B ≠ ⊤ := measure_ne_top_of_subset (fun _ hx => hx.1) K.compact.measure_ne_top
  rw [A,localArea,dif_pos hf]
  change d.area i Q ≤ _
  rw [area,measureReal_restrict_apply (d.piece_meas i Q)]
  refine (measureReal_mono hsub hfin).trans ?_
  unfold B
  rw [localCap_area K (d.a i) (enlargement_ge H₀)
    (minDepth_bounds K (d.a i) s.val).1]
  exact min_le_right _ _

theorem localCount_envelope (h₀ : 0 < H₀) (hc : DepthComparison H₀) (hs : s.val ∈ Config.full)
    (ht : s.val.pts ⊆ t.val.pts) (hcard : t.val.pts.card ≤ s.val.pts.card + 2) :
    d.N i t ≤ (localM K (d.a i) (enlargement H₀) s.val : ℝ) + 2 := by
  let B := localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val)
  have hcount := count_growth B ht hcard
  rw [count_filter B t.val] at hcount
  apply (d.localCount_le_of_support i (full_mono hs ht) (t.val.pts.filter (· ∈ B)) ?_).trans
  · change _ ≤ (count B s.val : ℝ) + 2
    exact_mod_cast hcount
  intro θ hθ x hx he
  refine Finset.mem_filter.mpr ⟨hx,d.localCap_of_above i h₀ hc (full_sub hs) (t.property hx) hθ ?_⟩
  rw [he]
  exact support_mono (Finset.coe_nonempty.mpr (full_sub hs)) ht t.val.pts.finite_toSet.isCompact θ

end Body.Division
end
end PoissonPolygons
