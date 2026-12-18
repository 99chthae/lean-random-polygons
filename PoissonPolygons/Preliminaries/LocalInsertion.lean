module
public import PoissonPolygons.Preliminaries.LocalEnvelope

open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons
@[expose] public section
open Config

theorem noSideNormal_of_inj {s : Finset Plane} {θ : Angle}
    (h : InjOn (proj θ) (s : Set Plane)) : ¬ SideNormal s θ := by
  rintro ⟨x,hx,y,hy,hne,he,hf⟩
  exact hne (h hx hy (he.trans hf.symm))

namespace Body
variable {K : Body} {x y : Plane}

theorem insertAt_subset (s : K.States) (hx : x ∈ K.carrier) :
    s.val.pts ⊆ (K.insertAt x s).val.pts := by
  rw [K.insertAt_pts x hx]
  exact Finset.subset_insert _ _

theorem insertAt_card (s : K.States) (hx : x ∈ K.carrier) :
    (K.insertAt x s).val.pts.card ≤ s.val.pts.card + 1 := by
  rw [K.insertAt_pts x hx]
  exact Finset.card_insert_le _ _

theorem insertAt_comm (s : K.States) (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) :
    K.insertAt x (K.insertAt y s) = K.insertAt y (K.insertAt x s) := by
  apply Subtype.ext
  change (K.insertAt x (K.insertAt y s)).val.pts = (K.insertAt y (K.insertAt x s)).val.pts
  rw [K.insertAt_pts x hx,K.insertAt_pts y hy,K.insertAt_pts y hy,K.insertAt_pts x hx,
    Finset.insert_comm]

theorem delta₂_comm (s : K.States) (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (F : K.States → ℝ) :
    delta₂ K.insertAt F x y s = delta₂ K.insertAt F y x s := by
  simp only [delta₂,delta,insertAt_comm s hx hy]
  ring

namespace Division
variable {hV : 2 ≤ K.V} (d : K.Division hV)
variable (i : Fin d.m) {F : K.States → ℝ} {H₀ : ℝ} {s t : K.States}

/-- Off the cap of the original configuration the new point cannot
change the support of any larger hull, even on the last untruncated J. -/
theorem insertAt_support (h₀ : 0 < H₀) (hc : DepthComparison H₀)
    (hs : s.val.pts.Nonempty) (ht : s.val.pts ⊆ t.val.pts) (hx : x ∈ K.carrier)
    (h : x ∉ localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val)) :
    EqOn (support (convexHull ℝ ((K.insertAt x t).val.pts : Set Plane)))
      (support (convexHull ℝ (t.val.pts : Set Plane))) (d.J i) := by
  intro θ hθ
  have hlt : proj θ x < support (s.val.pts : Set Plane) θ :=
    lt_of_not_ge (fun he => h (d.localCap_of_above i h₀ hc hs hx hθ he))
  have hle := hlt.le.trans (support_mono (Finset.coe_nonempty.mpr hs) ht
    t.val.pts.finite_toSet.isCompact θ)
  obtain ⟨p,hp,he⟩ := support_attained t.val.pts.finite_toSet.isCompact
    (Finset.coe_nonempty.mpr (hs.mono ht)) θ
  rw [support_hull,support_hull,K.insertAt_pts x hx,← he]
  apply support_eq_of_max (Finset.mem_insert_of_mem hp)
  intro z hz
  rw [he]
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact hle
  exact le_support t.val.pts.finite_toSet.isCompact hz θ

theorem delta_off (hF : F = d.N i ∨ F = d.A i)
    (h₀ : 0 < H₀) (hc : DepthComparison H₀)
    (hs : s.val ∈ Config.full) (ht : s.val.pts ⊆ t.val.pts) (hx : x ∈ K.carrier)
    (hi : InjOn (proj (d.a i)) ((K.insertAt x t).val.pts : Set Plane))
    (h : x ∉ localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val)) :
    delta K.insertAt F x t = 0 := by
  have he := d.insertAt_support i h₀ hc (full_sub hs) ht hx h
  have hf := full_mono hs ht
  have hg := full_mono hf (insertAt_subset t hx)
  rw [delta,sub_eq_zero]
  rcases hF with rfl|rfl
  · exact d.localCount_congr i hg hf he (noSideNormal_of_inj hi)
      (noSideNormal_of_inj (hi.mono (insertAt_subset t hx)))
  exact d.localArea_congr i hg hf he

theorem delta₂_off_left (hF : F = d.N i ∨ F = d.A i)
    (h₀ : 0 < H₀) (hc : DepthComparison H₀)
    (hs : s.val ∈ Config.full) (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (hi : InjOn (proj (d.a i)) ((K.insertAt x (K.insertAt y s)).val.pts : Set Plane))
    (h : x ∉ localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val)) :
    delta₂ K.insertAt F x y s = 0 := by
  have hi' := hi
  rw [insertAt_comm s hx hy] at hi'
  rw [delta₂,delta,d.delta_off i hF h₀ hc hs (insertAt_subset s hy) hx hi h,
    d.delta_off i hF h₀ hc hs (Finset.Subset.refl _) hx
      (hi'.mono (insertAt_subset (K.insertAt x s) hy)) h,sub_self]

theorem delta₂_off (hF : F = d.N i ∨ F = d.A i)
    (h₀ : 0 < H₀) (hc : DepthComparison H₀)
    (hs : s.val ∈ Config.full) (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (hi : InjOn (proj (d.a i)) ((K.insertAt x (K.insertAt y s)).val.pts : Set Plane))
    (h : ¬ (x ∈ localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val) ∧
        y ∈ localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val))) :
    delta₂ K.insertAt F x y s = 0 := by
  by_cases hm : x ∈ localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val)
  · rw [delta₂_comm s hx hy]
    rw [insertAt_comm s hx hy] at hi
    exact d.delta₂_off_left i hF h₀ hc hs hy hx hi (fun hh => h ⟨hm,hh⟩)
  exact d.delta₂_off_left i hF h₀ hc hs hx hy hi hm

end Division
end Body
end
end PoissonPolygons
