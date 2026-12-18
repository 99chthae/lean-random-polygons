module
public import PardonAudit.Subdivision
open MeasureTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace symmDiff
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body
variable (K : Body) (hv : 1 < K.V)

theorem loss_add_concurrent {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hπ : b ≤ a+π) (p : Plane) (hc : ∀ t ∈ Icc a b, g K hv t p = 0) :
    loss K hv a t + loss K hv t b = loss K hv a b := by
  rcases (hat.trans htb).eq_or_lt with he|hab
  · have H := hat.antisymm (htb.trans_eq he.symm)
    subst t
    simp [loss]
  have endpt {x y : Plane} (h : proj t x ≤ proj t y) :
      proj a x ≤ proj a y ∨ proj b x ≤ proj b y := by
    rcases hπ.eq_or_lt with rfl|hs
    · rw [proj_opposite,proj_opposite,neg_le_neg_iff]
      exact le_total _ _
    exact proj_endpoint hab hs ⟨hat,htb⟩ h
  have mem (r : ℝ) (hr : r ∈ Icc a b) (x : Plane) (hx : x ∈ K.carrier) :
      x ∈ U K hv r ↔ proj r p ≤ proj r x := by
    rw [show proj r p = K.level r (unit K hv) from sub_eq_zero.mp (hc r hr)]
    exact ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩
  have na (r : ℝ) : ∀ᵐ x ∂volume, proj r x ≠ proj r p := by
    rw [ae_iff]
    simpa only [not_not] using level_null r (proj r p)
  rw [← path_area,loss,measureReal_def,measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [na a, na b] with x ha hb
  apply propext
  refine ⟨?_,fun h => path_sub K hv a t b h⟩
  intro h
  have hx : x ∈ K.carrier := (union_subset (diff_subset.trans (unit_sub K hv a))
    (diff_subset.trans (unit_sub K hv t))) h
  change x ∈ (U K hv a \ U K hv t) ∪ (U K hv t \ U K hv b) at h
  change x ∈ U K hv a \ U K hv b
  simp only [mem_union,mem_diff,mem a (left_mem_Icc.mpr hab.le) x hx,
    mem b (right_mem_Icc.mpr hab.le) x hx,mem t ⟨hat,htb⟩ x hx] at h ⊢
  have h₁ := @endpt p x
  have h₂ := @endpt x p
  grind
end
end PoissonPolygons.Pardon.Sweep
