module
public import PardonAudit.Sweep

open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
public section
open Body
variable (K : Body) (hv : 1 < K.V)

theorem generic_point {S : Set Plane} (hs : 0 < volume.real S) (hS : S ⊆ K.carrier) (a b : ℝ) :
    ∃ x ∈ S, x ∈ interior K.carrier ∧ g K hv a x ≠ 0 ∧ g K hv b x ≠ 0 := by
  by_contra! h
  have hn (t : ℝ) : ∀ᵐ x ∂volume, g K hv t x ≠ 0 :=
    ae_iff.mpr (by simpa [g,sub_eq_zero] using level_null t (K.level t (unit K hv)))
  have hf : ∀ᵐ x ∂volume, x ∉ frontier K.carrier :=
    ae_iff.mpr (by simpa using K.convex.addHaar_frontier volume)
  have he : volume S = 0 := by
    suffices ∀ᵐ x ∂volume, x ∉ S from by simpa using ae_iff.mp this
    filter_upwards [hn a, hn b, hf] with x ha hb h' hx
    exact hb (h x hx (by by_contra hn'; exact h' ⟨subset_closure (hS hx),hn'⟩) ha)
  simp [measureReal_def,he] at hs

theorem sector_pair {a b : ℝ} (h : 0 < loss K hv a b) :
    ∃ x ∈ interior K.carrier, 0 < g K hv a x ∧ g K hv b x < 0 := by
  obtain ⟨x,hx,hi,ha,_⟩ := generic_point K hv h (diff_subset.trans (unit_sub K hv a)) a b
  obtain ⟨_,h₁,h₂⟩ := signs K hv hx
  exact ⟨x,hi,lt_of_le_of_ne h₁ ha.symm,h₂⟩

theorem sector_cross {a b : ℝ} (h : loss K hv a b < min 1 (K.V - 1)) :
    (∃ x ∈ interior K.carrier, 0 < g K hv a x ∧ 0 < g K hv b x) ∧
    (∃ y ∈ interior K.carrier, g K hv a y < 0 ∧ g K hv b y < 0) := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  constructor
  · rw [loss_eq] at h₁
    have hh : 0 < volume.real (U K hv a ∩ U K hv b) := by linarith
    obtain ⟨x,⟨hx,hy⟩,hi,ha,hb⟩ := generic_point K hv hh
      (inter_subset_left.trans (unit_sub K hv a)) a b
    exact ⟨x,hi,lt_of_le_of_ne (sub_nonneg.mpr hx.1) ha.symm,
      lt_of_le_of_ne (sub_nonneg.mpr hy.1) hb.symm⟩
  · have hm (t : ℝ) : MeasurableSet (U K hv t) := cut_meas _ _ _
    have hfin : volume K.carrier ≠ ∞ := K.compact.measure_ne_top
    have hh : 0 < volume.real (K.carrier \ (U K hv a ∪ U K hv b)) := by
      rw [measureReal_diff (union_subset (unit_sub K hv a) (unit_sub K hv b))
        ((hm a).union (hm b)) hfin]
      have hs := measureReal_union_le (U K hv a \ U K hv b) (U K hv b) (μ:=volume)
      rw [diff_union_self,show volume.real (U K hv b) = 1 from cap_area _ _ _] at hs
      unfold loss at h₂
      change 0 < K.V - _
      linarith
    obtain ⟨x,⟨hx,hy⟩,hi,_,_⟩ := generic_point K hv hh diff_subset a b
    exact ⟨x,hi,sub_neg.mpr (lt_of_not_ge (fun e => hy (Or.inl ⟨e,hx⟩))),
      sub_neg.mpr (lt_of_not_ge (fun e => hy (Or.inr ⟨e,hx⟩)))⟩
end
end PoissonPolygons.Pardon.Sweep
