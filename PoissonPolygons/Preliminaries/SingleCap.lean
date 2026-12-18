module
public import PoissonPolygons.Preliminaries.SingleCapMap
public import PardonAudit.Growth
open MeasureTheory Set Real TopologicalSpace
noncomputable section
namespace PoissonPolygons.Pardon
public section
open Body

/-- Each unit cap admits a representative in the normalized family. -/
theorem single_normalization (K : Body) (hv : 2 ≤ K.V) (a : Angle) :
    ∃ (T : Transform) (S : NonemptyCompacts Plane), (lin T).det = 1 ∧ normalized S ∧
      (S : Set Plane) = T '' cap a K (K.oneArea hv) ∧
      T '' K.chord a (K.oneArea hv) = {u | u 1 = 0 ∧ u 0 ∈ Icc 0 1} := by
  obtain ⟨T,h,hT,_,⟨m,_,hy⟩,hb,he,ht,hmax⟩ := single_map K hv a
  let r := K.oneArea hv
  have hc : IsCompact (cap a K r) :=
    K.compact.inter_left (isClosed_le continuous_const (proj a).continuous)
  let S : NonemptyCompacts Plane :=
    ⟨⟨T '' cap a K r,hc.image T.continuous⟩,_,ht⟩
  have hp := affine_preserving T hT
  have hv' : 2 ≤ (imageBody T K).V := hv.trans_eq (area_image hp K.carrier).symm
  have ha : volume.real (S : Set Plane) = 1 := (area_image hp _).trans (cap_area a K r)
  refine ⟨T,S,hT,normalized_of_unit_chord hv' he ha ?_ ht ?_,rfl,hb⟩
  · intro p h₀
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hh : T x ∈ T '' K.chord a r := by
        refine ⟨x,⟨hx,?_⟩,rfl⟩
        rw [hy,h₀,zero_mul,add_zero]
      unfold r at hh
      rw [hb] at hh
      exact hh.2
    intro hx
    have hh : p ∈ T '' K.chord a (K.oneArea hv) := by rw [hb];exact ⟨h₀,hx⟩
    obtain ⟨x,hx',rfl⟩ := hh
    exact ⟨x,hx'.1,rfl⟩
  intro p hp'
  obtain ⟨x,hx,rfl⟩ := hp'
  exact hmax _ ⟨x,hx.2,rfl⟩

/-- A common compact subset of the Hausdorff space of nonempty compact
sets contains a normalized representative of every unit cap. -/
theorem single_compact :
    ∃ F : Set (NonemptyCompacts Plane), IsCompact F ∧
      ∀ (K : Body) (hv : 2 ≤ K.V) (a : Angle),
      ∃ (T : Transform) (S : NonemptyCompacts Plane), S ∈ F ∧ (lin T).det = 1 ∧
        normalized S ∧ (S : Set Plane) = T '' cap a K (K.oneArea hv) ∧
        T '' K.chord a (K.oneArea hv) = {u | u 1 = 0 ∧ u 0 ∈ Icc 0 1} := by
  refine ⟨_,normalized_precompact lemma37,?_⟩
  intro K hv a
  obtain ⟨T,S,hT,hs,he,hb⟩ := single_normalization K hv a
  exact ⟨T,S,subset_closure hs,hT,hs,he,hb⟩

end
end PoissonPolygons.Pardon
