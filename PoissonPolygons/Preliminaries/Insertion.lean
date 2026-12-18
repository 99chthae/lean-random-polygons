module
public import PoissonPolygons.Preliminaries.Functionals
public import PoissonPolygons.Preliminaries.Reduction

open Set MeasureTheory
noncomputable section
namespace PoissonPolygons
@[expose] public section
open scoped Classical
namespace Config

def addPoint (x : Plane) (s : Config) : Config := (insert x s.pts : Finset Plane)

theorem mem_meas : MeasurableSet {p : Plane × Config | p.1 ∈ p.2.pts} := by
  let U := {p : Plane × Config | p.2 ∈ inhabitedSet}
  have hu : MeasurableSet U := measurable_snd inhabited_meas
  let f (p : U) := (cloud ⟨p.val.2,p.property⟩,p.val.1)
  have hf : Measurable f :=
    (cloud_meas.comp measurable_subtype_coe.snd.subtype_mk).prodMk measurable_subtype_coe.fst
  convert hu.subtype_image (hf shape_mem) using 1
  ext p
  constructor
  · intro hp
    exact ⟨⟨p,show p.2.pts.Nonempty from ⟨_,hp⟩⟩,hp,rfl⟩
  · rintro ⟨⟨p,_⟩,hp,rfl⟩
    exact hp

theorem count_add (B : Set Plane) (x : Plane) (s : Config) :
    count B (addPoint x s) =
      if x ∈ B ∧ x ∉ s.pts then count B s + 1 else count B s := by
  unfold count addPoint
  change ((↑(insert x s.pts : Finset Plane) : Set Plane) ∩ B).ncard = _
  rw [Finset.coe_insert]
  by_cases hx : x ∈ B
  · rw [insert_inter_of_mem hx]
    by_cases hm : x ∈ s.pts
    · rw [insert_eq_of_mem (show x ∈ (s.pts : Set Plane) ∩ B from ⟨hm,hx⟩), if_neg (by tauto)]
    · rw [ncard_insert_of_notMem (fun h => hm h.1) (s.pts.finite_toSet.inter_of_left _),
        if_pos ⟨hx,hm⟩]
  · rw [insert_inter_of_notMem hx, if_neg (by tauto)]

theorem addPoint_meas : Measurable (Function.uncurry addPoint) := by
  apply measurable_generateFrom
  rintro _ ⟨B,hB,A,rfl⟩
  have hh : Measurable (fun p : Plane × Config => count B (addPoint p.1 p.2)) := by
    simp_rw [count_add]
    have hc : Measurable (fun p : Plane × Config => count B p.2) := (count_meas hB).comp measurable_snd
    exact Measurable.ite ((measurable_fst hB).inter mem_meas.compl) (hc.add_const 1) hc
  exact hh ((Set.to_countable A).measurableSet)

theorem second_symmetric (H : Config → ℝ) (x y : Plane) :
    delta₂ addPoint H x y = delta₂ addPoint H y x := by
  have he (s : Config) : addPoint x (addPoint y s) = addPoint y (addPoint x s) :=
    Finset.insert_comm _ _ _
  funext s
  simp only [delta₂,delta,he s]
  ring

def supported (K : Body) : Set Config := {s | (s.pts : Set Plane) ⊆ K.carrier}

theorem supported_meas (K : Body) : MeasurableSet (supported K) := by
  convert (count_meas K.compact.measurableSet.compl) (measurableSet_singleton 0) using 1
  ext s
  change (s.pts : Set Plane) ⊆ K.carrier ↔ ((s.pts : Set Plane) ∩ K.carrierᶜ).ncard = 0
  rw [← nonpos_iff_eq_zero, ← not_lt, ncard_pos (s.pts.finite_toSet.inter_of_left _)]
  simp [Set.Nonempty,Set.subset_def]

theorem add_mem {K : Body} {s : Config} (hs : s ∈ supported K)
    {x : Plane} (hx : x ∈ K.carrier) : addPoint x s ∈ supported K := by
  change (↑(insert x s.pts : Finset Plane) : Set Plane) ⊆ K.carrier
  rw [Finset.coe_insert]
  exact insert_subset hx hs

end Config
end
end PoissonPolygons
