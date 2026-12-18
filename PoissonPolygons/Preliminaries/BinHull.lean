module
public import PoissonPolygons.Preliminaries.BinCoupling
public import Mathlib.Analysis.Convex.KreinMilman
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

def stateHull (s : K.States) := convexHull ℝ (s.val.pts : Set Plane)

theorem hull_nonempty (s : K.States) : (K.stateHull s).Nonempty ↔ s.val ∈ Config.inhabitedSet :=
  convexHull_nonempty_iff.trans Finset.coe_nonempty

theorem hull_equal_meas :
    MeasurableSet {z : K.States × K.States | K.stateHull z.1 = K.stateHull z.2} := by
  let L : Set (K.States × K.States) := {z | z.1.val ∈ Config.inhabitedSet}
  let R : Set (K.States × K.States) := {z | z.2.val ∈ Config.inhabitedSet}
  have hl : MeasurableSet L := (measurable_subtype_coe.comp measurable_fst) Config.inhabited_meas
  have hr : MeasurableSet R := (measurable_subtype_coe.comp measurable_snd) Config.inhabited_meas
  let f (z : ↥(L ∩ R)) := Config.hull ⟨z.val.1.val,z.property.1⟩
  let g (z : ↥(L ∩ R)) := Config.hull ⟨z.val.2.val,z.property.2⟩
  have hf : Measurable f := Config.hull_meas.comp
    (measurable_subtype_coe.comp measurable_subtype_coe.fst).subtype_mk
  have hg : Measurable g := Config.hull_meas.comp
    (measurable_subtype_coe.comp measurable_subtype_coe.snd).subtype_mk
  convert ((hl.inter hr).subtype_image (measurableSet_eq_fun hf hg)).union
    (hl.compl.inter hr.compl) using 1
  ext z
  constructor
  · intro h
    change K.stateHull z.1 = K.stateHull z.2 at h
    by_cases hz : (K.stateHull z.1).Nonempty
    · have hp : z ∈ L ∩ R :=
        ⟨(K.hull_nonempty _).mp hz,(K.hull_nonempty _).mp (h ▸ hz)⟩
      exact Or.inl ⟨⟨z,hp⟩,TopologicalSpace.NonemptyCompacts.ext h,rfl⟩
    exact Or.inr ⟨fun h₁ => hz ((K.hull_nonempty _).mpr h₁),
      fun h₂ => hz (h.symm ▸ (K.hull_nonempty _).mpr h₂)⟩
  · rintro (⟨y,hy,rfl⟩|⟨h₁,h₂⟩)
    · exact congrArg (fun x : Shape => (x : Set Plane)) (show f y = g y from hy)
    exact (not_nonempty_iff_eq_empty.mp (mt (K.hull_nonempty z.1).mp h₁)).trans
      (not_nonempty_iff_eq_empty.mp (mt (K.hull_nonempty z.2).mp h₂)).symm

theorem wet_hull_subset {s t : K.States} {W : Set Plane}
    (h : (K.stateHull s).extremePoints ℝ ⊆ W)
    (hx : ∀ x ∈ W, x ∈ s.val.pts → x ∈ t.val.pts) : K.stateHull s ⊆ K.stateHull t := by
  have hs : IsCompact (K.stateHull s) := s.val.pts.finite_toSet.isCompact_convexHull
  have ht : IsCompact (K.stateHull t) := t.val.pts.finite_toSet.isCompact_convexHull
  have he := closure_convexHull_extremePoints hs (convex_convexHull ℝ _)
  rw [← he]
  exact closure_minimal (convexHull_mono (fun x hm => hx x (h hm)
    (extremePoints_convexHull_subset hm))) ht.isClosed

theorem wet_hulls (h39 : Pardon.Equation39) (n : ℕ) (hv : K.V = 1)
    {W : Set Plane} (hm : MeasurableSet W) (hs : W ⊆ K.carrier)
    {E : Set K.States} (hE : MeasurableSet E)
    (hvx : ∀ s ∉ E, (K.stateHull s).extremePoints ℝ ⊆ W) :
    ∃ R : Measure (K.States × K.States), IsProbabilityMeasure R ∧
      R.map Prod.fst = K.binLaw n ∧ R.map Prod.snd = K.poissonLaw n ∧
      R {z | K.stateHull z.1 ≠ K.stateHull z.2} ≤ volume W + K.binLaw n E + K.poissonLaw n E := by
  obtain ⟨R,hr,h₁,h₂,H⟩ := K.wet_coupling h39 n hv hm hs
  refine ⟨R,hr,h₁,h₂,?_⟩
  let A : Set (K.States × K.States) := Prod.fst ⁻¹' E
  let B : Set (K.States × K.States) := Prod.snd ⁻¹' E
  let S := {z : K.States × K.States | K.stateHull z.1 ≠ K.stateHull z.2}
  have hh : R (S \ (A ∪ B)) ≤ volume W := by
    refine H _ (K.hull_equal_meas.compl.diff ((measurable_fst hE).union (measurable_snd hE))) ?_
    rintro z hz ⟨hne,h⟩
    have hu := hvx z.1 (fun he => h (Or.inl he))
    have hw := hvx z.2 (fun he => h (Or.inr he))
    exact hne (Subset.antisymm (K.wet_hull_subset hu fun x h => (hz x h).mp)
      (K.wet_hull_subset hw fun x h => (hz x h).mpr))
  have sub : S ⊆ (S \ (A ∪ B)) ∪ (A ∪ B) := by simp
  rw [← h₁,← h₂,Measure.map_apply measurable_fst hE,Measure.map_apply measurable_snd hE,add_assoc]
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add hh (measure_union_le _ _)))
end
end PoissonPolygons.Body
