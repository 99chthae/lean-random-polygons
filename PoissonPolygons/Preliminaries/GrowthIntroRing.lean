module
public import PoissonPolygons.Preliminaries.IndepKeep
public import Mathlib.MeasureTheory.Measure.MeasuredSets
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open scoped NNReal Classical symmDiff
open MeasurableSpace Outside
namespace Growth

theorem finite_domination {K : Body} (P Q : Measure K.States)
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ t : Finset Test, ∀ S : Set K.States, MeasurableSet[fields K univ t] S →
      P S ≤ Q S) : P ≤ Q := by
  let C := {S : Set K.States | ∃ t : Finset Test, MeasurableSet[fields K univ t] S}
  have hr : IsSetRing C := by
    refine ⟨⟨∅,@MeasurableSet.empty _ (fields K univ ∅)⟩,?_,?_⟩
    · rintro _ _ ⟨t,ht⟩ ⟨u,hu⟩
      exact ⟨t ⊔ u,@MeasurableSet.union _ _ _ _
        (fields_mono K univ (le_sup_left (a := t) (b := u)) _ ht)
        (fields_mono K univ le_sup_right _ hu)⟩
    rintro _ _ ⟨t,ht⟩ ⟨u,hu⟩
    exact ⟨t ⊔ u,@MeasurableSet.diff _ _ _ _
      (fields_mono K univ (le_sup_left (a := t) (b := u)) _ ht)
      (fields_mono K univ le_sup_right _ hu)⟩
  have he : (inferInstance : MeasurableSpace K.States) = generateFrom C := by
    refine le_antisymm ?_ (generateFrom_le (by
      rintro s ⟨t,ht⟩
      exact fields_le K MeasurableSet.univ t _ ht))
    have hh := keep_le K MeasurableSet.univ
    have hk : K.keep univ = id := by
      funext s
      apply Subtype.ext
      change (K.keep univ s).val.pts = s.val.pts
      simp [keep,Config.pts]
    rw [hk,MeasurableSpace.comap_id] at hh
    exact hh.trans (iSup_le fun t _ hs => measurableSet_generateFrom ⟨t,hs⟩)
  apply Measure.le_intro
  intro s hs _
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨u,⟨t,hu⟩,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := P+Q) hr ⟨{univ},countable_singleton _,singleton_subset_iff.mpr ⟨∅,@MeasurableSet.univ _ _⟩,
      by simp⟩ he hs (ENNReal.coe_pos.mpr hε)
  rw [Measure.add_apply] at he
  have hp := measure_mono (μ := P) (show s ⊆ u ∪ (u ∆ s) from by
    intro x hx; simp only [mem_union,mem_symmDiff]; tauto)
  have hq := measure_mono (μ := Q) (show u ⊆ s ∪ (u ∆ s) from by
    intro x hx; simp only [mem_union,mem_symmDiff]; tauto)
  refine hp.trans ((measure_union_le _ _).trans ?_)
  calc
    _ ≤ (Q s + Q (u ∆ s)) + P (u ∆ s) := by
      exact add_le_add_left ((h t u hu).trans (hq.trans (measure_union_le _ _))) _
    _ = Q s + (P (u ∆ s) + Q (u ∆ s)) := by rw [add_assoc,add_comm (Q (u ∆ s))]
    _ ≤ _ := by gcongr

end Growth
end
end PoissonPolygons.Body
