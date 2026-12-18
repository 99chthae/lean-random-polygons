module
public import PoissonPolygons.Preliminaries.GrowthIntroJoint
public import PoissonPolygons.Preliminaries.GrowthIntroRing
public import PoissonPolygons.Preliminaries.Comparison
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open scoped NNReal Classical symmDiff
open MeasurableSpace Outside
namespace Growth

theorem law_le (K : Body) {P Q : Measure K.States}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (ι : Type) [Fintype ι] (A : ι → Set Plane), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) → ∀ k : ι → ℕ, P (joint K A k) ≤ Q (joint K A k)) :
    P ≤ Q := by
  apply finite_domination
  intro u S hS
  let ι := u → Bool
  let A := atom univ u
  have ha := atom_meas univ u MeasurableSet.univ
  have hd := atom_disj univ u
  let N := fun s : K.States => fun i : ι => K.counting s (A i)
  have he : fields K univ u ≤ MeasurableSpace.comap N inferInstance := by
    refine (atoms_le K MeasurableSet.univ u).trans (iSup_le fun i => ?_)
    exact (Measurable.comap_le ((measurable_pi_apply i).comp
      (Measurable.of_comap_le (le_refl (MeasurableSpace.comap N inferInstance)))))
  obtain ⟨B,_,hB⟩ := he _ hS
  let D := {k : ι → ℕ // (fun i => (k i : ℝ≥0∞)) ∈ B}
  have eq : S = ⋃ k : D, joint K A k.val := by
    rw [← hB]
    ext s
    constructor
    · intro hs
      let k := fun i : ι => Config.count (A i) s.val
      have hh : N s = (fun i => (k i : ℝ≥0∞)) := funext fun i => K.counting_apply _ _ (ha i)
      change N s ∈ B at hs
      rw [hh] at hs
      exact mem_iUnion.mpr ⟨⟨k,hs⟩,fun i => congrFun hh i⟩
    intro hs
    obtain ⟨k,hk⟩ := mem_iUnion.mp hs
    change N s ∈ B
    rw [show N s = (fun i => (k.val i : ℝ≥0∞)) from funext hk]; exact k.property
  have hdis : Pairwise (Function.onFun Disjoint fun k : D => joint K A k.val) := by
    intro k j h
    apply disjoint_left.mpr
    intro s hs hs'
    apply h
    apply Subtype.ext
    funext i
    exact Nat.cast_injective (R := ℝ≥0∞) ((hs i).symm.trans (hs' i))
  have hm (k : D) := joint_meas K A ha k.val
  rw [eq,measure_iUnion hdis hm,measure_iUnion hdis hm]
  exact ENNReal.tsum_le_tsum fun i => h ι A ha hd _

theorem unique (K : Body) (hv : K.V = 1) {P Q : Measure K.States}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {r : ℝ} (hr : 0 ≤ r)
    (hp : IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier))
    (hq : IsPoisson Q K.counting (ENNReal.ofReal r • volume.restrict K.carrier)) : P = Q := by
  have he (ι : Type) [Fintype ι] (A : ι → Set Plane) (ha : ∀ i, MeasurableSet (A i))
      (hd : Pairwise (Function.onFun Disjoint A)) (k : ι → ℕ) :
      P (joint K A k) = Q (joint K A k) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((joint_prob K hv A ha hd hr hp k).trans (joint_prob K hv A ha hd hr hq k).symm)
  exact le_antisymm (law_le K (fun ι _ A ha hd k => (he ι A ha hd k).le))
    (law_le K (fun ι _ A ha hd k => (he ι A ha hd k).ge))

variable (K : Body) (hv : K.V = 1)
    {P Q : Measure K.States} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (hdiff : t ≤ r+1)
    (hp : IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier))
    (hq : IsPoisson Q K.counting (ENNReal.ofReal t • volume.restrict K.carrier))

include hv hr ht hdiff hp hq

theorem domination : P ≤ ENNReal.ofReal (exp 1) • Q := by
  haveI : IsFiniteMeasure (ENNReal.ofReal (exp 1) • Q) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one];exact ENNReal.ofReal_lt_top⟩
  apply law_le K
  intro ι _ A ha hd k
  exact joint_le K hv A ha hd hr ht hdiff hp hq k

theorem mean_le (hQ : 0 < ∫ s, K.vertices s ∂Q) :
    (∫ s, K.vertices s ∂P) ≤ exp 1 * ∫ s, K.vertices s ∂Q := by
  have hi : Integrable K.vertices Q := by
    by_contra hn
    exact hQ.ne' (integral_undef hn)
  have hh := integral_mono_measure (domination K hv hr ht hdiff hp hq)
    (ae_of_all _ (fun s => show 0 ≤ K.vertices s from Nat.cast_nonneg _))
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul] at hh

end Growth
end
end PoissonPolygons.Body
