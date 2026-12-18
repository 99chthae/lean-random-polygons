module
public import PoissonPolygons.Preliminaries.SimplePoisson
public import PoissonPolygons.Preliminaries.CountFamily
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory MeasurableSpace Set Real ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Config
variable {K : Body} {P : Measure K.States}

theorem poisson_first_moment (r : ℝ≥0) :
    (∑' n : ℕ, (n : ℝ≥0∞) * poissonPMF r n) = r := by
  have he (n : ℕ) : ((n+1 : ℕ) : ℝ≥0∞) * poissonPMF r (n+1) =
      (r : ℝ≥0∞) * poissonPMF r n := by
    change _ * ENNReal.ofReal (poissonPMFReal r (n+1)) =
      _ * ENNReal.ofReal (poissonPMFReal r n)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [poissonPMFReal,poissonPMFReal,Nat.factorial_succ,pow_succ]
    push_cast
    field_simp
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, (poissonPMF r).tsum_coe]
  simp

theorem IsUnitPoisson.expected_count (hp : K.IsUnitPoisson P) {A : Set Plane}
    (hA : MeasurableSet A) :
    (∫⁻ s, K.counting s A ∂P) = (volume.restrict K.carrier) A := by
  let N := fun s : K.States => count A s.val
  have hm : Measurable N := (count_meas hA).comp measurable_subtype_coe
  letI : IsFiniteMeasure (volume.restrict K.carrier) :=
    isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have he (n : ℕ) : P.map N {n} = poissonPMF ((volume.restrict K.carrier) A).toNNReal n := by
    rw [Measure.map_apply hm (measurableSet_singleton n),← hp.finite A hA n]
    congr 1
    ext s
    simp [N,K.counting_apply _ _ hA]
  simp_rw [K.counting_apply _ _ hA]
  rw [← lintegral_map (f := fun n : ℕ => (n : ℝ≥0∞)) (measurable_of_countable _) hm,
    lintegral_countable']
  simp_rw [he]
  rw [poisson_first_moment,ENNReal.coe_toNNReal (measure_ne_top _ _)]

variable {n : ℕ}

def tupleMeasure (B : Fin n → Set Plane) (s : K.States) : Measure (Fin n → Plane) :=
  Measure.pi (fun i => (K.counting s).restrict (B i))

instance tupleMeasure_finite (B : Fin n → Set Plane) (s : K.States) :
    IsFiniteMeasure (tupleMeasure B s) := by unfold tupleMeasure; infer_instance

theorem tupleMeasure_meas (B : Fin n → Set Plane) (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (tupleMeasure (K := K) B) := by
  have hu : Measurable (fun s : K.States => tupleMeasure B s univ) := by
    simp only [tupleMeasure,Measure.pi_univ,Measure.restrict_apply_univ]
    exact Finset.measurable_prod _ (fun i _ =>
      (Measure.measurable_coe (hB i)).comp K.counting_meas)
  apply Measure.measurable_of_measurable_coe
  intro E hE
  induction E, hE using MeasurableSpace.induction_on_inter (generateFrom_pi (α := fun _ : Fin n => Plane)).symm (isPiSystem_pi (α := fun _ : Fin n => Plane)) with
  | empty => simp
  | basic E h =>
    obtain ⟨A,hA,rfl⟩ := h
    simp only [tupleMeasure,Measure.pi_pi,Measure.restrict_apply' (hB _)]
    exact Finset.measurable_prod _ (fun i _ =>
      (Measure.measurable_coe ((show MeasurableSet (A i) from hA i (mem_univ i)).inter
        (hB i))).comp K.counting_meas)
  | compl E hE ih =>
    simp_rw [measure_compl hE (measure_ne_top _ _)]
    exact hu.sub ih
  | iUnion E hd hm ih =>
    simp_rw [measure_iUnion hd hm]
    exact Measurable.ennreal_tsum ih

/-- On pairwise disjoint boxes the expected product counting measure agrees
with product area, first on rectangles by independence, then on all Borel sets. -/
theorem IsUnitPoisson.tuple_law (hp : K.IsUnitPoisson P)
    (B : Fin n → Set Plane) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    P.bind (tupleMeasure B) =
      Measure.pi (fun i => (volume.restrict K.carrier).restrict (B i)) := by
  letI : IsFiniteMeasure (volume.restrict K.carrier) :=
    isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  symm
  apply Measure.pi_eq
  intro A hA
  let C := fun i => A i ∩ B i
  have hC : ∀ i, MeasurableSet (C i) := fun i => (hA i).inter (hB i)
  have hc : Pairwise (fun i j => Disjoint (C i) (C j)) :=
    fun i j h => (hd h).mono inter_subset_right inter_subset_right
  rw [Measure.bind_apply (MeasurableSet.univ_pi hA) (tupleMeasure_meas B hB).aemeasurable]
  simp only [tupleMeasure,Measure.pi_pi,Measure.restrict_apply' (hB _)]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (hp.independent n C hC hc)
    (fun i => (Measure.measurable_coe (hC i)).comp K.counting_meas)]
  exact Finset.prod_congr rfl fun i _ => hp.expected_count (hC i)

end
end PoissonPolygons.Body
