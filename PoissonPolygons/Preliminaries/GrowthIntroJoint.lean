module
public import PoissonPolygons.Preliminaries.BinLaw
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open scoped NNReal Classical symmDiff
open MeasurableSpace Outside
namespace Growth

variable (K : Body) (hv : K.V = 1) {ι : Type} [Fintype ι]
    (A : ι → Set Plane) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A))

def joint (k : ι → ℕ) := {s : K.States | ∀ i, K.counting s (A i) = k i}

include ha in
theorem joint_meas (k : ι → ℕ) : MeasurableSet (joint K A k) := by
  simp only [joint,setOf_forall]
  exact MeasurableSet.iInter fun i =>
    ((Measure.measurable_coe (ha i)).comp K.counting_meas) (measurableSet_singleton _)

include ha hd hv in
theorem joint_prob {P : Measure K.States} {r : ℝ} (hr : 0 ≤ r)
    (hp : IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier))
    (k : ι → ℕ) :
    P.real (joint K A k) =
      let μ := volume.restrict K.carrier
      exp (-(r*μ.real (⋃ i, A i))) * ∏ i, (r * μ.real (A i))^(k i) / (k i).factorial := by
  let μ := volume.restrict K.carrier
  haveI : IsProbabilityMeasure μ := K.uniform_prob hv
  let e := (Fintype.equivFin ι).symm
  have hi : iIndepFun (fun (i : ι) (s : K.States) => K.counting s (A i)) P :=
    iIndepFun.of_precomp e.surjective (hp.independent _ (fun j => A (e j))
      (fun j => ha _) (fun _ _ h => hd (e.injective.ne h)))
  have he := hi.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i => {(k i : ℝ≥0∞)}) (fun i _ => measurableSet_singleton _)
  have he' : P (joint K A k) = ∏ i, P {s | K.counting s (A i) = k i} := by
    simpa [joint,setOf_forall,preimage] using he
  have hh (i : ι) : P.real {s | K.counting s (A i) = k i} =
      exp (-(r*μ.real (A i))) * ((r*μ.real (A i))^(k i) / (k i).factorial) := by
    rw [Measure.real,hp.finite _ (ha i) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top μ _))]
    change (ENNReal.ofReal (poissonPMFReal (ENNReal.ofReal r * μ (A i)).toNNReal (k i))).toReal = _
    rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg,poissonPMFReal,
      ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr,mul_div_assoc]
    rfl
  change _ = exp (-(r*μ.real (⋃ i, A i))) * _
  rw [Measure.real,he',ENNReal.toReal_prod]
  simp_rw [← Measure.real_def,hh]
  rw [Finset.prod_mul_distrib,measureReal_iUnion_fintype hd ha,Finset.mul_sum,
    ← Finset.sum_neg_distrib,exp_sum]

include ha hd hv in
theorem joint_le {P Q : Measure K.States} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (hdiff : t ≤ r+1)
    (hp : IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier))
    (hq : IsPoisson Q K.counting (ENNReal.ofReal t • volume.restrict K.carrier))
    (k : ι → ℕ) : P (joint K A k) ≤ ENNReal.ofReal (exp 1) * Q (joint K A k) := by
  let μ := volume.restrict K.carrier
  haveI : IsProbabilityMeasure μ := K.uniform_prob hv
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le]
  change P.real _ ≤ _ * Q.real _
  rw [joint_prob K hv A ha hd hr hp,joint_prob K hv A ha hd (hr.trans ht) hq]
  dsimp only
  rw [← mul_assoc,← exp_add]
  have hμ : μ.real (⋃ i, A i) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hμ' : 0 ≤ μ.real (⋃ i, A i) := measureReal_nonneg
  apply mul_le_mul
  · exact exp_le_exp.mpr (by change -(r*μ.real _) ≤ 1 + -(t*μ.real _);nlinarith)
  · apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro i _
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right ht measureReal_nonneg) _) (by positivity)
  · exact Finset.prod_nonneg (fun _ _ => by positivity)
  · exact (exp_pos _).le

end Growth
end
end PoissonPolygons.Body
