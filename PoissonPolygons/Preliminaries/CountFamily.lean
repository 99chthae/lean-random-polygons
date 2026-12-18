module
public import PoissonPolygons.Preliminaries.Counting
public import PoissonPolygons.Preliminaries.LocalCap
public import Mathlib.Probability.Kernel.MeasurableLIntegral

open MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Config
variable {K : Body}

/-- The counting measure is finite at each configuration but its total
mass has no deterministic bound. The kernel lemma only needs pointwise finiteness. -/
theorem count_meas_family {X : Type*} [MeasurableSpace X] {g : X → K.States}
    (hg : Measurable g) {B : Set (X × Plane)} (hB : MeasurableSet B) :
    Measurable (fun x => Config.count (Prod.mk x ⁻¹' B) (g x).val) := by
  let κ : Kernel X Plane := ⟨fun x => K.counting (g x), K.counting_meas.comp hg⟩
  have hm := Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hB
    (fun x => K.counting_finite (g x))
  change Measurable (fun x => K.counting (g x) (Prod.mk x ⁻¹' B)) at hm
  apply measurable_to_countable'
  intro n
  convert hm (measurableSet_singleton (n : ℝ≥0∞)) using 1
  ext x
  simp only [mem_preimage,mem_singleton_iff]
  have hb : MeasurableSet (Prod.mk x ⁻¹' B) := (measurable_const.prodMk measurable_id) hB
  rw [K.counting_apply (g x) _ hb,Nat.cast_inj]

theorem forall_points_meas {X : Type*} [MeasurableSpace X] {g : X → K.States}
    (hg : Measurable g) {R : X → Plane → Prop}
    (hr : MeasurableSet {p : X × Plane | R p.1 p.2}) :
    MeasurableSet {x | ∀ y ∈ (g x).val.pts, R x y} := by
  convert count_meas_family hg hr.compl (measurableSet_singleton 0) using 1
  ext x
  simp only [mem_preimage,mem_singleton_iff,Config.count,← nonpos_iff_eq_zero,← not_lt,
    ncard_pos ((g x).val.pts.finite_toSet.inter_of_left _)]
  simp [Set.Nonempty]

theorem localM_meas (θ : Angle) (H : ℝ) :
    Measurable (fun s : K.States => localM K θ H s.val) := by
  let B := {p : K.States × Plane | p.2 ∈ K.carrier ∧ depth θ K p.2 ≤
    H * (1 + minDepth K θ p.1.val)}
  have hB : MeasurableSet B :=
    (measurable_snd K.compact.measurableSet).inter
      (measurableSet_le ((depth_continuous θ K).measurable.comp measurable_snd)
        (measurable_const.mul (measurable_const.add
          ((minDepth_meas K θ).comp (measurable_subtype_coe.comp measurable_fst)))))
  have hm := count_meas_family (K := K) (g := fun s : K.States => s) measurable_id hB
  have he (s : K.States) : localCap K θ H (minDepth K θ s.val) = Prod.mk s ⁻¹' B := rfl
  simp only [localM,he]
  exact hm

theorem localU_meas (θ : Angle) (H : ℝ) :
    Measurable (fun s : K.States => localU K θ H s.val) :=
  (measurable_const.add ((minDepth_meas K θ).comp measurable_subtype_coe)).add
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (localM_meas θ H))

end
end PoissonPolygons.Body
