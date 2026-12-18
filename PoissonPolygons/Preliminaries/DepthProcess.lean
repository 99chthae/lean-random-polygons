module
public import PoissonPolygons.Preliminaries.IndepKeep
public import PoissonPolygons.Preliminaries.Arrival
public import PoissonPolygons.Preliminaries.GeneralPosition
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Strip
variable {K : Body} {P : Measure K.States}

def depthProcess (K : Body) (a : Angle) (s : K.States) :=
  (K.counting s).map (depth a K)

theorem depthProcess_meas (K : Body) (a : Angle) : Measurable (K.depthProcess a) :=
  (Measure.measurable_map _ (depth_continuous a K).measurable).comp K.counting_meas

theorem IsUnitPoisson.depth_process (hp : K.IsUnitPoisson P) (a : Angle) :
    IsPoisson P (K.depthProcess a) (volume.restrict (Icc 0 K.V)) := by
  have hm := (depth_continuous a K).measurable
  rw [← map_depth a K]
  refine ⟨K.depthProcess_meas a,?_,?_,?_,?_⟩
  · intro s
    refine ⟨by unfold depthProcess;infer_instance, fun A hA => Or.inr ⟨Config.count (depth a K ⁻¹' A) s.val,?_⟩⟩
    rw [depthProcess,Measure.map_apply hm hA]
    exact K.counting_apply _ _ (hm hA)
  · intro n A hA hd
    simp_rw [depthProcess,Measure.map_apply hm (hA _)]
    exact hp.independent n _ (fun i => hm (hA i)) (fun _ _ h => (hd h).preimage _)
  · intro A hA _ n
    simp_rw [depthProcess,Measure.map_apply hm hA]
    exact hp.finite _ (hm hA) _
  · intro A hA h
    rw [Measure.map_apply hm hA] at h
    exact (hp.isPoisson.infinite _ (hm hA) h).mono fun s hs => by
      rw [depthProcess,Measure.map_apply hm hA,hs]

theorem IsUnitPoisson.depth_inj (hp : K.IsUnitPoisson P) (a : Angle) :
    ∀ᵐ s ∂P, InjOn (depth a K) (s.val.pts : Set Plane) := by
  filter_upwards [hp.proj_inj a] with s hs
  intro x hx y hy he
  exact hs hx hy ((tail_strict a K).injOn (mem_image_of_mem _ (s.property hx))
    (mem_image_of_mem _ (s.property hy)) he)

def afterDepth (K : Body) (a : Angle) (r : ℝ) :=
  K.keep (depth a K ⁻¹' Ioi r)

theorem afterDepth_meas (K : Body) (a : Angle) :
    Measurable (Function.uncurry (K.afterDepth a)) := by
  apply Measurable.of_comap_le
  refine le_trans (MeasurableSpace.comap_mono K.counting_sigma.le) ?_
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have h (z : ℝ × K.States) :
      K.counting (Function.uncurry (K.afterDepth a) z) B =
      (Config.count (B ∩ depth a K ⁻¹' Ioi z.1) z.2.val : ℝ≥0∞) := by
    rw [Function.uncurry,afterDepth,K.keep_count ((depth_continuous a K).measurable
      measurableSet_Ioi) hB,K.counting_apply _ _ (hB.inter
        ((depth_continuous a K).measurable measurableSet_Ioi))]
  simp_rw [Function.comp_apply,h]
  apply (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
  exact count_meas_family (K:=K) (g:=Prod.snd) (B:={p : (ℝ × K.States) × Plane | p.2 ∈ B ∧ p.1.1 < depth a K p.2}) measurable_snd
    ((measurable_snd hB).inter (measurableSet_lt measurable_fst.fst
      ((depth_continuous a K).measurable.comp measurable_snd)))

theorem IsUnitPoisson.after_process (hp : K.IsUnitPoisson P) (a : Angle) {r : ℝ} (hr : 0 ≤ r) :
    IsPoisson P (K.depthProcess a ∘ K.afterDepth a r) (volume.restrict (Ioc r K.V)) := by
  have hm := (depth_continuous a K).measurable
  have H := hp.depth_process a
  have e (A : Set ℝ) (hA : MeasurableSet A) (s : K.States) :
      (K.depthProcess a ∘ K.afterDepth a r) s A = K.depthProcess a s (A ∩ Ioi r) := by
    rw [Function.comp_apply,depthProcess,Measure.map_apply hm hA,afterDepth,
      K.keep_count (hm measurableSet_Ioi) (hm hA),depthProcess,
      Measure.map_apply hm (hA.inter measurableSet_Ioi),preimage_inter]
  have v (A : Set ℝ) (hA : MeasurableSet A) :
      volume.restrict (Ioc r K.V) A = volume.restrict (Icc 0 K.V) (A ∩ Ioi r) := by
    rw [Measure.restrict_apply hA,Measure.restrict_apply (hA.inter measurableSet_Ioi),
      inter_assoc,show Ioi r ∩ Icc 0 K.V = Ioc r K.V by
        ext t;exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hr.trans h.1.le,h.2⟩⟩]
  refine ⟨(K.depthProcess_meas a).comp (K.keep_meas (hm measurableSet_Ioi)),
    fun _ => H.counting _,?_,?_,?_⟩
  · intro n A hA hd
    simp_rw [e _ (hA _)]
    exact H.independent n _ (fun i => (hA i).inter measurableSet_Ioi)
      (fun _ _ h => (hd h).mono inter_subset_left inter_subset_left)
  · intro A hA
    simp_rw [e _ hA,v _ hA]
    exact H.finite _ (hA.inter measurableSet_Ioi)
  · intro A hA
    simp_rw [e _ hA,v _ hA]
    exact H.infinite _ (hA.inter measurableSet_Ioi)
end
end PoissonPolygons.Body
