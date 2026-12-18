module
public import PoissonPolygons.Preliminaries.Factorial

open MeasureTheory Set Real TopologicalSpace Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Config
variable {K : Body} {P : Measure K.States} {n : ℕ}

theorem point_count_pos (s : K.States) {x : Plane} (hx : x ∈ s.val.pts) :
    0 < K.counting s {x} := by
  rw [K.counting_apply _ _ (measurableSet_singleton x)]
  have hp : 0 < count {x} s.val :=
    (ncard_pos (s.val.pts.finite_toSet.inter_of_left _)).mpr ⟨x,hx,rfl⟩
  exact_mod_cast hp

theorem tuple_pos (B : Fin n → Set Plane) (s : K.States) (x : Fin n → Plane)
    (hx : ∀ i, x i ∈ s.val.pts) (hb : ∀ i, x i ∈ B i) :
    0 < tupleMeasure B s {x} := by
  have he : ({x} : Set (Fin n → Plane)) = Set.pi univ (fun i => {x i}) := by
    ext y
    simp [funext_iff]
  rw [tupleMeasure,he,Measure.pi_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [Measure.restrict_apply (measurableSet_singleton _),inter_eq_self_of_subset_left
    (singleton_subset_iff.mpr (hb i))]
  exact (point_count_pos s (hx i)).ne'

theorem IsUnitPoisson.transfer_box (hp : K.IsUnitPoisson P)
    (B : Fin n → Set Plane) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    {R : (Fin n → Plane) → Prop}
    (hr : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => volume.restrict K.carrier), R x) :
    ∀ᵐ s ∂P, ∀ x : Fin n → Plane, (∀ i, x i ∈ s.val.pts) → (∀ i, x i ∈ B i) → R x := by
  letI : IsFiniteMeasure (volume.restrict K.carrier) :=
    isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have h : ∀ᵐ x ∂P.bind (tupleMeasure B), R x := by
    rw [hp.tuple_law B hB hd,← Measure.restrict_pi_pi]
    exact ae_restrict_of_ae hr
  filter_upwards [Measure.ae_ae_of_ae_bind (tupleMeasure_meas B hB).aemeasurable h] with s hs
  intro x hx hb
  by_contra hn
  exact (tuple_pos B s x hx hb).ne'
    (measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp hs))

/-- Null tuples for product area are absent among distinct configuration
points. Countably many disjoint boxes suffice by second countability. -/
theorem IsUnitPoisson.transfer (hp : K.IsUnitPoisson P) {R : (Fin n → Plane) → Prop}
    (hr : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => volume.restrict K.carrier), R x) :
    ∀ᵐ s ∂P, ∀ x : Fin n → Plane, (∀ i, x i ∈ s.val.pts) → Function.Injective x → R x := by
  have hall : ∀ᵐ s ∂P, ∀ B : Fin n → countableBasis Plane,
      Pairwise (fun i j => Disjoint (B i).val (B j).val) →
      ∀ x : Fin n → Plane, (∀ i, x i ∈ s.val.pts) → (∀ i, x i ∈ (B i).val) → R x := by
    apply ae_all_iff.mpr
    intro B
    by_cases hd : Pairwise (fun i j => Disjoint (B i).val (B j).val)
    · exact (hp.transfer_box (fun i => (B i).val)
        (fun i => (isOpen_of_mem_countableBasis (B i).property).measurableSet) hd hr).mono
        (fun _ hs _ => hs)
    exact Eventually.of_forall (fun _ h => (hd h).elim)
  filter_upwards [hall] with s hs
  intro x hx hi
  have hd : Pairwise (fun i j => Disjoint (𝓝 (x i)) (𝓝 (x j))) :=
    fun _ _ h => disjoint_nhds_nhds.mpr (hi.ne h)
  obtain ⟨B,hB,hdis⟩ := hd.exists_mem_filter_basis_of_disjoint
    (fun i => (isBasis_countableBasis Plane).nhds_hasBasis (a := x i))
  exact hs (fun i => ⟨B i,(hB i).1⟩) hdis x hx (fun i => (hB i).2)

end
end PoissonPolygons.Body
