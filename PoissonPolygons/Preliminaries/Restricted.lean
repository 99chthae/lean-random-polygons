module
public import PoissonPolygons.Preliminaries.Insertion
open MeasureTheory Set
noncomputable section
namespace PoissonPolygons
@[expose] public section
open scoped Classical

namespace Body
abbrev States (K : Body) := ↥(Config.supported K)
variable (K : Body)

/-- Insertion on K, extended by the identity off K to work with restricted volume. -/
def insertAt (x : Plane) (s : K.States) : K.States :=
  if hx : x ∈ K.carrier then ⟨Config.addPoint x s.val, Config.add_mem s.property hx⟩ else s

theorem insertAt_meas : Measurable (Function.uncurry K.insertAt) := by
  suffices hh : Measurable (fun p : Plane × K.States => (K.insertAt p.1 p.2).val) from
    hh.subtype_mk (h := fun p => (K.insertAt p.1 p.2).property)
  have hh : Measurable (fun p : Plane × K.States => Config.addPoint p.1 p.2.val) :=
    Config.addPoint_meas.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hi : Measurable (fun p : Plane × K.States => if p.1 ∈ K.carrier then Config.addPoint p.1 p.2.val else p.2.val) := hh.ite (measurable_fst K.compact.measurableSet)
    (measurable_subtype_coe.comp measurable_snd)
  convert hi using 1
  funext p
  simp only [insertAt]
  split <;> rfl

theorem insertAt_pts (x : Plane) (hx : x ∈ K.carrier) (s : K.States) :
    (K.insertAt x s).val.pts = insert x s.val.pts := by
  rw [insertAt,dif_pos hx]
  rfl

theorem collision_null (s : K.States) :
    ∀ᵐ x ∂volume.restrict K.carrier, x ∉ s.val.pts :=
  ae_restrict_of_ae (ae_iff.mpr (by simpa using s.val.pts.finite_toSet.measure_zero volume))

theorem collision_pair_null (s : K.States) :
    ∀ᵐ p ∂(volume.restrict K.carrier).prod (volume.restrict K.carrier),
      p.1 ∉ s.val.pts ∧ p.2 ∉ s.val.pts ∧ p.1 ≠ p.2 := by
  let μ := volume.restrict K.carrier
  haveI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact K.compact.measure_lt_top⟩
  have h := s.val.pts.finite_toSet.measurableSet.compl
  apply (Measure.ae_prod_iff_ae_ae ((measurable_fst h).inter
    ((measurable_snd h).inter (measurableSet_eq_fun measurable_fst measurable_snd).compl))).mpr
  filter_upwards [K.collision_null s] with x hx
  filter_upwards [K.collision_null s, ae_restrict_of_ae (show ∀ᵐ y ∂(volume : Measure Plane), y ≠ x
    from volume.ae_ne x)] with y hy hne
  exact ⟨hx,hy,hne.symm⟩

namespace Division
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)
def N (i : Fin d.m) (s : K.States) := d.localCount i s.val.pts
def A (i : Fin d.m) (s : K.States) := d.localArea i s.val.pts
theorem N_meas (i : Fin d.m) : Measurable (d.N i) :=
  (d.localCount_meas i).comp measurable_subtype_coe
theorem A_meas (i : Fin d.m) : Measurable (d.A i) :=
  (d.localArea_meas i).comp measurable_subtype_coe
theorem decompose (s : K.States) :
    (∑ i, d.N i s) = (vertexCount s.val.pts : ℝ) ∧ (∑ i, d.A i s) = K.missed s.val.pts :=
  ⟨d.localCount_sum _, d.localArea_sum _⟩

theorem N_sq {P : Measure K.States}
    (h : MemLp (fun s : K.States => (s.val.pts.card : ℝ)) 2 P) (i : Fin d.m) :
    MemLp (d.N i) 2 P := by
  apply h.mono' (d.N_meas i).aestronglyMeasurable
  filter_upwards with s
  rw [N,Real.norm_eq_abs,abs_of_nonneg (d.localCount_nonneg i s.val.pts)]
  exact (d.localCount_le i _).trans (Nat.cast_le.mpr (vertexCount_le_card _))

theorem A_sq (P : Measure K.States) [IsFiniteMeasure P] (i : Fin d.m) :
    MemLp (d.A i) 2 P := by
  apply (memLp_const K.V).mono' (d.A_meas i).aestronglyMeasurable
  filter_upwards with s
  rw [A,Real.norm_eq_abs,abs_of_nonneg (d.localArea_nonneg i s.val.pts)]
  exact d.localArea_le_volume i _
end Division
end Body
end
end PoissonPolygons
