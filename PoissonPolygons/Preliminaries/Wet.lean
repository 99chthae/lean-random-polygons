module
public import PoissonPolygons.Preliminaries.BinLaw
public import PoissonPolygons.Preliminaries.Visible
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

variable (K : Body)

/-- The wet part, defined by directional depths and including all cutting lines. -/
def wet (t : ℝ) : Set Plane := {x ∈ K.carrier | ∃ a : Angle, depth a K x ≤ t}

theorem wet_sub (t : ℝ) : K.wet t ⊆ K.carrier := fun _ h => h.1

theorem wet_caps (t : Icc 0 K.V) : K.wet t = ⋃ a : Angle, cap a K t := by
  ext x
  simp only [wet,mem_setOf_eq,mem_iUnion,← sublevel_eq_cap,mem_inter_iff,
    mem_preimage,mem_Iic]
  grind

theorem wet_closed (t : ℝ) : IsClosed (K.wet t) := by
  have he : K.wet t = K.carrier ∩ Prod.snd '' {p : Angle × Plane | depth p.1 K p.2 ≤ t} := by
    ext x
    simp [wet]
  rw [he]
  exact K.compact.isClosed.inter (isClosedMap_snd_of_compactSpace _
    (isClosed_le K.continuous_depth_joint continuous_const))

theorem wet_meas (t : ℝ) : MeasurableSet (K.wet t) := (K.wet_closed t).measurableSet

theorem wet_frontier {t : ℝ} (ht : 0 ≤ t) : frontier K.carrier ⊆ K.wet t := by
  intro z hz
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point K.convex.interior isOpen_interior hz.2
  let v := (InnerProductSpace.toDual ℝ Plane).symm f
  let a := ((polarCoord v).arg : Angle)
  have he (x : Plane) : f x = ‖polarCoord v‖ * proj a x := by
    have hh : ⟪v,x⟫ = f x := InnerProductSpace.toDual_symm_apply
    rw [← hh]
    exact (congrArg (fun w : Plane => ⟪w,x⟫) (polar_repr v)).symm.trans
      (real_inner_smul_left _ _ _)
  have hn : volume (cut a K (proj a z)) = 0 := by
    refine measure_mono_null ?_ (K.convex.addHaar_frontier volume)
    intro x hx
    refine ⟨subset_closure hx.2,fun hi => ?_⟩
    have h := hf x hi
    rw [he,he] at h
    exact h.not_ge (mul_le_mul_of_nonneg_left hx.1 (norm_nonneg _))
  refine ⟨K.compact.isClosed.frontier_subset hz,a,?_⟩
  rw [depth,tailArea,Measure.real,hn,ENNReal.toReal_zero]
  exact ht

theorem wet_compl_open {t : ℝ} (ht : 0 ≤ t) : IsOpen (K.carrier \ K.wet t) := by
  have he : K.carrier \ K.wet t = interior K.carrier \ K.wet t := by
    refine Subset.antisymm ?_ (diff_subset_diff_left interior_subset)
    intro x hx
    exact ⟨by_contra fun h => hx.2 (K.wet_frontier ht ⟨subset_closure hx.1,h⟩),hx.2⟩
  rw [he]
  exact isOpen_interior.sdiff (K.wet_closed t)

theorem vertices_wet {t : ℝ} (ht : 0 ≤ t) {S : Set Plane} (hs : S ⊆ K.carrier)
    (hc : K.carrier \ K.wet t ⊆ S) : S.extremePoints ℝ ⊆ K.wet t := by
  intro x hx
  by_contra hn
  have he := (K.wet_compl_open ht).mem_nhds (show x ∈ K.carrier \ K.wet t from ⟨hs hx.1,hn⟩)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_of_superset he hc)
  let u := (r/2) • normal 0
  have hu : ‖u‖ = r/2 := by rw [show u = (r/2) • normal 0 from rfl,norm_smul,norm_normal,
    Real.norm_eq_abs,abs_of_pos (by positivity),mul_one]
  have h₁ : x+u ∈ S := hb (by rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,hu];linarith)
  have h₂ : x-u ∈ S := hb (by rw [Metric.mem_ball,dist_eq_norm,sub_right_comm,
    sub_self,zero_sub,norm_neg,hu];linarith)
  have h := hx.2 h₁ h₂ ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
  have hh : u = 0 := by simpa using h
  rw [hh,norm_zero] at hu
  linarith

end
end PoissonPolygons.Body
