module
public import PoissonPolygons.Preliminaries.Support
public import PoissonPolygons.Preliminaries.VisibleBase
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open Set Real Metric Topology TopologicalSpace
noncomputable section
namespace PoissonPolygons
@[expose] public section

abbrev Shape := NonemptyCompacts Plane
instance shapeMeas : MeasurableSpace Shape := borel Shape
instance shapeBorel : BorelSpace Shape := ⟨rfl⟩

theorem support_sub_le (S T : Shape) (θ : Angle) :
    support S θ - support T θ ≤ dist S T := by
  obtain ⟨x,hx,he⟩ := support_attained S.isCompact S.nonempty θ
  rw [← he, NonemptyCompacts.dist_eq]
  by_contra! h
  obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hx h
    (hausdorffEDist_ne_top_of_nonempty_of_bounded S.nonempty T.nonempty
      S.isCompact.isBounded T.isCompact.isBounded)
  have hl := real_inner_le_norm (x-y) (normal θ)
  rw [← proj_eq, map_sub, norm_normal, mul_one, ← dist_eq_norm] at hl
  linarith [le_support T.isCompact hy θ]

theorem support_lipschitz (θ : Angle) :
    LipschitzWith 1 (fun S : Shape => support S θ) := by
  apply LipschitzWith.of_dist_le_mul
  intro S T
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
  exact ⟨support_sub_le S T θ,by rw [dist_comm]; exact support_sub_le T S θ⟩

/-- Full finite polygons with the Hausdorff topology, independent of generators. -/
def Polygon := {S : Shape // (interior (S : Set Plane)).Nonempty ∧
  ∃ s : Finset Plane, convexHull ℝ (s : Set Plane) = (S : Set Plane)}
deriving TopologicalSpace, MeasurableSpace

namespace Polygon
instance : BorelSpace Polygon := inferInstanceAs (BorelSpace {S : Shape //
  (interior (S : Set Plane)).Nonempty ∧ ∃ s : Finset Plane,
    convexHull ℝ (s : Set Plane) = (S : Set Plane)})
instance : SecondCountableTopology Polygon := by unfold Polygon; infer_instance

variable (Q : Polygon)
def carrier : Set Plane := Q.val
def gen : Finset Plane := Q.property.2.choose
theorem hull : convexHull ℝ (Q.gen : Set Plane) = Q.carrier := Q.property.2.choose_spec
theorem full : (interior Q.carrier).Nonempty := Q.property.1
theorem gen_ne : Q.gen.Nonempty := by
  by_contra h
  have he := Q.hull
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty, convexHull_empty] at he
  exact Q.val.nonempty.ne_empty he.symm

def h (θ : Angle) := support Q.carrier θ
theorem h_max (θ : Angle) : Q.h θ = Q.gen.sup' Q.gen_ne (proj θ) := by
  unfold h
  rw [← Q.hull, support_hull, support_max _ Q.gen_ne]

theorem h_cont : Continuous Q.h := by
  simp_rw [funext Q.h_max]
  exact Continuous.finset_sup'_apply (f := fun p θ => proj θ p) Q.gen_ne
    fun p _ => by simp only [proj_eq]; exact continuous_const.inner Body.continuous_normal

theorem h_cont_shape (θ : Angle) : Continuous (fun T : Polygon => T.h θ) := by
  exact (support_lipschitz θ).continuous.comp (continuous_subtype_val (p := fun S : Shape =>
    (interior (S : Set Plane)).Nonempty ∧ ∃ s : Finset Plane,
    convexHull ℝ (s : Set Plane) = (S : Set Plane)))

theorem visible_iff (z : Plane) (θ : Angle) :
    Visible Q.gen z θ ↔ Q.h θ < proj θ z := by
  rw [h_max,Finset.sup'_lt_iff]
  rfl

theorem outside (z : Plane) (θ : Angle) (hz : Q.h θ < proj θ z) : z ∉ Q.carrier :=
  fun h => hz.not_ge (le_support Q.val.isCompact h θ)
end Polygon
end
end PoissonPolygons
