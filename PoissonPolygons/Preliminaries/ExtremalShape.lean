module
public import PoissonPolygons.Preliminaries.Scaling
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PardonAudit.TriangleChord
open MeasureTheory Set Real Filter
open scoped ENNReal Topology
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section

/-- A regular local C² defining function with positive second fundamental
form, expressed on nonzero tangent vectors. -/
def Curved (S : Set Plane) : Prop :=
  ∀ x ∈ frontier S, ∃ f : Plane → ℝ, ContDiffAt ℝ 2 f x ∧ fderiv ℝ f x ≠ 0 ∧
    (∀ᶠ y in 𝓝 x, y ∈ S ↔ f y ≤ f x) ∧
    ∀ v : Plane, v ≠ 0 → fderiv ℝ f x v = 0 →
      0 < fderiv ℝ (fderiv ℝ f) x v v

def Polygonal (S : Set Plane) : Prop :=
  ∃ D : Finset (ℝ × ℝ × ℝ), ∀ p : Plane,
    p ∈ S ↔ ∀ d ∈ D, d.1*p 0 + d.2.1*p 1 ≤ d.2.2

/-- Pardon (2011), remark immediately after (1.4) on the orders
achieved by fixed polygons and positively curved C² bodies under dilation.
The other directions are already covered by (1.4). -/
def Equation14Sharp : Prop :=
  ∀ S : Set Plane, IsCompact S → Convex ℝ S → (interior S).Nonempty →
    ∃ c C v : ℝ, 0 < c ∧ 0 < C ∧ 0 < v ∧ ∀ (r : ℝ) (hr : 0 < r),
    let D := Body.dilate hr '' S
    v ≤ volume.real D → ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (η : Ω → Config), PolygonProcess D P η →
      let E := ∫ ω, polygonA D (η ω) ∂P
      (Curved S → c * volume.real D^(1/3:ℝ) ≤ E) ∧
      (Polygonal S → E ≤ C * log (volume.real D))

theorem curved_exists : ∃ K : Body, K.V = 1 ∧ Curved K.carrier := by
  let R := √(1/π)
  have hr : 0 < R := by unfold R; positivity
  let K : Body := ⟨Metric.closedBall (0 : Plane) R,isCompact_closedBall _ _,convex_closedBall _ _,
    0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩
  refine ⟨K,?_,?_⟩
  · change volume.real (Metric.closedBall (0 : Plane) R) = 1
    rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal pi_pos.le,
      show R^2 = 1/π from sq_sqrt (by positivity),div_mul_cancel₀ _ pi_pos.ne']
  intro x hx
  change x ∈ frontier (Metric.closedBall (0 : Plane) R) at hx
  rw [frontier_closedBall _ hr.ne',Metric.mem_sphere,dist_zero_right] at hx
  refine ⟨fun y => ‖y‖^2,(contDiff_norm_sq ℝ).contDiffAt,?_,?_,?_⟩
  · intro he
    have hh := DFunLike.congr_fun he x
    rw [fderiv_norm_sq_apply] at hh
    simp [inner_self_eq_norm_sq_to_K,hx,hr.ne'] at hh
  · apply Eventually.of_forall
    intro y
    change y ∈ Metric.closedBall (0 : Plane) R ↔ _
    simp only [Metric.mem_closedBall,dist_zero_right,hx]
    exact (sq_le_sq₀ (norm_nonneg _) hr.le).symm
  intro v hv _
  rw [fderiv_norm_sq]
  change 0 < (fderiv ℝ (⇑(2 • (innerSL ℝ (E:=Plane)))) x) v v
  rw [ContinuousLinearMap.fderiv]
  simp [inner_self_eq_norm_sq_to_K]
  positivity

open TriangleAudit in
theorem polygonal_exists : ∃ K : Body, K.V = 1 ∧ Polygonal K.carrier := by
  let K : Body := ⟨triangle 1,tri_compact _,tri_convex _,by
    by_contra! h
    have hz := measure_interior_of_null_frontier ((tri_convex 1).addHaar_frontier volume)
    rw [h,measure_empty,triangle_volume (by norm_num)] at hz
    norm_num at hz⟩
  refine ⟨K,?_,{(1,-1,0),(-1,-1,0),(0,1,1)},?_⟩
  · change (volume (triangle 1)).toReal = 1
    rw [triangle_volume (by norm_num)]
    norm_num
  intro p
  change p ∈ triangle 1 ↔ _
  simp [triangle,abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

end
end PoissonPolygons.Pardon
