module
public import PardonAudit.EndpointCaps

/-! # A direct depth comparison in disk coordinates

The intersection of the unit caps contains the disk of radius 1/16.
In these coordinates the norm of any point of a cap can be bounded
linearly in the inward shift of the cutting line. -/
open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Extra
@[expose] public section
open Body

def pole (a : Angle) : Plane := (1/16 : ℝ) • normal a

theorem pole_norm (a : Angle) : ‖pole a‖ = 1/16 := by
  rw [pole,norm_smul,norm_normal,Real.norm_eq_abs,abs_of_pos (by norm_num),mul_one]

theorem pole_proj (a : Angle) : proj a (pole a) = 1/16 := by
  rw [pole,map_smul,proj_normal,smul_eq_mul,mul_one]

theorem proj_lower (a : Angle) (z : Plane) : -‖z‖ ≤ proj a z := by
  rw [proj_eq]
  have h := abs_real_inner_le_norm z (normal a)
  rw [norm_normal,mul_one] at h
  exact (abs_le.mp h).1

variable {K : Body} {a b : Angle} {h : ℝ} {p z : Plane}

theorem pole_mem (hd : Metric.closedBall (0 : Plane) (1/16) ⊆ K.carrier) (a : Angle) :
    pole a ∈ K.carrier := hd (by rw [Metric.mem_closedBall,dist_zero_right,pole_norm])

/-- Join z to the pole on the common disk. The point at fraction
1/(1−16h) from the pole lies in the cap through zero. -/
theorem norm_cut (hd : Metric.closedBall (0 : Plane) (1/16) ⊆ K.carrier)
    (ha : depth a K 0 ≤ 1) (hh : h ≤ 0) (hz : z ∈ cut a K h) :
    ‖z‖ ≤ 64 - 1025 * h := by
  let d := 1 - 16*h
  have hd' : 1 ≤ d := by unfold d; linarith
  have hd0 := zero_lt_one.trans_le hd'
  have hl : 0 ≤ 1 - d⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hd')
  let y := d⁻¹ • z + (1 - d⁻¹) • pole a
  have hy : y ∈ K.carrier :=
    K.convex hz.2 (pole_mem hd a) (inv_nonneg.mpr hd0.le) hl (by ring)
  have he : d * d⁻¹ = 1 := mul_inv_cancel₀ hd0.ne'
  have hp : 0 ≤ proj a y := by
    unfold y
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,pole_proj]
    apply nonneg_of_mul_nonneg_right _ hd0
    rw [mul_add,← mul_assoc,he,one_mul,← mul_assoc,mul_sub,mul_one,he]
    unfold d
    linarith [show h ≤ proj a z from hz.1]
  rw [depth,map_zero] at ha
  have hb : ‖y‖ ≤ 64 := (disk_norm_bound K le_rfl (by norm_num : (0:ℝ) < 1/16)
    hd (ha.trans (by norm_num)) ⟨hp,hy⟩).trans_eq (by norm_num)
  have ht := norm_sub_le y ((1-d⁻¹) • pole a)
  rw [show y - (1-d⁻¹) • pole a = d⁻¹ • z from add_sub_cancel_right _ _,norm_smul,
    norm_smul,pole_norm,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd0),
    abs_of_nonneg hl] at ht
  have hm := mul_le_mul_of_nonneg_left (ht.trans (add_le_add_left hb _)) hd0.le
  rw [← mul_assoc,he,one_mul,mul_add,← mul_assoc,mul_sub,mul_one,he] at hm
  unfold d at hm
  linarith

/-- Two applications of the linear bound compare the entire second cap
to the projection distance of p from the pole of the first cap. -/
theorem cross_cut (hd : Metric.closedBall (0 : Plane) (1/16) ⊆ K.carrier)
    (ha : depth a K 0 ≤ 1) (hb : depth b K 0 ≤ 1)
    (hp : p ∈ K.carrier) (hz : z ∈ cut b K (proj b p)) :
    ‖z‖ ≤ 65664 - 1050625 * min 0 (proj a p) := by
  have hu := norm_cut hd ha (min_le_left 0 (proj a p))
    (show p ∈ cut a K _ from ⟨min_le_right (0:ℝ) (proj a p),hp⟩)
  have hv := norm_cut hd hb (neg_nonpos.mpr (norm_nonneg p))
    (show z ∈ cut b K _ from ⟨(proj_lower b p).trans hz.1,hz.2⟩)
  linarith

/-- A fixed homothety sends the second cap through p into the larger
of the first caps through p and through zero. -/
theorem shrink (hd : Metric.closedBall (0 : Plane) (1/16) ⊆ K.carrier)
    (ha : depth a K 0 ≤ 1) (hb : depth b K 0 ≤ 1) (hp : p ∈ K.carrier) :
    AffineMap.homothety (pole a) (1/1050625 : ℝ) '' cut b K (proj b p) ⊆
      cut a K (min 0 (proj a p)) := by
  rintro _ ⟨x,hx,rfl⟩
  constructor
  · have h := cross_cut hd ha hb hp hx
    change min 0 (proj a p) ≤ proj a ((1/1050625 : ℝ) • (x - pole a) + pole a)
    rw [map_add,map_smul,map_sub,smul_eq_mul,pole_proj]
    linarith [proj_lower a x]
  rw [AffineMap.homothety_eq_lineMap]
  exact K.convex.lineMap_mem (pole_mem hd a) hx.2 (by constructor <;> norm_num)

end
end PoissonPolygons.Pardon.Extra
