module
public import PoissonPolygons.Preliminaries.ShieldSigns
public import PardonAudit.Intersection
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body.Shield
@[expose] public section
open Pardon


variable (K : Body) (hv : 2 ≤ K.V)

theorem cap_map {T : Transform} (hd : (lin T).det = 1) (hv' : 2 ≤ (imageBody T K).V)
    {a b : Angle} (ha : Carries T a b) :
    T '' K.unitCap hv a = (imageBody T K).unitCap hv' b := by
  ext y
  obtain ⟨x,rfl⟩ := T.surjective y
  rw [T.injective.mem_set_image, unitCap,unitCap,← sublevel_eq_cap,← sublevel_eq_cap]
  change (depth a K x ≤ 1 ∧ x ∈ K.carrier) ↔
    (depth b (imageBody T K) (T x) ≤ 1 ∧ T x ∈ T '' K.carrier)
  rw [T.injective.mem_set_image,depth_image (affine_preserving T hd) ha]

def up (t : ℝ) : Angle := ((t+π/2 : ℝ) : Angle)

/-- The normalized body contains the fixed disk inside its unit cap. -/
theorem frame (a : Angle) :
    ∃ (T : Transform) (t : ℝ), (lin T).det = 1 ∧ Carries T a (up t) ∧
      Metric.closedBall (0 : Plane) (1/8) ⊆ T '' K.unitCap hv a := by
  have hc : IsCompact (K.unitCap hv a) := unit_cap_compact K (by linarith) a
  have hcv : Convex ℝ (K.unitCap hv a) := unit_cap_convex K (by linarith) a
  obtain ⟨T,hd,r,hr,he,hb⟩ := normalize64 hc hcv (by rw [unit_area];norm_num)
  rw [unit_area] at he
  let u := (direction T a).toReal
  have hu : (u : Angle) = direction T a := Angle.coe_toReal _
  refine ⟨T,u-π/2,hd,?_,(Metric.closedBall_subset_closedBall (by nlinarith)).trans hb⟩
  rw [up,sub_add_cancel,hu]
  exact carries_direction T a

theorem proj_bound (a : Angle) (x : Plane) : |proj a x| ≤ ‖x‖ := by
  rw [proj_eq]
  simpa only [norm_normal,mul_one] using abs_real_inner_le_norm x (normal a)

theorem cone {t : ℝ} (hb : Metric.closedBall (0 : Plane) (1/8) ⊆ K.unitCap hv (up t))
    {w : Plane} (hw : w ∈ K.carrier \ K.unitCap hv (up t)) :
    |proj t w| ≤ 256 * -proj (up t) w ∧ proj (up t) w ≤ -(1/8) := by
  let a := up t
  let h := K.level a (K.oneArea hv)
  have hh : h ≤ -(1/8) := by
    have hm := hb (show (-(1/8) : ℝ) • normal a ∈ Metric.closedBall (0 : Plane) (1/8) by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,norm_normal,Real.norm_eq_abs]
      norm_num)
    have hle : h ≤ proj a ((-(1/8) : ℝ) • normal a) := hm.1
    rwa [map_smul,proj_normal,smul_eq_mul,mul_one] at hle
  have hw' : proj a w ≤ -(1/8) := (lt_of_not_ge (show ¬h ≤ proj a w from fun h =>
    hw.2 ⟨h,hw.1⟩)).le.trans hh
  refine ⟨?_,hw'⟩
  let r := (1/8)/(-proj a w)
  have hp : 0 < -proj a w := by linarith
  have hr : 0 < r := div_pos (by norm_num) hp
  have hle : r ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hD := hb.trans (K.unit_sub hv (up t))
  have hz := hD (Metric.mem_closedBall_self (by norm_num))
  have hm : r • w ∈ K.carrier := by
    simpa using K.convex hw.1 hz hr.le (sub_nonneg.mpr hle) (add_sub_cancel _ _)
  have ht : h ≤ proj a (r • w) := by
    rw [map_smul,smul_eq_mul]
    have he : r * -proj a w = 1/8 := div_mul_cancel₀ _ hp.ne'
    linarith
  have hh' : volume.real (cut a K h) ≤ 2 :=
    (K.unit_area hv a).le.trans (by norm_num)
  have he := disk_norm_bound K (show h ≤ 0 by linarith) (by norm_num : (0:ℝ) < 1/8)
    hD hh' (show r • w ∈ cut a K h from ⟨ht,hm⟩)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at he
  have he' : (1/8)*‖w‖ ≤ 4/(1/8)*(-proj a w) := by
    rw [← div_le_iff₀ hp,mul_div_right_comm]
    exact he
  change |proj t w| ≤ 256 * -proj a w
  linarith [proj_bound t w]

end
end PoissonPolygons.Body.Shield
