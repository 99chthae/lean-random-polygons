module
public import PoissonPolygons.Preliminaries.ShieldFrame
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body.Shield
@[expose] public section
open Pardon


open Metric

def ballAt (x : Plane) := closedBall x (1/1000000)
def size : ℝ := ((1:ℝ)/1000000)^2 * π

theorem size_pos : 0 < size := by unfold size; positivity

theorem area_ball (x : Plane) : volume.real (ballAt x) = size := by
  rw [Measure.real,ballAt,EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal pi_pos.le]
  rfl

def patch (t x y : ℝ) : Set Plane :=
  ballAt (x • normal t + y • normal (up t))

theorem patch_small {t x y : ℝ} (h : |x|+|y| ≤ 1/10) :
    patch t x y ⊆ closedBall (0 : Plane) (1/8) := by
  apply closedBall_subset_closedBall'
  rw [dist_zero_right]
  have hn := norm_add_le (x • normal t) (y • normal (up t))
  simp only [norm_smul,norm_normal,Real.norm_eq_abs,mul_one] at hn
  linarith

theorem coords {t x y : ℝ} {w : Plane} (hw : w ∈ patch t x y) :
    near (proj t w) x ∧ near (proj (up t) w) y := by
  have hh (a : Angle) := (proj_bound a (w - (x • normal t + y • normal (up t)))).trans
    (show ‖w - (x • normal t + y • normal (up t))‖ ≤ 1/1000000 by
      rw [← dist_eq_norm];exact hw)
  have he : proj (t : Angle) (normal (up t)) = 0 := by
    rw [VisibleArc.proj_real]
    simp only [up,normal,Angle.cos_coe,Angle.sin_coe]
    simp [cos_add,sin_add]
    ring
  have he' : proj (up t) (normal t) = 0 := by rw [proj_eq,real_inner_comm,← proj_eq,he]
  constructor
  · simpa only [near,map_sub,map_add,map_smul,proj_normal,he,smul_eq_mul,mul_zero,
      mul_one,add_zero] using hh t
  · simpa only [near,map_sub,map_add,map_smul,proj_normal,he',smul_eq_mul,mul_zero,
      mul_one,zero_add] using hh (up t)

theorem overlap (K : Body) (hv : 2 ≤ K.V) {a b : Angle}
    (hd : closedBall (0 : Plane) (1/8) ⊆ K.unitCap hv a)
    {t : ℝ} {z : Plane} (hz : z ∈ patch t 0 (1/10000)) (hb : z ∈ K.unitCap hv b) :
    size ≤ volume.real (K.unitCap hv a ∩ K.unitCap hv b) := by
  have hz' : ‖z‖ ≤ 1/1000 := by
    have hh : patch t 0 (1/10000) ⊆ closedBall (0 : Plane) (1/1000) := by
      apply closedBall_subset_closedBall'
      rw [dist_zero_right,zero_smul,zero_add,norm_smul,Real.norm_eq_abs,norm_normal]
      norm_num
    simpa [mem_closedBall] using hh hz
  let q := ((1:ℝ)/16) • normal b
  have hp : ballAt q ⊆ K.unitCap hv a := by
    apply Subset.trans _ hd
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    unfold q
    rw [norm_smul,Real.norm_eq_abs,norm_normal]
    norm_num
  have hs : ballAt q ⊆ K.unitCap hv a ∩ K.unitCap hv b := by
    intro w hw
    refine ⟨hp hw,?_,K.unit_sub hv a (hp hw)⟩
    change K.level b (K.oneArea hv) ≤ proj b w
    refine (show K.level b (K.oneArea hv) ≤ proj b z from hb.1).trans ?_
    have h := (abs_le.mp (proj_bound b (w-q))).1
    rw [map_sub] at h
    have hq : proj b q = 1/16 := by unfold q; rw [map_smul,proj_normal,smul_eq_mul,mul_one]
    have hn : ‖w-q‖ ≤ 1/1000000 := by rw [← dist_eq_norm];exact hw
    linarith [(abs_le.mp (proj_bound b z)).2]
  rw [← area_ball q]
  exact measureReal_mono hs (measure_ne_top_of_subset (inter_subset_left.trans (K.unit_sub hv a))
    K.compact.measure_ne_top)

end
end PoissonPolygons.Body.Shield
