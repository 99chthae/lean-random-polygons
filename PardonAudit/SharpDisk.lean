module
public import PardonAudit.Sweep
public import PardonAudit.Sector
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Real Set
open scoped ENNReal symmDiff
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body

def radius : ℝ := √(2/π)
theorem radius_pos : 0 < radius := by unfold radius; positivity
theorem radius_sq : radius^2 = 2/π := sq_sqrt (by positivity)

/-- At area two every unit chord of the disk is a diameter. -/
def disk : Body where
  carrier := Metric.closedBall (0 : Plane) radius
  compact := isCompact_closedBall _ _
  convex := convex_closedBall _ _
  full := ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ radius_pos)⟩

theorem disk_volume : disk.V = 2 := by
  change volume.real (Metric.closedBall (0 : Plane) radius) = 2
  rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal radius_pos.le, ENNReal.toReal_ofReal pi_pos.le,
    radius_sq,div_mul_cancel₀ _ pi_pos.ne']

theorem disk_tail (a : Angle) : tailArea a disk 0 = 1 := by
  induction a using Angle.induction_on
  rename_i a
  have h := sector_area radius_pos (le_refl a) (by linarith [pi_pos])
  rw [inter_assoc, inter_self,sub_self,sub_zero,radius_sq,mul_div_cancel₀ _ pi_pos.ne'] at h
  rw [tailArea,cut,inter_comm]
  exact h.trans (by norm_num)

theorem disk_level (a : Angle) : disk.level a (one disk disk_volume.ge) = 0 := by
  refine ((level_exists_unique a disk (one disk disk_volume.ge).property).choose_spec.2 0
    ⟨⟨0,?_,map_zero _⟩,disk_tail a⟩).symm
  exact Metric.mem_closedBall_self radius_pos.le

theorem disk_cap (a : Angle) : cap a disk (one disk disk_volume.ge) =
    disk.carrier ∩ {z | 0 ≤ proj a z} := by
  change cut a disk (disk.level a (one disk disk_volume.ge)) = _
  rw [disk_level,cut,inter_comm]

theorem disk_capOne (a : ℝ) :
    capOne disk.carrier a = cap a disk (one disk disk_volume.ge) := by
  rw [← sublevel_eq_cap]
  rfl

theorem disk_ell (t : ℝ) : disk.ell disk_volume.ge (t : Angle) = 2*radius := by
  let p := radius • normal ((t+π/2 : ℝ) : Angle)
  have hn : ‖p‖ = radius := by
    unfold p
    rw [norm_smul,norm_normal,Real.norm_eq_abs,abs_of_pos radius_pos,mul_one]
  have he : proj (t : Angle) p = 0 := by
    unfold p
    rw [map_smul,VisibleArc.proj_real]
    simp only [normal,Angle.cos_coe,Angle.sin_coe]
    simp [cos_add,sin_add]
    right
    ring
  let S := disk.chord t (one disk disk_volume.ge)
  have hp : p ∈ S := ⟨by simp [disk,Metric.mem_closedBall,hn],he.trans (disk_level _).symm⟩
  have hm : -p ∈ S := ⟨by simp [disk,Metric.mem_closedBall,hn],by rw [map_neg,he,neg_zero,disk_level]⟩
  change Metric.diam S = _
  refine le_antisymm (Metric.diam_le_of_subset_closedBall radius_pos.le
    (x := (0:Plane)) (fun _ hx => hx.1)) ?_
  have h := Metric.dist_le_diam_of_mem (disk.chord_compact _ _).isBounded hp hm
  rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ p,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2),hn] at h
  exact h

theorem disk_length (t : ℝ) :
    chordLength disk.carrier (exp (-1)) (t : Angle) = 2*radius :=
  (chordLength_eq disk disk_volume.ge _).trans (disk_ell t)

theorem disk_integral (a b : ℝ) :
    (∫ t in a..b, chordLength disk.carrier (exp (-1)) (t : Angle)^2) =
      (b-a)*(2*radius)^2 := by
  simp only [disk_length,intervalIntegral.integral_const,smul_eq_mul]

theorem disk_mass {a b : ℝ} (ha : a ≤ b) (hb : b ≤ a + π) :
    disk.arcMass disk_volume.ge a b = (b-a)*(2*radius)^2 := by
  change (disk.mu disk_volume.ge (arcSet a b)).toReal = _
  rw [mu,withDensity_apply _ (arcSet_meas a b),
    Lift.lift_arc _ (by linarith [pi_pos] : b < a+2*π)]
  simp only [disk_ell,lintegral_const,Measure.restrict_apply_univ,volume_Icc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sub_nonneg.mpr ha)]
  ring
