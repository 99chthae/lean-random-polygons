module
public import PardonAudit.ExampleBody
open MeasureTheory Real Set
open scoped ENNReal symmDiff RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep.Example
@[expose] public section
open Body

/-- Translating the apex along the normal by one radius puts it back in the disk. -/
theorem translated {t : ℝ} (ht : t ∈ Icc (-π/4) (π/4)) :
    ‖apex + radius • normal (t : Angle)‖ ≤ radius := by
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t)
    (show π/4 ≤ π by linarith [pi_pos]) (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)
  rw [cos_abs,cos_pi_div_four] at hc
  have h : 3/5 ≤ cos t := by nlinarith [sqrt_nonneg 2,sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  refine (sq_le_sq₀ (norm_nonneg _) radius_pos.le).mp ?_
  rw [norm_sq]
  simp [apex,normal]
  nlinarith [congrArg (fun x : ℝ => radius^2*x) (sin_sq_add_cos_sq t),
    mul_le_mul_of_nonneg_left h (sq_nonneg radius)]

theorem clean {t : ℝ} (ht : t ∈ Icc (-π/4) (π/4))
    {z : Plane} (hz : z ∈ body.carrier) (hp : 0 ≤ proj t z) : z ∈ disk.carrier := by
  have hs := (le_abs_self _).trans ((abs_real_inner_le_norm z _).trans
    (mul_le_mul_of_nonneg_left (translated ht) (norm_nonneg z)))
  rw [inner_add_right,real_inner_smul_right,← proj_eq] at hs
  have he := bound z ((le_add_of_nonneg_right (mul_nonneg radius_pos.le hp)).trans hs) z hz
  rw [real_inner_self_eq_norm_sq] at he
  change z ∈ Metric.closedBall (0 : Plane) radius
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith [radius_pos]

variable {t : ℝ} (ht : t ∈ Icc (-π/4) (π/4))
include ht

theorem cut_eq : cut t body 0 = cut t disk 0 := by
  ext z
  exact ⟨fun h => ⟨h.1,clean ht h.2 h.1⟩,fun h => ⟨h.1,incl h.2⟩⟩

theorem level_zero : body.level t (one body larger.le) = 0 := by
  refine ((level_exists_unique (t : Angle) body (one body larger.le).property).choose_spec.2 0
    ⟨⟨0,incl disk_zero,map_zero _⟩,?_⟩).symm
  rw [tailArea,cut_eq ht]
  exact disk_tail _

theorem caps_eq : cap t body (one body larger.le) = cap t disk (one disk disk_volume.ge) := by
  change cut t body (body.level t (one body larger.le)) =
    cut t disk (disk.level t (one disk disk_volume.ge))
  rw [level_zero ht,disk_level,cut_eq ht]

theorem ell_eq : body.ell larger.le (t : Angle) = 2*radius := by
  have he : body.chord t (one body larger.le) = disk.chord t (one disk disk_volume.ge) := by
    ext z
    simp only [chord,mem_setOf_eq,level_zero ht,disk_level]
    exact ⟨fun h => ⟨clean ht h.1 h.2.ge,h.2⟩,fun h => ⟨incl h.1,h.2⟩⟩
  change Metric.diam (body.chord t (one body larger.le)) = _
  rw [he]
  exact disk_ell t

end
end PoissonPolygons.Pardon.Sweep.Example
