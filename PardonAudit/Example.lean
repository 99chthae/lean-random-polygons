module
public import PardonAudit.ExampleCaps
public import PardonAudit.ExampleAsymmetry
open MeasureTheory Real Set
open scoped ENNReal symmDiff RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep.Example
@[expose] public section
open Body

theorem capOne_eq {t : ℝ} (ht : t ∈ Icc (-π/4) (π/4)) :
    capOne body.carrier t = capOne disk.carrier t := by
  rw [disk_capOne,← caps_eq ht,← sublevel_eq_cap]
  rfl

theorem quarter {a b : ℝ} (ha : -π/4 ≤ a) (hab : a ≤ b) (hb : b ≤ π/4) :
    volume.real (capOne body.carrier a ∆ capOne body.carrier b) =
      (∫ t in a..b, chordLength body.carrier (exp (-1)) (t : Angle)^2)/4 := by
  rw [capOne_eq ⟨ha,hab.trans hb⟩,capOne_eq ⟨ha.trans hab,hb⟩,
    disk_quarter hab (by linarith [pi_pos])]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  dsimp only
  rw [disk_length,chordLength_eq body larger.le,ell_eq ⟨ha.trans ht.1,ht.2.trans hb⟩]

theorem half : Adjacent body larger.le (-π/4) (π/4) ∧ body.arcMass larger.le (-π/4) (π/4) = 4 := by
  obtain ⟨h,h'⟩ := disk_half (-π/4)
  rw [show -π/4+π/2 = π/4 by ring] at h h'
  refine ⟨⟨h.1,h.2.1,?_⟩,?_⟩
  · rw [Half,caps_eq ⟨le_rfl,h.1.le⟩,caps_eq ⟨h.1.le,le_rfl⟩]
    exact h.2.2
  refine Eq.trans ?_ h'
  change (body.mu larger.le (arcSet _ _)).toReal = (disk.mu disk_volume.ge (arcSet _ _)).toReal
  have hh : π/4 < -π/4 + 2*π := by linarith [pi_pos]
  rw [mu,mu,withDensity_apply _ (arcSet_meas _ _),withDensity_apply _ (arcSet_meas _ _),
    Lift.lift_arc _ hh,Lift.lift_arc _ hh]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [ell_eq ht,disk_ell]

/-- The same optimal lower bound with the strict volume restriction. -/
theorem half_optimal_large (C : ℝ) :
    (∀ {K : Body} {hv : 2 < K.V} {a b : ℝ}, Adjacent K hv.le a b →
      C ≤ K.arcMass hv.le a b) ↔ C ≤ 4 :=
  ⟨fun h => (h (hv:=larger) half.1).trans_eq half.2,
    fun hc _ _ _ _ h => hc.trans (half_lower h)⟩

end
end PoissonPolygons.Pardon.Sweep.Example
