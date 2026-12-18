module
public import PardonAudit.SharpDisk

open MeasureTheory Real Set
open scoped ENNReal symmDiff
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body

theorem disk_overlap {a b : ℝ} (ha : a ≤ b) (hb : b ≤ a + π) :
    volume.real (cap a disk (one disk disk_volume.ge) ∩ cap b disk (one disk disk_volume.ge)) =
      (π - (b-a)) * radius^2 / 2 := by
  rw [disk_cap,disk_cap]
  have h := sector_area radius_pos ha hb
  refine Eq.trans (congrArg volume.real ?_) h
  change (_ ∩ (disk.carrier ∩ _)) = disk.carrier ∩ _ ∩ _
  ext
  simp only [mem_inter_iff]
  tauto

/-- All short arcs attain the quarter-mass bound, in the real lift. -/
theorem disk_quarter {a b : ℝ} (ha : a ≤ b) (hb : b ≤ a + π) :
    volume.real (capOne disk.carrier a ∆ capOne disk.carrier b) =
      (∫ t in a..b, chordLength disk.carrier (exp (-1)) (t : Angle)^2)/4 := by
  let D (t : ℝ) := cap t disk (one disk disk_volume.ge)
  have hm (t : ℝ) : MeasurableSet (D t) := cut_meas _ _ _
  have hf (t : ℝ) : volume (D t) ≠ ∞ := cut_finite _ _ _
  have hv (t : ℝ) : volume.real (D t) = 1 := cap_area _ _ _
  have hl (t u : ℝ) := measureReal_diff_add_inter (μ := volume) (s := D t) (hm u) (hf t)
  have hr := hl b a
  rw [inter_comm (D b) (D a)] at hr
  rw [disk_integral,disk_capOne,disk_capOne,measureReal_symmDiff_eq (hm a) (hm b) (hf a) (hf b)]
  have he : volume.real (D a ∩ D b) = (π - (b-a)) * radius^2 / 2 := disk_overlap ha hb
  have hp : π * radius^2 = 2 := by rw [radius_sq,mul_div_cancel₀ _ pi_pos.ne']
  linarith [hl a b,hv a,hv b]

theorem disk_half (a : ℝ) :
    Adjacent disk disk_volume.ge a (a+π/2) ∧ disk.arcMass disk_volume.ge a (a+π/2) = 4 := by
  have ha : a < a+π/2 := by linarith [pi_pos]
  have hb : a+π/2 < a+π := by linarith [pi_pos]
  have hp : π * radius^2 = 2 := by rw [radius_sq,mul_div_cancel₀ _ pi_pos.ne']
  refine ⟨⟨ha,hb,?_⟩,?_⟩
  · rw [Half,disk_overlap ha.le hb.le]
    linarith
  rw [disk_mass ha.le hb.le]
  linarith

/-- Exact range of universal coefficients in the symmetric difference estimate. -/
theorem quarter_optimal (C : ℝ) :
    (∀ {S : Set Plane}, BoundedConvex S → 1 ≤ volume.real S → ∀ {a b : ℝ}, a ≤ b →
      volume.real (capOne S a ∆ capOne S b) ≤
        C * (∫ t in a..b, chordLength S (exp (-1)) (t : Angle)^2)) ↔ 1/4 ≤ C := by
  constructor
  · intro h
    have ha : (0:ℝ) ≤ π/2 := by positivity
    have hb : π/2 ≤ 0+π := by linarith [pi_pos]
    have hv : 1 ≤ volume.real disk.carrier := (by norm_num : (1:ℝ) ≤ 2).trans disk_volume.ge
    have hh := h (S := disk.carrier) ⟨disk.compact.isBounded,disk.convex⟩ hv ha
    rw [disk_quarter ha hb,disk_integral] at hh
    have hi : (π/2-0)*(2*radius)^2 = 4 := by
      have hp : π * radius^2 = 2 := by rw [radius_sq,mul_div_cancel₀ _ pi_pos.ne']
      linarith
    rw [hi] at hh
    linarith
  · intro hc S hs hv a b hab
    refine (quarter_mass hs hv hab).trans ?_
    rw [div_eq_mul_one_div,mul_comm]
    exact mul_le_mul_of_nonneg_right hc (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _)

/-- Exact range of uniform lower bounds for the mass of adjacent half-overlapping caps. -/
theorem half_optimal (C : ℝ) :
    (∀ {K : Body} {hv : 2 ≤ K.V} {a b : ℝ}, Adjacent K hv a b → C ≤ K.arcMass hv a b) ↔
      C ≤ 4 :=
  ⟨fun h => (h (disk_half 0).1).trans_eq (disk_half 0).2,fun hc _ _ _ _ h => hc.trans (half_lower h)⟩
