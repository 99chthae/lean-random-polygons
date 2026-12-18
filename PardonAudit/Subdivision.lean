module
public import PardonAudit.Sweep
open MeasureTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace symmDiff
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body
variable (K : Body) (hv : 1 < K.V)

theorem mass_pos {a b : ℝ} (hab : a < b) : 0 < massI K hv a b :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (integrable K hv a b)
    (fun t _ => pow_pos (length_pos K hv t) 2) hab

theorem mass_add (a t b : ℝ) : massI K hv a t + massI K hv t b = massI K hv a b :=
  intervalIntegral.integral_add_adjacent_intervals (integrable K hv a t) (integrable K hv t b)

theorem sub_eq {a b u v : ℝ} (he : 8 * loss K hv a b = massI K hv a b)
    (hu : a ≤ u) (huv : u ≤ v) (hv' : v ≤ b) :
    8 * loss K hv u v = massI K hv u v := by
  linarith [loss_triangle K hv a u b, loss_triangle K hv u v b, mass_add K hv a u b,
    mass_add K hv u v b,loss_global K hv hu,loss_global K hv huv,loss_global K hv hv']

theorem diff_loss (a b : ℝ) :
    volume.real (U K hv a ∆ U K hv b) = 2 * loss K hv a b := by
  have hm (t : ℝ) : MeasurableSet (U K hv t) := cut_meas _ _ _
  have hf (t : ℝ) : volume (U K hv t) ≠ ∞ := cut_finite _ _ _
  rw [measureReal_symmDiff_eq (hm a) (hm b) (hf a) (hf b),two_mul]
  exact congrArg (loss K hv a b + ·) (loss_swap K hv b a)

def pathSet (a t b : ℝ) := (U K hv a \ U K hv t) ∪ (U K hv t \ U K hv b)

theorem path_area (a t b : ℝ) :
    volume.real (pathSet K hv a t b) = loss K hv a t + loss K hv t b := by
  have hm (t : ℝ) : MeasurableSet (U K hv t) := cut_meas _ _ _
  have hf (t : ℝ) : volume (U K hv t) ≠ ∞ := cut_finite _ _ _
  exact measureReal_union (disjoint_left.mpr fun _ h h' => h.2 h'.1)
    ((hm t).diff (hm b)) (measure_ne_top_of_subset diff_subset (hf a))
    (measure_ne_top_of_subset diff_subset (hf t))

theorem path_sub (a t b : ℝ) : U K hv a \ U K hv b ⊆ pathSet K hv a t b := by
  unfold pathSet
  grind

theorem path_finite (a t b : ℝ) : volume (pathSet K hv a t b) ≠ ∞ :=
  measure_ne_top_of_subset (union_subset (diff_subset.trans (unit_sub K hv a))
    (diff_subset.trans (unit_sub K hv t))) K.compact.measure_ne_top

theorem path_ae {a t b : ℝ} (he : loss K hv a t + loss K hv t b = loss K hv a b) :
    ∀ᵐ x ∂volume, x ∈ pathSet K hv a t b → x ∈ U K hv a \ U K hv b := by
  have hm (t : ℝ) : MeasurableSet (U K hv t) := cut_meas _ _ _
  have hf := path_finite K hv a t b
  have H := measureReal_diff_add_inter (μ:=volume) ((hm a).diff (hm b)) hf
  rw [inter_eq_self_of_subset_right (path_sub K hv a t b),path_area,he] at H
  have hn := add_right_cancel (H.trans (zero_add (loss K hv a b)).symm)
  rw [ae_iff]
  simp only [Classical.not_imp]
  exact ((ENNReal.toReal_eq_zero_iff _).mp hn |>.resolve_right
    (measure_ne_top_of_subset diff_subset hf))
end
end PoissonPolygons.Pardon.Sweep
