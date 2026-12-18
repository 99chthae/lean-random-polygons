module
public import PardonAudit.SweepWedge
open MeasureTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body

variable (K : Body) (hv : 1 < K.V)

def loss (a b : ℝ) := volume.real (U K hv a \ U K hv b)

theorem loss_eq (a b : ℝ) : loss K hv a b = 1 - volume.real (U K hv a ∩ U K hv b) := by
  apply eq_sub_of_add_eq
  exact (measureReal_diff_add_inter (μ := volume) (cut_meas (b : Angle) K (K.level b (unit K hv)))
    (cut_finite _ _ _)).trans (cap_area (a : Angle) K (unit K hv))

theorem loss_swap (a b : ℝ) : loss K hv a b = loss K hv b a := by
  rw [loss_eq,loss_eq,inter_comm]

theorem loss_triangle (a b c : ℝ) :
    loss K hv a c ≤ loss K hv a b + loss K hv b c := by
  have sub : U K hv a \ U K hv c ⊆ (U K hv a \ U K hv b) ∪ (U K hv b \ U K hv c) := by
    intro x h
    by_cases hx : x ∈ U K hv b
    · exact Or.inr ⟨hx,h.2⟩
    exact Or.inl ⟨h.1,hx⟩
  have hf : volume ((U K hv a \ U K hv b) ∪ (U K hv b \ U K hv c)) ≠ ∞ :=
    measure_ne_top_of_subset (union_subset (diff_subset.trans (unit_sub K hv a))
      (diff_subset.trans (unit_sub K hv b))) K.compact.measure_ne_top
  exact (measureReal_mono sub hf).trans (measureReal_union_le _ _)

theorem gaps {a b : ℝ} (hab : a ≤ b) (x y : Plane) :
    (g K hv a x - g K hv b x) + (g K hv b y - g K hv a y) ≤ (b-a)*dist x y := by
  calc
    _ = ⟪x-y,normal (a : Angle) - normal (b : Angle)⟫ := by
      simp only [g,proj_eq,inner_sub_left,inner_sub_right]
      ring
    _ ≤ ‖x-y‖ * ‖normal (a : Angle) - normal (b : Angle)‖ := real_inner_le_norm _ _
    _ ≤ _ := by
      rw [dist_eq_norm,mul_comm (b-a)]
      exact mul_le_mul_of_nonneg_left (normal_dist hab) (norm_nonneg _)

theorem loss_bound {a b c : ℝ} (hab : a < b) (hb : b < a+π) (hc : 0 < c)
    (h : ∀ x ∈ U K hv a \ U K hv b, ∀ y ∈ U K hv b \ U K hv a, dist x y < c) :
    8 * loss K hv a b * sinc (b-a) ≤ c^2*(b-a) := by
  have hδ := sub_pos.mpr hab
  let q := (b-a)*c/2
  have hq : 0 < q := by unfold q; positivity
  have hh : |sin (b-a)| * loss K hv a b ≤ q^2/2 := by
    by_cases ha : ∀ x ∈ U K hv a \ U K hv b, g K hv a x - g K hv b x < q
    · exact wedge K hv a b hq ha
    push Not at ha
    obtain ⟨x,hx,hx'⟩ := ha
    rw [loss_swap,← abs_neg,← sin_neg,neg_sub]
    apply wedge K hv b a hq
    intro y hy
    have hh := (gaps K hv hab.le x y).trans_lt (mul_lt_mul_of_pos_left (h x hx y hy) hδ)
    unfold q at *
    linarith
  rw [abs_of_pos (sin_pos_of_pos_of_lt_pi hδ (by linarith))] at hh
  rw [sinc_of_ne_zero hδ.ne',← mul_div_assoc,div_le_iff₀ hδ]
  unfold q at hh
  linarith
end
end PoissonPolygons.Pardon.Sweep
